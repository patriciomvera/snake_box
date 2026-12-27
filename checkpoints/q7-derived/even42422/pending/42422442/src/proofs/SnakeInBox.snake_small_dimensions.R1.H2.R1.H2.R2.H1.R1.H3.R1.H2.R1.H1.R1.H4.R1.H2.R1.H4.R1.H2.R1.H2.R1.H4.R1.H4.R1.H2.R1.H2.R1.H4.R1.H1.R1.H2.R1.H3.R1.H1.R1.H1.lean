import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1
import Mathlib
namespace Q7.Orbit003356
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
-- true indexes odd holes (the two even ports).
def fstPort (b : Bool) : Nat := if b then 0 else 28
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [12,60]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [20,24,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [36,40,45,46]
def region (b : Bool) := common b ++ exclL b ++ exclR b
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def outside (b : Bool) := (columns b).filter (fun x => !(region b).contains x)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem missing_append (w a b : List Nat) :
    missing w (a++b) = missing w a + missing w b := by simp [missing,List.filter_append]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem demand (w ns : List Nat) (x : Nat) (nsOk : ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y)
    (degree : w.countP (adjacent x) ≤ 2) : 4 ≤ missing w ns := by
  have part := partition ns w (adjacent x)
  have all (l : List Nat) (h : ∀ y ∈ l, adjacent x y) : l.countP (adjacent x) = l.length := by
    induction l with
    | nil => rfl
    | cons y ys ih =>
      simp [h y (by simp),ih (fun z hz => h z (by simp [hz]))]
  have sub := subsetCount ns w (adjacent x) nsOk.1
  rw [all ns nsOk.2.2,all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1),
    all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at part
  rw [all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at sub
  unfold missing; omega

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,28,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  have dl := demand w (common b ++ exclL b) (fstPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have dr := demand w (common b ++ exclR b) (sndPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at dl dr bound
  exact ⟨eight,by omega,by omega,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

end Q7.Orbit003356
namespace Cert003356
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert003356
namespace Cert003356
open Q7.Orbit003356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,28,44,48]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  limit : ∀ b xs cs, xs.Nodup → cs.Nodup → xs ⊆ outside b → cs ⊆ common b →
    xs.length + cs.length = 3 → (∀ y ∈ cs, present f y) → ∃ x ∈ xs, present f x

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
def regionList (b : Bool) : List Nat :=
  if b then [7,11,13,14,19,21,22,25,26,31,35,37,38,41,42,47,55,59,61,62]
  else [3,5,6,9,10,15,17,18,23,27,33,34,39,43,51,53,54,57,58,63]
def which (s t x : Nat) := if x < 32 then s else t
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem poolC (b : Bool) (xs cs : List Nat) (s t : Nat)
    (h : xs.Nodup ∧ cs.Nodup ∧ xs ⊆ regionList b ∧ cs ⊆ common b ∧
      xs.length + cs.length = 3 ∧ s<2 ∧ t<2) :
    Valid f (lits both xs ||| lits (fun y => neg (slot y (which s t y))) cs) := by
  obtain ⟨nx,nc,xo,cc,len,hs,ht⟩ := h
  have sub : regionList b ⊆ outside b := by cases b <;> decide
  by_cases a : ∀ y ∈ cs, f (slot y (which s t y)) = true
  · have pc : ∀ y ∈ cs, present f y := by
      intro y hy
      have e := a y hy
      have dy : which s t y < 2 := by unfold which; split <;> assumption
      rcases (show which s t y = 0 ∨ which s t y = 1 by omega) with g|g
      · rw [g] at e; exact Or.inl e
      · rw [g] at e; exact Or.inr e
    obtain ⟨x,hx,p⟩ := m.limit b xs cs nx nc (fun _ h => sub (xo h)) cc len pc
    apply left
    apply anyOk hx
    exact p.elim (fun u => left (posOk u)) (fun u => right (posOk u))
  · apply right
    apply Classical.byContradiction
    intro no
    apply a
    intro y hy
    exact Classical.byContradiction (fun ne =>
      no (anyOk (g:=fun z => neg (slot z (which s t z))) hy (negOk ne)))
end Model
end Cert003356
namespace Q7.Orbit003356
open Cert003356
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 28 44 48 = [0,0,3,3,5,6] := by decide

-- A pair of ports has a two-column intersection. If k of these are occupied,
-- at most 2-k columns can be missing outside the two neighborhoods.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.limit (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b)
    (b : Bool) (xs cs : List Nat) (nx : xs.Nodup) (nc : cs.Nodup)
    (xo : xs ⊆ outside b) (cc : cs ⊆ common b)
    (len : xs.length + cs.length = 3) (pc : ∀ y ∈ cs, present (assign p) y) :
    ∃ x ∈ xs, present (assign p) x := by
  apply Classical.byContradiction
  intro no
  let w := walk t p
  have xm : xs.length ≤ missing w (outside b) := by
    apply nx.length_le_of_subset
    intro x hx
    have o := xo hx
    have bx := List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp o).1).1
    have nw : x ∉ w := fun yes => no ⟨x,hx,(h.present_iff bx).mpr yes⟩
    exact List.mem_filter.mpr ⟨o,by simp [nw]⟩
  let vacant := (common b).filter (fun x => !w.contains x)
  have nd : (common b).Nodup := by cases b <;> decide
  have both : (cs ++ vacant).Nodup := by
    refine List.nodup_append.mpr ⟨nc,nd.sublist List.filter_sublist,?_⟩
    intro x hx y hy e
    subst y
    have bx : x<64 := List.mem_range.mp ((show common b ⊆ List.range 64 by cases b <;> decide) (cc hx))
    have mem : x ∈ w := (h.present_iff bx).mp (pc x hx)
    have miss := (List.mem_filter.mp hy).2
    simp [mem] at miss
  have sub : cs ++ vacant ⊆ common b := by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun u => cc u) (fun u => (List.mem_filter.mp u).1)
  have sum := both.length_le_of_subset sub
  rw [List.length_append,show (common b).length = 2 by cases b <;> decide] at sum
  change cs.length + missing w (common b) ≤ 2 at sum
  have bound : missing w (outside b) ≤ missing w (common b) := (cut b).outer
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.limit cut⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,28,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit003356
open Q7.Orbit003356 Cert003356



namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s18727 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 139648446742556) (lf 90117) (lf 90117)) (node (lf 101716973740197) (lf 1130537660042870852) (lf 101716973740197) (lf 101716973740197)) (lf 16443400389) (lf 16577880275)) (node (node (lf 11476787339) (lf 98967589650476) (lf 11476787339) (lf 11476787339)) (node (lf 1564827) (lf 129751499767816) (lf 1564827) (lf 1564827)) (lf 2056403) (lf 66528305946681)) (node (node (lf 237595) (lf 9371720694350722990108) (lf 237595) (lf 237595)) (node (lf 13758931077) (lf 127557845188696) (lf 13758931077) (lf 13758931077)) (lf 15906709733) (lf 3473693)) (node (node (lf 3154485291) (lf 1130522263255973902) (lf 3154485291) (lf 3154485291)) (lf 1486246156249423882) (lf 110016824868412175078228012) (lf 3162467))) (node (node (node (lf 4630618117) (lf 109962840309806) (lf 4630618117) (lf 4630618117)) (node (lf 65424767508519) (lf 1044953871208480856) (lf 65424767508519) (lf 65424767508519)) (lf 1761367) (lf 139104933028069)) (node (node (lf 918828892453707914) (lf 131953073193006) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 8389107757) (lf 101165136543766) (lf 8389107757) (lf 8389107757)) (lf 2072797) (lf 1121530463204868280)) (node (node (lf 10551960982613777399822) (lf 9298239977124063477814) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 1646665) (lf 7449927719) (lf 3359023)) (node (node (lf 15906218155) (lf 1130522263792844822) (lf 15906218155) (lf 15906218155)) (lf 130305886822541) (lf 139104127393965) (lf 3285391))) (node (node (node (lf 2617319431) (lf 131954818023496) (lf 2617319431) (lf 2617319431)) (node (lf 9076653868811560468630) (lf 1130537662727225452) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 8191327264458147414166) (lf 69826975162455)) (node (node (lf 3422724115) (lf 109964048269376) (lf 3422724115) (lf 3422724115)) (node (lf 4228309023) (lf 127554489745446) (lf 4228309023) (lf 4228309023)) (lf 17114587351) (lf 1139548160517701820)) (node (node (lf 10773348927599370608644) (lf 738675560167014408) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 57729259970569) (lf 1908841) (lf 3547567)) (node (node (lf 11745419407) (lf 1130517866820010022) (lf 11745419407) (lf 11745419407)) (lf 1071978771065159878) (lf 140203907735783) (lf 3441021))) (node (node (node (lf 13355901063) (lf 117658213859356) (lf 13355901063) (lf 13355901063)) (node (lf 105565532897460) (lf 7231952413996934955016) (lf 105565532897460) (lf 105565532897460)) (lf 16711950553) (lf 140204310192311)) (node (node (lf 1237015) (lf 136353133035596) (lf 1237015) (lf 1237015)) (node (lf 1441187619047702584) (lf 7674737355146901635140) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 1594336947366314084) (lf 3416479)) (node (node (lf 100067236438150) (lf 16845438984) (lf 100067236438150) (lf 100067236438150)) (lf 128107132035269) (lf 7449976939) (lf 3211601)) (node (node (lf 1466419) (lf 1130531062167699512) (lf 1466419) (lf 1466419)) (lf 16174948553) (lf 1657386792662171752) (lf 1490998)))) (node (node (node (node (lf 1138821) (lf 109961766567966) (lf 1138821) (lf 1138821)) (node (lf 101716973625493) (lf 1130522267014070342) (lf 101716973625493) (lf 101716973625493)) (lf 16443449541) (lf 68727329415221)) (node (node (lf 42333143932933) (lf 117659287601196) (lf 42333143932933) (lf 42333143932933)) (node (lf 2056371) (lf 107761535320076) (lf 2056371) (lf 2056371)) (lf 9224371956932425629850) (lf 136905775554777)) (node (node (lf 1269907) (lf 6715398556030482104350) (lf 1269907) (lf 1269907)) (node (lf 1468220762355195910) (lf 135255500439656) (lf 1468220762355195910) (lf 1468220762355195910)) (lf 16443613413) (lf 3408159)) (node (node (lf 15772000427) (lf 1071941932995690510) (lf 15772000427) (lf 15772000427)) (lf 1925323) (lf 139104127639757) (lf 3342691))) (node (node (node (lf 10000343173) (lf 105565196386356) (lf 10000343173) (lf 10000343173)) (node (lf 105015777091735) (lf 1130534362850115672) (lf 105015777091735) (lf 105015777091735)) (lf 65426915254295) (lf 136905641205941)) (node (node (lf 9961448981879698046982) (lf 105565196386356) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 16980123837) (lf 101166076067876) (lf 16980123837) (lf 16980123837)) (lf 16980353181) (lf 2089211)) (node (node (lf 8191210140077751713934) (lf 9371864833728054919240) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 40136939708425) (lf 108203214782563847118569510) (lf 3424567)) (node (node (lf 12684992653) (lf 10067337238) (lf 12684992653) (lf 12684992653)) (lf 8707854109071898132620) (lf 9298240007368015970476) (lf 3178869))) (node (node (node (lf 4764852231) (lf 138552156323916) (lf 4764852231) (lf 4764852231)) (node (lf 66524279136309) (lf 1130538762373087342) (lf 66524279136309) (lf 66524279136309)) (lf 53332287348809) (lf 136905775538391)) (node (node (lf 14161191059) (lf 136352327729216) (lf 14161191059) (lf 14161191059)) (node (lf 8523341855) (lf 7674728341350577111096) (lf 8523341855) (lf 8523341855)) (lf 17114587295) (lf 14093884496544902398014)) (node (node (lf 98967590576260) (lf 1130504670667014152) (lf 98967590576260) (lf 98967590576260)) (lf 57730333745161) (lf 8121098345) (lf 3260741)) (node (node (lf 16040452239) (lf 1130533259983028262) (lf 16040452239) (lf 16040452239)) (lf 1071978771065127054) (lf 16175194287) (lf 3359103))) (node (node (node (lf 9195012228) (lf 139648446742556) (lf 9195012228) (lf 9195012228)) (node (lf 516157) (lf 101164197019656) (lf 516157) (lf 516157)) (lf 778333) (lf 9372063017957968232630)) (node (node (lf 10256777044238822162438) (lf 136353804124246) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 175926223028280) (lf 114362363281476) (lf 175926223028280) (lf 175926223028280)) (lf 1925351) (lf 3547567)) (node (node (lf 1035927981531652230) (lf 1130494775330652172) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 128106595131529) (lf 16040943787) (lf 3211609)) (node (node (lf 12148170899) (lf 1130537659237564472) (lf 12148170899) (lf 12148170899)) (lf 132506252353741) (lf 16175194349) (lf 1753174)))) (node (node (node (node (lf 1204363) (lf 138549069316126) (lf 1204363) (lf 1204363)) (node (lf 6936804533563976614036) (lf 1071965573368102982) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 14832672917) (lf 13724936103172250681396)) (node (node (lf 112710479093899) (lf 139649520484396) (lf 112710479093899) (lf 112710479093899)) (node (lf 9224227824150015983770) (lf 129751768203276) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 8389369933) (lf 136905641238745)) (node (node (lf 85837127663780156267462668) (lf 9298239971626505338924) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 14430052551) (lf 15369543845) (lf 3309861)) (node (node (lf 1417261) (lf 1130494775867523092) (lf 1417261) (lf 1417261)) (lf 44535388872717) (lf 132507057823949) (lf 3228009))) (node (node (node (lf 11074117765) (lf 136351656640566) (lf 11074117765) (lf 11074117765)) (node (lf 135802102669463) (lf 1130533264412213352) (lf 135802102669463) (lf 135802102669463)) (lf 119311441748167) (lf 16980549813)) (node (node (lf 10671480971) (lf 138550545711156) (lf 10671480971) (lf 10671480971)) (node (lf 12684992669) (lf 118758262374436) (lf 12684992669) (lf 12684992669)) (lf 8523604055) (lf 68727329366109)) (node (node (lf 15101075613) (lf 9372026963314640552008) (lf 15101075613) (lf 15101075613)) (lf 57730333745223) (lf 15638257831) (lf 3473723)) (node (node (lf 1433647) (lf 1044925283906158628) (lf 1433647) (lf 1433647)) (lf 14966988999) (lf 69826572574823) (lf 3252619))) (node (node (node (lf 9597689991) (lf 139654620758136) (lf 9597689991) (lf 9597689991)) (node (lf 4362543157) (lf 16510050422) (lf 4362543157) (lf 4362543157)) (lf 12691900407449987498056) (lf 140204444672183)) (node (node (lf 29139004465171) (lf 117661166649416) (lf 29139004465171) (lf 29139004465171)) (node (lf 17114341567) (lf 108863999754296) (lf 17114341567) (lf 17114341567)) (lf 1585320401457315920) (lf 1148555360443678942)) (node (node (lf 1026919682631049348) (lf 1130522262853320712) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 110514274869385) (lf 136904835899593) (lf 3211591)) (node (node (lf 16174669997) (lf 11141341222) (lf 16174669997) (lf 16174669997)) (lf 62127843418185) (lf 16040911023) (lf 3473791))) (node (node (node (lf 13422895238) (lf 109961766567966) (lf 13422895238) (lf 13422895238)) (node (lf 94905178124558540946620442) (lf 107761266884616) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 1810635) (lf 2039929)) (node (node (lf 100615985488007) (lf 138553498501216) (lf 100615985488007) (lf 100615985488007)) (node (lf 1613893) (lf 134153572876356) (lf 1613893) (lf 1613893)) (lf 1876069) (lf 3326217)) (node (node (lf 3825524745) (lf 1044920335097200652) (lf 3825524745) (lf 3825524745)) (lf 128107668906121) (lf 68726792478797) (lf 3318163)) (node (node (lf 1482805) (lf 1130512371275055172) (lf 1482805) (lf 1482805)) (lf 1761491) (lf 16175177961) (lf 2064508)))) (node (node (node (node (lf 2483101701) (lf 112161729380396) (lf 2483101701) (lf 2483101701)) (node (lf 9002857884217955877012) (lf 16845946950) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1098999269854691476) (lf 136905641320629)) (node (node (lf 112711552835717) (lf 109962840309806) (lf 112711552835717) (lf 112711552835717)) (node (lf 4094074925) (lf 107761669537806) (lf 4094074925) (lf 4094074925)) (lf 15101305037) (lf 1121531563521933496)) (node (node (lf 34636696838159) (lf 9371846808334429126708) (lf 34636696838159) (lf 34636696838159)) (lf 15503909063) (lf 7047274567) (lf 3326247)) (node (node (lf 11068532865973856059404) (lf 1130533258775068692) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 112713566560397) (lf 132507057627309) (lf 3309933))) (node (node (node (lf 7231862348606289805445) (lf 138551351017536) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 135801968320663) (lf 1130538761970434152) (lf 135801968320663) (lf 135801968320663)) (lf 135804250415255) (lf 69827109511255)) (node (node (lf 11745222791) (lf 131953610063926) (lf 11745222791) (lf 11745222791)) (node (lf 4362592303) (lf 101166210285606) (lf 4362592303) (lf 4362592303)) (lf 1843423) (lf 139104664527037)) (node (node (lf 15033958558) (lf 1130480481410842632) (lf 15033958558) (lf 15033958558)) (lf 57729796874309) (lf 16577781959) (lf 3375425)) (node (node (lf 11142328850567594819598) (lf 828753601303609382) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 13624729743) (lf 110621361578709332567834670) (lf 3219847))) (node (node (node (lf 10134610055) (lf 98966515908636) (lf 10134610055) (lf 10134610055)) (node (lf 106115288719541) (lf 90169080578056) (lf 106115288719541) (lf 106115288719541)) (lf 16711885015) (lf 140204310421719)) (node (node (lf 99516339626117) (lf 139651399532616) (lf 99516339626117) (lf 99516339626117)) (node (lf 12819226783) (lf 127555697705016) (lf 12819226783) (lf 12819226783)) (lf 1013431976714764496) (lf 9408965512754617893054)) (node (node (lf 10847144912193109417990) (lf 1130534357481406472) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 128107668906183) (lf 1080992019110461640) (lf 3162443)) (node (node (lf 16107552940) (lf 1130512370469748792) (lf 16107552940) (lf 16107552940)) (lf 14027432137) (lf 62129856946281) (lf 1294366))) (node (node (node (lf 2885804043) (lf 136350046027806) (lf 2885804043) (lf 2885804043)) (node (lf 1548443) (lf 8560226073697495678984) (lf 1548443) (lf 1548443)) (lf 1827019) (lf 66528440295481)) (node (node (lf 963857191810515078) (lf 138555109113976) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1459221259950268420) (lf 134153707094086) (lf 1459221259950268420) (lf 1459221259950268420)) (lf 7852630117) (lf 3244303)) (node (node (lf 7046897701) (lf 10403020812) (lf 7046897701) (lf 7046897701)) (lf 8560262138234951729288) (lf 62129722466349) (lf 3473761)) (node (node (lf 31339638464533) (lf 1044942876092203076) (lf 31339638464533) (lf 31339638464533)) (lf 14430134419) (lf 1990771) (lf 100066027552796))))) (node (node (node (node (node (lf 155653) (lf 94568603549726) (lf 155653) (lf 155653)) (node (lf 99517816152213) (lf 1130538759554515012) (lf 99517816152213) (lf 99517816152213)) (lf 14161584277) (lf 16577880243)) (node (node (lf 13624270987) (lf 100067101294636) (lf 13624270987) (lf 13624270987)) (node (lf 2056383) (lf 134149546344456) (lf 2056383) (lf 2056383)) (lf 1728667) (lf 66527500640313)) (node (node (lf 253979) (lf 8855337961075482624028) (lf 253979) (lf 253979)) (node (lf 15369543813) (lf 129756868477016) (lf 15369543813) (lf 15369543813)) (lf 16443580645) (lf 3490077)) (node (node (lf 10994736874783114616842) (lf 1044920335231418382) (lf 10994736874783114616842) (lf 10994736874783114616842)) (lf 1679563) (lf 139104396091627) (lf 3195235))) (node (node (node (lf 4630683653) (lf 131953073193006) (lf 4630683653) (lf 4630683653)) (node (lf 65424633159703) (lf 1130531064315183192) (lf 65424633159703) (lf 65424633159703)) (lf 48934106587159) (lf 16980582645)) (node (node (lf 918828892453707908) (lf 136351119769646) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 8389107741) (lf 107762206408726) (lf 8389107741) (lf 8389107741)) (lf 1810589) (lf 1024123)) (node (node (lf 10671546511) (lf 8855337980866691924032) (lf 10671546511) (lf 10671546511)) (lf 44535120453701) (lf 7986798663) (lf 3457327)) (node (node (lf 95119232770189) (lf 1130531059885998102) (lf 95119232770189) (lf 95119232770189)) (lf 8707854109071898132676) (lf 9298240007368016167116) (lf 3375473))) (node (node (node (lf 4764803079) (lf 139651399532616) (lf 4764803079) (lf 4764803079)) (node (lf 1515577) (lf 15838961772) (lf 1515577) (lf 1515577)) (lf 9076798002144061571222) (lf 69826975031351)) (node (node (lf 3422740499) (lf 112163071557696) (lf 3422740499) (lf 3422740499)) (node (lf 8523341879) (lf 129753513033766) (lf 8523341879) (lf 8523341879)) (lf 14967038111) (lf 9335178535360133824700)) (node (node (lf 99517413499013) (lf 747682759421771784) (lf 99517413499013) (lf 99517413499013)) (lf 57730333810761) (lf 7047274569) (lf 3178821)) (node (node (lf 16040452263) (lf 1130522264866586662) (lf 16040452263) (lf 16040452263)) (lf 999913480043151502) (lf 16175194343) (lf 3473789))) (node (node (node (lf 13356032135) (lf 131951865233436) (lf 13356032135) (lf 13356032135)) (node (lf 136351858475188) (lf 7305739390291907379208) (lf 136351858475188) (lf 136351858475188)) (lf 16711885001) (lf 135805189939383)) (node (node (lf 47830836371475) (lf 138552156323916) (lf 47830836371475) (lf 47830836371475)) (node (lf 1441187619047702584) (lf 8560181070686570725444) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 1892581) (lf 3449251)) (node (node (lf 126456052433063) (lf 1130481581190922252) (lf 126456052433063) (lf 126456052433063)) (lf 114912455598217) (lf 16040960235) (lf 3244369)) (node (node (lf 3691421747) (lf 1130533261190987832) (lf 3691421747) (lf 3691421747)) (lf 16175079633) (lf 1657386792662171728) (lf 1572928)))) (node (node (node (node (lf 1204357) (lf 112160789856286) (lf 1204357) (lf 1204357)) (node (lf 134702591025317) (lf 1044943975603830854) (lf 134702591025317) (lf 134702591025317)) (lf 14564237461) (lf 68727597867061)) (node (node (lf 42334217805837) (lf 131952938975276) (lf 42334217805837) (lf 42334217805837)) (node (lf 1400987) (lf 114358605185036) (lf 1400987) (lf 1400987)) (lf 6510321741) (lf 136905775456473)) (node (node (lf 1269899) (lf 9150404802561591132190) (lf 1269899) (lf 1269899)) (node (lf 1468229558448218118) (lf 135255903092846) (lf 1468229558448218118) (lf 1468229558448218118)) (lf 15906676933) (lf 3490079)) (node (node (lf 11745452171) (lf 1130534357884059662) (lf 11745452171) (lf 11745452171)) (lf 1663115) (lf 139104127639725) (lf 3424615))) (node (node (node (lf 11074084997) (lf 136351522422836) (lf 11074084997) (lf 11074084997)) (node (lf 135802505339063) (lf 1130537661385048152) (lf 135802505339063) (lf 135802505339063)) (lf 65426781003799) (lf 16712114357)) (node (node (lf 1215997189164187654) (lf 117659824472116) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 12685058221) (lf 107763145932836) (lf 12685058221) (lf 12685058221)) (lf 6510338135) (lf 2056435)) (node (node (lf 12953313437) (lf 8855401035659521736776) (lf 12953313437) (lf 12953313437)) (lf 48933703852103) (lf 16040927463) (lf 3473719)) (node (node (lf 15906218125) (lf 16845553686) (lf 15906218125) (lf 15906218125)) (lf 8707854107422429315212) (lf 9298226494919463764140) (lf 3195253))) (node (node (node (lf 2617434119) (lf 139651667968076) (lf 2617434119) (lf 2617434119)) (node (lf 4362543159) (lf 16846274670) (lf 4362543159) (lf 4362543159)) (lf 66526963769431) (lf 136905775538359)) (node (node (lf 12013723795) (lf 138551351017536) (lf 12013723795) (lf 12013723795)) (node (lf 12953575607) (lf 8560172056890246201400) (lf 12953575607) (lf 12953575607)) (lf 1843297) (lf 14093884496544365527102)) (node (node (lf 125356406571173) (lf 1130511267736879112) (lf 125356406571173) (lf 125356406571173)) (lf 114912455614661) (lf 7584161865) (lf 3293509)) (node (node (lf 131403384938639) (lf 1130534359494672422) (lf 131403384938639) (lf 131403384938639)) (lf 1071978770662473870) (lf 17114718443) (lf 3383707))) (node (node (node (lf 109960357789828) (lf 94568603549726) (lf 109960357789828) (lf 109960357789828)) (node (lf 499755) (lf 7305793433487435923464) (lf 499755) (lf 499755)) (lf 104576584825608356753915930) (lf 9150697582724241866934)) (node (node (lf 100615985488019) (lf 138552827412566) (lf 100615985488019) (lf 100615985488019)) (node (lf 175926223011896) (lf 118760409858116) (lf 175926223011896) (lf 175926223011896)) (lf 1990887) (lf 3383707)) (node (node (lf 3825524773) (lf 1130504670935449612) (lf 3825524773) (lf 3825524773)) (lf 128107668971721) (lf 9224444023324234301610) (lf 3277145)) (node (node (lf 16308936883) (lf 1130538758749208632) (lf 16308936883) (lf 16308936883)) (lf 132506252353737) (lf 132507192074449) (lf 1835104)))) (node (node (node (node (lf 80273610948740) (lf 139648580960286) (lf 80273610948740) (lf 80273610948740)) (node (lf 9002857885867424759972) (lf 1130534361642156102) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 16443285653) (lf 13724918087124272316468)) (node (node (lf 112711552835723) (lf 98967723868206) (lf 112711552835723) (lf 112711552835723)) (node (lf 4362575925) (lf 135249326424076) (lf 4362575925) (lf 4362575925)) (lf 6241755165) (lf 136905641238713)) (node (node (lf 10537312397) (lf 7379517383576880857140) (lf 10537312397) (lf 10537312397)) (lf 15503794375) (lf 9003074085041038983332) (lf 3162407)) (node (node (lf 11068316684945203691532) (lf 828747553519894548) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 59928820162573) (lf 132507057823917) (lf 3195245))) (node (node (node (lf 13221601413) (lf 138550679928886) (lf 13221601413) (lf 13221601413)) (node (lf 100617327796375) (lf 1071984265065775208) (lf 100617327796375) (lf 100617327796375)) (lf 122610110881991) (lf 16443547829)) (node (node (lf 11745222795) (lf 105565330604086) (lf 11745222795) (lf 11745222795)) (node (lf 16980091053) (lf 127554355527716) (lf 16980091053) (lf 16980091053)) (lf 6376054815) (lf 68727329366077)) (node (node (lf 12886196380) (lf 9150548943038434689100) (lf 12886196380) (lf 12886196380)) (lf 48933166964745) (lf 16577847527) (lf 3506491)) (node (node (lf 61026049777679) (lf 1071946881670430756) (lf 61026049777679) (lf 61026049777679)) (lf 16040730823) (lf 69826572574767) (lf 3424633))) (node (node (node (lf 10134560903) (lf 139654889193596) (lf 10134560903) (lf 10134560903)) (node (lf 66524816023605) (lf 16846340214) (lf 66524816023605) (lf 66524816023605)) (lf 1549304248956297288) (lf 136905775440087)) (node (node (lf 99516339626131) (lf 131954818023496) (lf 99516339626131) (lf 99516339626131)) (node (lf 12819292335) (lf 8560226100085774745656) (lf 12819292335) (lf 12819292335)) (lf 1585320401323098192) (lf 1148555360443678910)) (node (node (lf 3691372583) (lf 1044920334828765192) (lf 3691372583) (lf 3691372583)) (lf 119311039013063) (lf 136905372803273) (lf 3227975)) (node (node (lf 16174817455) (lf 16845684774) (lf 16174817455) (lf 16174817455)) (lf 62128917192781) (lf 17114718383) (lf 3506559))) (node (node (node (lf 13422895236) (lf 112160789856286) (lf 13422895236) (lf 13422895236)) (node (lf 1564861) (lf 7674737322161552801800) (lf 1564861) (lf 1564861)) (lf 2056413) (lf 66528440393833)) (node (node (lf 118208171532423) (lf 136355548954736) (lf 118208171532423) (lf 118208171532423)) (node (lf 1459221259950293061) (lf 8560226107782356140102) (lf 1459221259950293061) (lf 1459221259950293061)) (lf 7315726437) (lf 3178765)) (node (node (lf 7046897703) (lf 1130531059214909452) (lf 7046897703) (lf 7046897703)) (lf 8560262142083443769540) (lf 68727060930661) (lf 3375457)) (node (node (lf 31339638579237) (lf 1130517868833275972) (lf 31339638579237) (lf 31339638579237)) (lf 1990867) (lf 16175177937) (lf 2080894)))) (node (node (node (node (lf 4630585349) (lf 131952938975276) (lf 4630585349) (lf 4630585349)) (node (lf 9002857885867424645268) (lf 1130522267685158992) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1098997070428668052) (lf 16980549875)) (node (node (lf 112711552966797) (lf 112161863598126) (lf 112711552966797) (lf 112711552966797)) (node (lf 4094074909) (lf 118756785979406) (lf 4094074909) (lf 4094074909)) (lf 16980386013) (lf 1121531563521802424)) (node (node (lf 52228882882575) (lf 7896107283534492270646) (lf 52228882882575) (lf 52228882882575)) (lf 14430036103) (lf 7047274535) (lf 3162411)) (node (node (lf 11068532865973856010252) (lf 16845537300) (lf 11068532865973856010252) (lf 11068532865973856010252)) (lf 130306155323589) (lf 139104127590605) (lf 3162479))) (node (node (node (lf 1105927) (lf 139650862661696) (lf 1105927) (lf 1105927)) (node (lf 7010591510958326464662) (lf 15570526312) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 118211661586583) (lf 69827109511223)) (node (node (lf 11745353871) (lf 136351656640566) (lf 11745353871) (lf 11745353871)) (node (lf 4362592287) (lf 107763280150566) (lf 4362592287) (lf 4362592287)) (lf 17114603743) (lf 1139548161054703836)) (node (node (lf 15033958556) (lf 1130481580922486792) (lf 15033958556) (lf 15033958556)) (lf 44535120437257) (lf 16577781927) (lf 3408193)) (node (node (lf 11745452199) (lf 1130504672680280102) (lf 11745452199) (lf 11745452199)) (lf 16040681615) (lf 13503521126143666995246) (lf 3375485))) (node (node (node (lf 11208351879) (lf 100066027552796) (lf 11208351879) (lf 11208351879)) (node (lf 136901614297269) (lf 6789149491433807593480) (lf 136901614297269) (lf 136901614297269)) (lf 136904298930391) (lf 140204310421687)) (node (node (lf 10537312389) (lf 117661435084876) (lf 10537312389) (lf 10537312389)) (node (lf 17114325167) (lf 129754720993336) (lf 17114325167) (lf 17114325167)) (lf 843877) (lf 3162371)) (node (node (lf 100617059360903) (lf 1130537656016338952) (lf 100617059360903) (lf 100617059360903)) (lf 119310502125705) (lf 1117020816129425608) (lf 3244363)) (node (node (lf 131954281660588) (lf 972878684984377400) (lf 131954281660588) (lf 131954281660588)) (lf 15101206733) (lf 62129856946257) (lf 1409068))) (node (node (node (lf 5033287691) (lf 138549069316126) (lf 5033287691) (lf 5033287691)) (node (lf 2056381) (lf 114358336749576) (lf 2056381) (lf 2056381)) (lf 2056415) (lf 66528440164409)) (node (node (lf 963870386419851410) (lf 139654620758136) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 13758963909) (lf 129756331606096) (lf 13758963909) (lf 13758963909)) (lf 7315693637) (lf 3277079)) (node (node (lf 7046733833) (lf 16845471756) (lf 7046733833) (lf 7046733833)) (lf 8560262142083443769480) (lf 68726792429613) (lf 3490145)) (node (node (lf 64325255864357) (lf 1130531062973005892) (lf 64325255864357) (lf 64325255864357)) (lf 14564352197) (lf 7986913395) (lf 109961632350236))))) (node (node (node (node (node (lf 1161938600137375748) (lf 95668115193886) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 134702322573461) (lf 16845930564) (lf 134702322573461) (lf 134702322573461)) (lf 16443482329) (lf 9224480056519836713138)) (node (node (lf 7453250302387237781643) (lf 109962706092076) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1466539) (lf 90169349013516) (lf 1466539) (lf 1466539)) (lf 2056395) (lf 13872496543863466033208)) (node (node (lf 1286299) (lf 9150485866255372320796) (lf 1286299) (lf 1286299)) (node (lf 1026932878649892996) (lf 134154915053656) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 15638241477) (lf 3522845)) (node (node (lf 11745468587) (lf 1130531059349127182) (lf 11745468587) (lf 11745468587)) (lf 15772262603) (lf 132507057873101) (lf 3228003))) (node (node (node (lf 4630814725) (lf 138550143057966) (lf 4630814725) (lf 4630814725)) (node (lf 93696104730989123407855654) (lf 1130533263338471512) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 65426915254343) (lf 139104933028021)) (node (node (lf 1171471) (lf 138550143057966) (lf 1171471) (lf 1171471)) (node (lf 12953559221) (lf 6789149506826970382372) (lf 12953559221) (lf 12953559221)) (lf 16980353229) (lf 1040507)) (node (node (lf 12819095703) (lf 9298059838636526469184) (lf 12819095703) (lf 12819095703)) (lf 48933166964805) (lf 7986798631) (lf 3277107)) (node (node (lf 11611185293) (lf 1130533258909286422) (lf 11611185293) (lf 11611185293)) (lf 8117504253868195217548) (lf 9298240007368016167084) (lf 3457393))) (node (node (node (lf 1543626759) (lf 131955086458956) (lf 1543626759) (lf 1543626759)) (node (lf 35737953558581) (lf 16846258284) (lf 35737953558581) (lf 35737953558581)) (lf 9076798001593970114710) (lf 113038991888536552793096246)) (node (node (lf 5570224147) (lf 123158187999296) (lf 5570224147) (lf 5570224147)) (node (lf 4228243487) (lf 134151559610406) (lf 4228243487) (lf 4228243487)) (lf 2089183) (lf 2089087)) (node (node (lf 125906229502117) (lf 1130494775062216712) (lf 125906229502117) (lf 125906229502117)) (lf 48933703852041) (lf 7047258185) (lf 3195205)) (node (node (lf 12819226767) (lf 1044926383417786406) (lf 12819226767) (lf 12819226767)) (lf 1071971074081079438) (lf 17114734831) (lf 3506557))) (node (node (node (lf 1122313) (lf 136349911810076) (lf 1122313) (lf 1122313)) (node (lf 136352328261814) (lf 7674674271766769500168) (lf 136352328261814) (lf 136352328261814)) (lf 136904298930377) (lf 9372063017957968363734)) (node (node (lf 47830836371463) (lf 139651667968076) (lf 47830836371463) (lf 47830836371463)) (node (lf 1441187619047702584) (lf 108864805060676) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 1925349) (lf 3482023)) (node (node (lf 126455515504774) (lf 1130484879725854732) (lf 126455515504774) (lf 126455515504774)) (lf 128107668906181) (lf 15906726059) (lf 3424599)) (node (node (lf 11289920813158069854226) (lf 1071957876786708536) (lf 11289920813158069854226) (lf 11289920813158069854226)) (lf 123709085556937) (lf 1657386792527921232) (lf 1638472)))) (node (node (node (node (lf 1138823) (lf 131951999451166) (lf 1138823) (lf 1138823)) (node (lf 103915996881045) (lf 1130531063107223622) (lf 103915996881045) (lf 103915996881045)) (lf 16443449493) (lf 68727329300533)) (node (node (lf 9887797121270128132100) (lf 136350985551916) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 2056363) (lf 118756651761676) (lf 2056363) (lf 2056363)) (lf 8389402717) (lf 136905775456441)) (node (node (lf 10478164998020038606868) (lf 9371846796239801221150) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 12027736550504451858438) (lf 15906676901) (lf 3178789)) (node (node (lf 15772016811) (lf 1130537656418992142) (lf 15772016811) (lf 15772016811)) (lf 1679437) (lf 130307900154029) (lf 3178857))) (node (node (node (lf 13221568645) (lf 139650057355316) (lf 13221568645) (lf 13221568645)) (node (lf 101717107859607) (lf 1130538760896692312) (lf 101717107859607) (lf 101717107859607)) (lf 65426780905495) (lf 16980549861)) (node (node (lf 9961448981879698046982) (lf 131953475846196) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 12685058205) (lf 108862657576996) (lf 12685058205) (lf 12685058205)) (lf 8523620447) (lf 2056427)) (node (node (lf 15100797085) (lf 9371909869724328706120) (lf 15100797085) (lf 15100797085)) (lf 57729796874311) (lf 16577798375) (lf 3359035)) (node (node (lf 130303739076749) (lf 747687708499165220) (lf 130303739076749) (lf 130303739076749)) (lf 8707854109071898083468) (lf 9298240007367613317292) (lf 3277173))) (node (node (node (lf 4764917767) (lf 136355548954736) (lf 4764917767) (lf 4764917767)) (node (lf 66524816023607) (lf 1130538762775740532) (lf 66524816023607) (lf 66524816023607)) (lf 66526963769417) (lf 140204444672231)) (node (node (lf 7748434236364146507923) (lf 139650862661696) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953575599) (lf 107764488110136) (lf 12953575599) (lf 12953575599)) (lf 1585320401457348696) (lf 115457101795695841518534718)) (node (node (lf 125355869642884) (lf 1130512367248523272) (lf 125355869642884) (lf 125355869642884)) (lf 119310502125765) (lf 108807751488355205487820872) (lf 3342661)) (node (node (lf 8781505959233624260750) (lf 1130537658029604902) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 1712209) (lf 16040943791) (lf 3408255))) (node (node (node (lf 109960357789828) (lf 95668115193886) (lf 109960357789828) (lf 109960357789828)) (node (lf 516139) (lf 7674728314962298044424) (lf 516139) (lf 516139)) (lf 1827037) (lf 9372063017957162926262)) (node (node (lf 118208171532435) (lf 131956428636256) (lf 118208171532435) (lf 118208171532435)) (node (lf 1581247) (lf 129755526299716) (lf 1581247) (lf 1581247)) (lf 1990891) (lf 3178761)) (node (node (lf 2617548809) (lf 1130511268005314572) (lf 2617548809) (lf 2617548809)) (lf 119311039013001) (lf 1941613) (lf 3391835)) (node (node (lf 12282388627) (lf 12349300792) (lf 12282388627) (lf 12282388627)) (lf 1080987069898653896) (lf 16175194345) (lf 1966192)))) (node (node (node (node (lf 1089541) (lf 95669054717996) (lf 1089541) (lf 1089541)) (node (lf 9002857885867424759956) (lf 1130537660177088582) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1098999269854691524) (lf 13724936103172250566708)) (node (node (lf 95118293049477) (lf 100067235512366) (lf 95118293049477) (lf 95118293049477)) (node (lf 4362575917) (lf 90169483231246) (lf 4362575917) (lf 4362575917)) (lf 8389369885) (lf 136905641107641)) (node (node (lf 8117414155484147122316) (lf 7896107282434980642868) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 13490512007) (lf 1892455) (lf 3211559)) (node (node (lf 11068532865973856059428) (lf 1130504671472320532) (lf 11068532865973856059428) (lf 11068532865973856059428)) (lf 59928551661581) (lf 139104396091597) (lf 3244397))) (node (node (node (lf 11074183301) (lf 139650191573046) (lf 11074183301) (lf 11074183301)) (node (lf 135801968418967) (lf 1130534363923857512) (lf 135801968418967) (lf 135801968418967)) (lf 135804250415303) (lf 9298276040563618513076)) (node (node (lf 96217938911367) (lf 109963377180726) (lf 96217938911367) (lf 96217938911367)) (node (lf 16980091037) (lf 129753378816036) (lf 16980091037) (lf 16980091037)) (lf 8523603999) (lf 14020088513050675216444)) (node (node (lf 15033680028) (lf 9298276023513268551766) (lf 15033680028) (lf 15033680028)) (lf 57729259986953) (lf 16040911047) (lf 3522875)) (node (node (lf 11142328850567594852390) (lf 11007123492) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 14027382927) (lf 69826438324271) (lf 3449251))) (node (node (node (lf 11208302727) (lf 86871887822876) (lf 11208302727) (lf 11208302727)) (node (lf 8120639541) (lf 6125057697579801018376) (lf 8120639541) (lf 8120639541)) (lf 15101272279) (lf 136905775440055)) (node (node (lf 10537312403) (lf 136352864600136) (lf 10537312403) (lf 10537312403)) (node (lf 12819292319) (lf 114361557975096) (lf 12819292319) (lf 12819292319)) (lf 15101321433) (lf 1148555360443547838)) (node (node (lf 6912598055) (lf 1130531058946473992) (lf 6912598055) (lf 6912598055)) (lf 128107132035271) (lf 9150666052579048063176) (lf 3260743)) (node (node (lf 16174817453) (lf 882806692436803640) (lf 16174817453) (lf 16174817453)) (lf 62128917192777) (lf 9372026984762366017710) (lf 3539327))) (node (node (node (lf 1138699) (lf 117658348077086) (lf 1138699) (lf 1138699)) (node (lf 1548467) (lf 8560181037701221892104) (lf 1548467) (lf 1548467)) (lf 1810587) (lf 66528440393785)) (node (node (lf 118209782210711) (lf 138554572243056) (lf 118209782210711) (lf 118209782210711)) (node (lf 11953940561512800755716) (lf 114362497499206) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 7852597349) (lf 3326221)) (node (node (lf 7046750217) (lf 1130533258238197772) (lf 7046750217) (lf 7046750217)) (lf 7969930299079227113608) (lf 68727060930637) (lf 3408225)) (node (node (lf 31339638579221) (lf 972885282054144068) (lf 31339638579221) (lf 31339638579221)) (lf 1728659) (lf 16175145169) (lf 86871887822876)))) (node (node (node (node (lf 1409392645) (lf 138550008840236) (lf 1409392645) (lf 1409392645)) (node (lf 1499191) (lf 1130531063778312272) (lf 1499191) (lf 1499191)) (lf 1098999269451923604) (lf 139104664576181)) (node (node (lf 774704907278172292) (lf 117659421818926) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 8389107765) (lf 101165002326036) (lf 8389107765) (lf 8389107765)) (lf 15101304989) (lf 9187586568371679461560)) (node (node (lf 10551960965571011592206) (lf 8855337975369133785142) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 15503777927) (lf 7986864231) (lf 3391789)) (node (node (lf 11611234469) (lf 1130494776001740822) (lf 11611234469) (lf 11611234469)) (lf 114912724033677) (lf 139104127590573) (lf 3211631))) (node (node (node (lf 1006706695) (lf 112163608428616) (lf 1006706695) (lf 1006706695)) (node (lf 9076653869361651925158) (lf 16846225512) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 135804116066455) (lf 66528440148023)) (node (node (lf 783713206178758790) (lf 138550679928886) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 8523358271) (lf 108862791794726) (lf 8523358271) (lf 8523358271)) (lf 15101321375) (lf 1139548161054703804)) (node (node (lf 3557138469) (lf 1130484879457419272) (lf 3557138469) (lf 3557138469)) (lf 57730333745221) (lf 15503777959) (lf 3506497)) (node (node (lf 11745452175) (lf 1130511269750145062) (lf 11745452175) (lf 11745452175)) (lf 14966907023) (lf 140203907735787) (lf 3391869))) (node (node (node (lf 13355835527) (lf 109961632350236) (lf 13355835527) (lf 13355835527)) (node (lf 136902151184567) (lf 8560036922513145774088) (lf 136902151184567) (lf 136902151184567)) (lf 136903762043081) (lf 140204310323415)) (node (node (lf 12147990677) (lf 123158993305676) (lf 12147990677) (lf 12147990677)) (node (lf 17114325151) (lf 130854232637496) (lf 17114325151) (lf 17114325151)) (lf 942181) (lf 3187075)) (node (node (lf 127005875364007) (lf 1130538755527983112) (lf 127005875364007) (lf 127005875364007)) (lf 128106595147913) (lf 1117024664621465800) (lf 3391821)) (node (node (lf 16107700398) (lf 1130522266074546232) (lf 16107700398) (lf 16107700398)) (lf 16174948557) (lf 62129856913489) (lf 1425454))) (node (node (node (lf 9597722763) (lf 139648580960286) (lf 9597722763) (lf 9597722763)) (node (lf 1564851) (lf 118756383326216) (lf 1564851) (lf 1564851)) (lf 1826971) (lf 66528306077785)) (node (node (lf 963870385950048390) (lf 139654889193596) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 13490495621) (lf 134154378182736) (lf 13490495621) (lf 13490495621)) (lf 7852564549) (lf 3375389)) (node (node (lf 7046897673) (lf 1130494775464869902) (lf 7046897673) (lf 7046897673)) (lf 8560262142083443753096) (lf 68726792233005) (lf 3514795)) (node (node (lf 64325255864341) (lf 1130533261996294212) (lf 64325255864341) (lf 64325255864341)) (lf 16443449555) (lf 16577896691) (lf 131951865233436))))) (node (node (node (node (node (lf 1106053) (lf 105563719991326) (lf 1106053) (lf 1106053)) (node (lf 103916265447589) (lf 1130517868967493702) (lf 103916265447589) (lf 103916265447589)) (lf 14832836757) (lf 2007157)) (node (node (lf 1155085) (lf 112161729380396) (lf 1155085) (lf 1155085)) (node (lf 1466523) (lf 101164465455116) (lf 1466523) (lf 1466523)) (lf 1663131) (lf 136905775554793)) (node (node (lf 1302683) (lf 9150503880653881835548) (lf 1302683) (lf 1302683)) (node (lf 1630279) (lf 135254426697816) (lf 1630279) (lf 1630279)) (lf 15638241445) (lf 3359007)) (node (node (lf 11611234443) (lf 1130533258372415502) (lf 11611234443) (lf 11611234443)) (lf 13758980235) (lf 132507057873069) (lf 3260771))) (node (node (node (lf 9463472261) (lf 139649654702126) (lf 9463472261) (lf 9463472261)) (node (lf 93696104730989123407855638) (lf 1071975468972752984) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 48934106488855) (lf 16712114405)) (node (node (lf 25840603750411) (lf 100067638165556) (lf 25840603750411) (lf 25840603750411)) (node (lf 12953559213) (lf 91270471270436) (lf 12953559213) (lf 12953559213)) (lf 14832738461) (lf 2072827)) (node (node (lf 14966579351) (lf 8855355999663247949896) (lf 14966579351) (lf 14966579351)) (lf 57729259987013) (lf 6912794663) (lf 3359031)) (node (node (lf 15906218149) (lf 1130537656955863062) (lf 15906218149) (lf 15906218149)) (lf 8707800064226900869260) (lf 8855504637150434525356) (lf 3482023))) (node (node (node (lf 2617368583) (lf 136353133035596) (lf 2617368583) (lf 2617368583)) (node (lf 3825655861) (lf 1108016360619688046) (lf 3825655861) (lf 3825655861)) (lf 1777753) (lf 140204444672243)) (node (node (lf 10134659219) (lf 131954281152576) (lf 10134659219) (lf 10134659219)) (node (lf 8523341871) (lf 7305793459875714990136) (lf 8523341871) (lf 8523341871)) (lf 1826975) (lf 14093884496544902529086)) (node (node (lf 125906229436549) (lf 828747552714588168) (lf 125906229436549) (lf 125906229436549)) (lf 57729796874249) (lf 66528037642313) (lf 3227973)) (node (node (lf 16040583343) (lf 1130531060959739942) (lf 16040583343) (lf 16040583343)) (lf 1071978771065159822) (lf 140203907735727) (lf 3539325))) (node (node (node (lf 1188989884648439812) (lf 138548935098396) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 136352328261812) (lf 8560117987306438590472) (lf 136352328261812) (lf 136352328261812)) (lf 1117015867454570696) (lf 9372063017957968363702)) (node (node (lf 47832447049751) (lf 131955757547606) (lf 47832447049751) (lf 47832447049751)) (node (lf 175926223028284) (lf 8560226106682844512324) (lf 175926223028284) (lf 175926223028284)) (lf 1990885) (lf 3514795)) (node (node (lf 126456052375686) (lf 738675560435449868) (lf 126456052375686) (lf 126456052375686)) (lf 119310502109321) (lf 16040943819) (lf 3178841)) (node (node (lf 12282405043) (lf 1130534360702631992) (lf 12282405043) (lf 12282405043)) (lf 132505178579145) (lf 132507192107241) (lf 1671244)))) (node (node (node (node (lf 1204359) (lf 136350046027806) (lf 1204359) (lf 1204359)) (node (lf 134702322458773) (lf 1130533262130511942) (lf 134702322458773) (lf 134702322458773)) (lf 16443482309) (lf 13724936103172250681444)) (node (node (lf 95118293049483) (lf 138550008840236) (lf 95118293049483) (lf 95118293049483)) (node (lf 2056347) (lf 127552744914956) (lf 2056347) (lf 2056347)) (lf 6510321693) (lf 136905775325369)) (node (node (lf 10478164998020038606860) (lf 9371846803936382615596) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 1468229559387742214) (lf 16443547813) (lf 3260709)) (node (node (lf 1053937981860438154) (lf 16845488142) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 59928820162629) (lf 139104396091621) (lf 3211625))) (node (node (node (lf 10000375941) (lf 105565330604086) (lf 10000375941) (lf 10000375941)) (node (lf 135802102669479) (lf 16846094424) (lf 135802102669479) (lf 135802102669479)) (lf 103367511432038939215151126) (lf 139104664461493)) (node (node (lf 96217938911371) (lf 136351522422836) (lf 96217938911371) (lf 96217938911371)) (node (lf 16980091061) (lf 114360215797796) (lf 16980091061) (lf 16980091061)) (lf 6510338079) (lf 2072701)) (node (node (lf 15101075615) (lf 9150666034429723279432) (lf 15101075615) (lf 15101075615)) (lf 44535120453641) (lf 15638257863) (lf 3391803)) (node (node (lf 8707709974640019669132) (lf 828752501791981604) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 14027415751) (lf 1957999) (lf 3228023))) (node (node (node (lf 4765048839) (lf 138554572243056) (lf 4765048839) (lf 4765048839)) (node (lf 8120639543) (lf 16846323828) (lf 8120639543) (lf 8120639543)) (lf 1549304248486510664) (lf 140204444672215)) (node (node (lf 1220629) (lf 112163608428616) (lf 1220629) (lf 1220629)) (node (lf 12953575583) (lf 7674737348549831868472) (lf 12953575583) (lf 12953575583)) (lf 1585320401457348688) (lf 140204310388927)) (node (node (lf 125356406513796) (lf 1130517864806744072) (lf 125356406513796) (lf 125356406513796)) (lf 128106595147973) (lf 136905372803301) (lf 3162439)) (node (node (lf 12953444525) (lf 1130538757541249062) (lf 12953444525) (lf 12953444525)) (lf 53331750395977) (lf 17114718439) (lf 3441023))) (node (node (node (lf 109960357789828) (lf 98966650126366) (lf 109960357789828) (lf 109960357789828)) (node (lf 417835) (lf 8560172030501967134728) (lf 417835) (lf 417835)) (lf 1810643) (lf 9372058511608756486326)) (node (node (lf 118209782145171) (lf 136354475212896) (lf 118209782145171) (lf 118209782145171)) (node (lf 1581241) (lf 130855037943876) (lf 1581241) (lf 1581241)) (lf 133056612319460) (lf 3211529)) (node (node (lf 7046750245) (lf 1130512367516958732) (lf 7046750245) (lf 7046750245)) (lf 128107132035209) (lf 68727060930667) (lf 3490139)) (node (node (lf 1089971177462849682) (lf 16845832248) (lf 1089971177462849682) (lf 1089971177462849682)) (lf 1728595) (lf 132507057856721) (lf 2031736)))) (node (node (node (node (lf 872488965) (lf 109962706092076) (lf 872488965) (lf 872488965)) (node (lf 9002839869819446395028) (lf 1130538759688732742) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 990910679371776148) (lf 16712114419)) (node (node (lf 112710479093893) (lf 105564793733166) (lf 112710479093893) (lf 112710479093893)) (node (lf 8389140541) (lf 101164599672846) (lf 8389140541) (lf 8389140541)) (lf 1843421) (lf 136904835801273)) (node (node (lf 1302559) (lf 9298059832039456702516) (lf 1302559) (lf 1302559)) (lf 118210990497927) (lf 7449944167) (lf 3227943)) (node (node (lf 11068532857727317475340) (lf 1130512368053829652) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 100344827939109294114947084) (lf 139104396091565) (lf 3260781))) (node (node (node (lf 13221798021) (lf 136352327729216) (lf 13221798021) (lf 13221798021)) (node (lf 105015642742935) (lf 1130537662458789992) (lf 105015642742935) (lf 105015642742935)) (lf 119311441649815) (lf 2023543)) (node (node (lf 10671480967) (lf 112162400469046) (lf 10671480967) (lf 10671480967)) (node (lf 4362592311) (lf 130852890460196) (lf 4362592311) (lf 4362592311)) (lf 15101321431) (lf 14020088513050138345532)) (node (node (lf 123158188507292) (lf 9298276037806919712880) (lf 123158188507292) (lf 123158188507292)) (lf 48933703852101) (lf 16040911015) (lf 3350935)) (node (node (lf 11142328842320922066958) (lf 16845668388) (lf 11142328842320922066958) (lf 11142328842320922066958)) (lf 16040681671) (lf 69826438291503) (lf 3187075))) (node (node (node (lf 13355786375) (lf 95667980976156) (lf 13355786375) (lf 13355786375)) (node (lf 8120705081) (lf 6789140484234552836104) (lf 8120705081) (lf 8120705081)) (lf 14564384969) (lf 136905775308983)) (node (node (lf 12147925139) (lf 138551887888456) (lf 12147925139) (lf 12147925139)) (node (lf 17114325175) (lf 118759604551736) (lf 17114325175) (lf 17114325175)) (lf 15101272273) (lf 1148555359906676926)) (node (node (lf 6912663591) (lf 1130533257969762312) (lf 6912663591) (lf 6912663591)) (lf 114912455614601) (lf 1117024664621465828) (lf 3342663)) (node (node (lf 12886327468) (lf 1130511270958104632) (lf 12886327468) (lf 12886327468)) (lf 1513271052884082760) (lf 1974385) (lf 1277980))) (node (node (node (lf 1006739467) (lf 131951999451166) (lf 1006739467) (lf 1006739467)) (node (lf 1548459) (lf 108860778528776) (lf 1548459) (lf 1548459)) (lf 1827027) (lf 66528440295513)) (node (node (lf 819742003734659206) (lf 139654083887216) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1459221259681832964) (lf 129755660517446) (lf 1459221259681832964) (lf 1459221259681832964)) (lf 7047258181) (lf 3162383)) (node (node (lf 3825508361) (lf 1130538755796418572) (lf 3825508361) (lf 3825508361)) (lf 8560226109437932765320) (lf 68727060930605) (lf 3440993)) (node (node (lf 64324987412517) (lf 1130522266879852612) (lf 64324987412517) (lf 64324987412517)) (lf 16309215443) (lf 1085498367919587536) (lf 95667980976156)))) (node (node (node (node (lf 2483134469) (lf 139649520484396) (lf 2483134469) (lf 2483134469)) (node (lf 31339772698647) (lf 16846028880) (lf 31339772698647) (lf 31339772698647)) (lf 1098999269854576788) (lf 16443662517)) (node (node (lf 918828891447050372) (lf 123156980039726) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 4094009373) (lf 90170020102166) (lf 4094009373) (lf 4094009373)) (lf 1810637) (lf 1121531562716496056)) (node (node (lf 10551960982613777399830) (lf 9371846809433940754486) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 1035945575462789254) (lf 7449927751) (lf 3457325)) (node (node (lf 11611234445) (lf 1130504671606538262) (lf 11611234445) (lf 11611234445)) (lf 130306155323533) (lf 130307497500845) (lf 3244399))) (node (node (node (lf 1543577607) (lf 123158724870216) (lf 1543577607) (lf 1543577607)) (node (lf 9076653869361651925142) (lf 1130534364192292972) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 9076798002144061571270) (lf 69826975260759)) (node (node (lf 1543675923) (lf 139650191573046) (lf 1543675923) (lf 1543675923)) (node (lf 4228309039) (lf 118758396592166) (lf 4228309039) (lf 4228309039)) (lf 1827031) (lf 1139548161054572732)) (node (node (lf 3557072901) (lf 1130485978969063432) (lf 3557072901) (lf 3557072901)) (lf 48933166948361) (lf 9076870068535266164902) (lf 3522881)) (node (node (lf 12819226791) (lf 1130512369261789222) (lf 12819226791) (lf 12819226791)) (lf 16040648847) (lf 16175194347) (lf 3416479))) (node (node (node (lf 11208417415) (lf 112160655638556) (lf 11208417415) (lf 11208417415)) (node (lf 136902151184565) (lf 91268592222216) (lf 136902151184565) (lf 136902151184565)) (lf 15101272265) (lf 140204310323383)) (node (node (lf 12147925125) (lf 131955086458956) (lf 12147925125) (lf 12147925125)) (node (lf 1581121) (lf 134152767569976) (lf 1581121) (lf 1581121)) (lf 942187) (lf 3227907)) (node (node (lf 127005338427527) (lf 10402988040) (lf 127005338427527) (lf 127005338427527)) (lf 119311039013061) (lf 1117024664621449416) (lf 3178833)) (node (node (lf 16107700396) (lf 1044936279022436408) (lf 16107700396) (lf 16107700396)) (lf 15101206729) (lf 62129722695761) (lf 1474612))) (node (node (node (lf 11476770955) (lf 95669054717996) (lf 11476770955) (lf 11476770955)) (node (lf 1564843) (lf 127552476479496) (lf 1564843) (lf 1564843)) (lf 1728715) (lf 66528306077753)) (node (node (lf 963870386419851398) (lf 9150359765465805717532) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 15369609413) (lf 135253889826896) (lf 15369609413) (lf 15369609413)) (lf 6778560549) (lf 3391773)) (node (node (lf 1400875) (lf 828747553117241358) (lf 1400875) (lf 1400875)) (lf 1663051) (lf 110016382146554406048989228) (lf 3539297)) (node (node (lf 64324987297813) (lf 1130534361507938372) (lf 64324987297813) (lf 64324987297813)) (lf 14564352149) (lf 16443662515) (lf 136349911810076))))))
set_option maxRecDepth 524288 in
private def p18727 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9c4620876e988f01dc0554bbb80462eea622c05500d10e8628583a09887077458d81de963b0b4c58e4c418efa1cca5f6c05517d91c6639b8718987f00a461ec05300d130ee1c183a89873014c07e800b00d130de02a806e968f08e45a34b4d8d122d3261ac47f088930ce0d880aa986308bc617c53b02c5303e1c183c0977713dc17b441188222eea3a7cbe1084a303c3a74be589ee2f925fdc56517f505a602f823902d130b628c830a985702cc0094c29845a2cc25f6c53b17d92d862e98b608f7319ac273855a8df7018437d43ff87fe12221dec3bd091110f6030843d063d1e0e2b085bb09c21e743dc878296cb12b45b24c278bda15623c9c7b90f250f261c18488878b0f1423c83c88def1edc37b479f8f621e7a612c12301f11cb63e5872d04e1308e17781de984313a42ab4c1f8972136260ec5fd0cc9306e0e7813289b7136c1854c198de21cdc3ab8308883f00a4035441b883611bc20f4c178a5a155a60ac47f08f210fa5f8c02900d11d163a287b9009e2fc2609c02700d13046013806a981f1edc3b3844e981b11fc21f43a180660e820dec1bd0521302e0d885ba98130e0c1e34c07884e113a229c7450f721da42294c058ac215fa601c0bf01d11bee29783590df530061fa8488969f07045a743a187420c125ffc4bf09112ff628f830a97f706f40d080818102063a5fcc64709dd2fde0218be08bff17fc1484bf5869e15625c5c7b90f06138235cc5a30b4e1ae45c54bf38be2155a5f5c52f069e2faa377c6ef00cd2fc63a88b9e97df00bc089807f033e02725f6c22f02cd2fae282855a97d3063414846ef8dde1d125f3c01b17a52f9600d82f697c714c45ae4be18a4610941864bdf83862d3a5eec32100e12f6e1f8844497b306a40cf8290846308c41324bd788f20e8a5eac4ed0ba92f4e27e82f6885b148c216830c97a3140c348855a979f140c349855a979b00ac5e5c05700dd02a605487170df31ec437c46fb886e0c7a13ac7a10df5086e1b88070842f086c13a82169793040c35284ad05921b24385811e978f12fc188843e9663018c5984bc5898a17143684b3d85b62cf25e1c47308da0b5c36a40ff804e01a4006809e81f703fc00780fa978309442d64bbf806205225dec2bb095e2de22d6c8af04ae22a22d4c383078513962d684e50b511e9e3e1871f8f4e1c7a041c3c90782020c05e41518a2205425ddc40309112ee603e809c976f0b4c11d4bb5818e03e25d9c4e3176313942ea4baf8a16178a5d6c0dd04292eae03e80bc975301f404f4ba7852219b630181ee8cd319a4275866c82d314ec0b4473584e21d0439a47298f9e1ed4394463d8c7a18e445f4ba587e618125d1c7510f571ee43d54ba1830e004a5cfc52706152e76027830c8e1f1c3c3d6c7a10f592e6e0f38290973314dc27746ef8f721bba5cbc74f0f6e1bb23e0c347065a25323dec4ef0d56180424447b38a56155a371c71102811b863de86e10eea1332342c7c10d0a1b8c3d94b958f6e1d3a5c9c475090e0e925c8c05300d52e3e3f487e101ce1f625c6c4f706720bd25c5c1a105212e260c2808101792e1e31886be8147132416e86d68143028400480a296f32de42664b85893e0bec1d24b838d52130433086d497030b4435486470da92d4615c8b5096ff18b430d84ee96fb0a842be86b696f7133c5bcc2e716ef1dec3be873c8d831aa416884bb0daa14cc154849b0d822dd62b18b6a96e712ec5b8c6a905a21b5a5b7c4a50d812db61c486ad098a172c36b827f0ad52dae35386bf0d8217f428484ee96d300ac5b3c50f00e7082c0a7407180e6001c0384b65899e1b2c5b1c6e70ee52d8616d86d896bf141c2ac4b5d845a059a5adc2d70da52d6629e8164835f158c0d7440f8802103c2444b4f8a62059244ccb4f11312d5e24f83a896ab18ac34e4b5383ce08f25a8c29705cd262e06380fc8db31aa436c479b87e2122221dc49f09110ec63db879a875f0ebc1d8843b091126264c5898909111dc6288803706091d2e3b8874a81ef048c07b801101792d3e2d988d8969b17f43354b2b886e0d4c18f4085821602120ddc1bf03760a423b5c7a10ed51c1e5958706969712641c183db07492d165a287068dd71c1c3758773099d1e8e3d185e496931aa40b485370a761b625a3c53b02cd2d163e587729687036c06a80129683127c20b4b3f965a133a59ec6a9098a174c36b4b3b8a7a05a259cc49907ca0e923cac7b10f292cde24c83a4966b1a9c3604b338f721d12598c53d02cd2cbe3ca87b10e8d1c763df871c965b2c443ba4b2b8f961eea3b2c6e30ec91c463a587710e211b4e35486d28f93182c14e86b48bc7158c2d2455f8f92178a2aec55d09c6157a594c2eb0f891f263e487cb0f451e9606f8301083d1b9637287a4963f0a7c58f4b278dce1eea389c7130f6e1d0a592c6a705661684361473f8d461cfa38dc73b0dff1efc37f46dd962e0b8a0c1c6dd0e36060a591c0cf0c0e1062590c57703312c7e24a85770d6d2c760f38b1b830a0aac1484b19820212540864b1796221cea39fc4950d691ba6374873e8f031b743c084e08e471e9c39147218f961c8258ac0c700252c4e1f8841896231efc3de4b0f8e722c363e587068e171f4c381c77d0e151b9e3e587c889a70b9c268c7c90f961ce2175c6e70e050ba6175826905d111a6269846909a1) (ReplayFast.packedGroup 6 0x331c69280350429259e12d82148033006400b8966902b022c40a4d2f80860c32285c50b06be0e6c1824b97972e2fda696c3650d2e156a695c6e305e934a6082810709ae04d2135c4af04d5349e21a823e9a4b042408580128ef71284157877a8b23022c08745858b0a16442774d23891a1b7435b4c6587c20c4405d8c648acf1ab42b384889a43037c315841a9a3f03b407980129a3b0fc422b84169a37163c2c184ee8c3b187431784ee9a3312b46668b63099933361618ccc9a2f025c08a4d1588fe11e4221426b8242066e5a284cc832f066c1358196986b1b9c58682c919fa04842d780a50795302625f8c3507952bce1ee8c0895cf0e0c1d54a7995ce29e41948af294c70c8c19d8a629a27128c3118d11856a1afa5dbc4a9176d33d614a8cf49a1f193c26086d49a1b193c5e24d0b80ba0c7a684c5c705b61b5a171c2e31a0f13443644d0589362cd2681c2a91669340602d816099ff10f43da823c99fb0b2425a86ca99f70e2c0424cdf8a1a05325eac0cf19bd13ae2758bd499f3124435b4cf7898a2dc20cac1810f761f0c390871f0dca06d40ca816f0bc133362568ccc99eb06040cc4bb7856a2cd23bec4910ef9164e31286be82b7056c5db45878b26161c2774ce9896233a2679c2bd0d9133761598cdc99e309441714cef8b661b2a676c1e704291ca658b86b6844f089c39486c899bb126c66e4ceb8a6e058a0f6c6e70d9503360f683f5019933a631c86c899cf14340a74ce58a921792671c3f10881338618c84ee99bf181c10a422582a608922afc5b30abd33762cb8b348abf157c365472583c6054c39287230369336e225846899b30b243648cd78e16048266ac7cd16221d8a669c3f10829334659386b487fb0ff42444ccf8c861b22666c63b0d91332e0f1872c829300d40a44cc981c218dc11f4cc78a0e052a662c50700560532629c35d18a52c5602c8b149987141c2ab41cb80b6072a2f5c5eb0ab13306018814c97eb14145fa4cbf85de135c09c4cb3806a32ca65ec0350a1e083c0a74cbb831e0a4265cc4c5196f0b5c36a443383820762218c4330862122265ac2ef027531462828361006631421dec3b9077932ce2838cb18412053a27fc4ff05e932be2fa83610ab10e161c2856a995b079c11f4cab8d2e0dac2ae4ca98a5e1a5c1ac855a994f0674148430b8a3e010c00b8b970615329601e8bfd172f2e5c03346f38db61bcc0464ca38a1e053a650c1e705a608fa64fc50702992ffe1f88bfe993b127c61d4c9b805630f264cc42706560c3264bc511029d32561b6807099270dbc648c5f50ab1323e288814c991b06940a64c8b897e3022644c35b083d2d3602883ac80d7014403547618322077a1d6c02b00d10e9e1d384710759072e0e587be880f0b5411f43ff880e0ffa11cc53b04722d3226dc0210722136a3afc71f0e491cc626687310ee9136e1eb87610ebe2ccc5ca84da990f079c1084c85831a13ba641c47708fe0f1a640c4c7025131fe2b4807f031d31ee63d878e91e723cc22588e698fb14ac28085e70aad31ee59982f2971b0e3c5c64c798a0614b4343855698ef0e0c1d14c7585ae0a42639c4cb026911465f0842508a11dae27985df0a9911463aa876b08a131c622587e881c7038c36d4c6f972a2e7a636c499074531ae06b80cc963f008458f4c69898e0b540944005800a02aa633c02d0a0a0c12632c5c90789318e0f3821298c314b4346855a98bf008c5e94c5d83d20332002c6f90009316e20b847f074931661c183a498af01543e44c558a1630ea629c0570f61309e264812897e70e1c04244db89b60bd25e0c5010bce15625ddc69108392e1e22588d096fb14d418f4b218a02155258fc39117191f2e23b847f07851db6588876c8f93070c3dfc53702c91e9623687a48f6f12e42d4479f8f3e16ea3dac53d063d1ec6297831e8f4b11c41e146b98a121ae207bc05901ed1e861508b208f17014403447898a56309a3c3c50117e51e1616f8bc08efb1a8c5be477b8d4e2e1a360c6c116e51dbe24f87a4821b0404086412182060482087c101021d04460808110823f040c08f411d82060472363c6a50d8d1b3635286cc8d931a94364476d8d462c7a3b1c6a30f911ad635186b48d6f1a8c35b46cb8d4a1b2a3a0c33d17751c163a0870488d71df423547378efa1dea37ac7370de91bc639b86f08a531ed429447318f7e1cc236fc7bf0dbd1d763df875c8e4f1f2c39341e58f4207921c0c7b107011d6e3d887628e5f1edc39746db8f6e1b6a294c78b0a5113863c484e08eb31e1c27047338f0a1382235c76f08d51cc63b6846a87031d6c1c0472f8eb20e02138c73304e11c9639882708dbf1cbc13841e58e4a0792002c6df00091b6e36d800489db13b42d24bfd80922ff25fbc33317ed2e963558ba4978b1aa45e24b9f809e2e7a5b7c6a716dd2d7602f8b5c965701845954b5f8a622d7a066c1090199181635586048da31aa436846d58d521b5236bc6a90dad045608281148ad71ab42b546bf8d4e1afa35ec6a70d791aee35386ba8253041c09446c38d4e1b0a39fc2a30e7d2d1e02f8b4696c313145b0443d8a7210f25f1c05f17c52d3e02d8b4e97070b5c5c140a38d52028a59dc06316752c962528b2498a30e741824c4f80aa07040b24c4d88e20f1a625c05700d1114e2298bd2989317642a64c4188d6)) (q (ReplayFast.packedGroup 6 0x348e0f58290994f1e345ca8bfc84030aac1008ca69a23004407e4d058c0213ba0dac26f036933e617d83a29893127c6244cef84020a4266fc4c905ba1b62667c0dd022932de32d84ee98fb127c63e46dd856e1b72657c4b3024132961ec8b8499331ba41734c8f85aa0a42646c031191931f617d8c7698cf039c259811e98ab11fc1d14c49827630ce15580dd01360452613c57519f1309623180dd05f6106a32ac4ef0c96057411e464b8c96195427745bf8b7e170c277440783ce101a610c4bf078d157e163855e89b70c8c26d4b658d4a2d9260bc2971a45259e315896697f30b1c67749d1870627421cfc517073d0c2e197830a97eb14146574be7809a32625efc05918492e1e2268b868b230a7c2c84a21896a2882505c2c3141527d625c89f4936712e44d949ad855e26b24c4c2a313111936262864c930712644c1443380ae10ca27fc02509fd2f562978bf488730cfc5f34239887208e23c3c5310f0d10b6026842c93b7131c4ed4b97806e323a5c9c2a91a092cfe2548d108f6b018c3da4151806e0542523c48b07a6133a2c8c4930b21290e24982e50e361642519c0db0229259e0f380dd12cd289e3748b5094430b243644a118546125437f8b11021a2f5439f4a0b8962333a4fcc4bb196d27d61c183db078d279624c83e909b1277e14a82e093b70b6405d812893ab12b426649d198aa0e924e2c473022926e6255848f0999171e2e380a2936b03d463449b389320f6c26c49b1899a2d8c36449af89920b7436a49ad8c4a1af24c9c5c50145262624a810e8c9b173c32686d093070e0c1ed83a88e0b043c38287c70d6d25fe1f184d8928325041e349718b422dba4afc5cb09dd254e26581388dd71bac090494787ba30ea4a0cbab00ba0f023a0c64d17f11bb616e8c268b7315842dc443386ae30421cfc4f318910d7662984bf06ba319c24f83f107910e6e24f838317fd0dd6296868b0ab50d661ec85a886ab188c35f41ad80a20f0a0b1c4f705e9052e1a5803c82172cfc35b403d87361dc2014c0310359006652184330e8200644da80190be2140408d81a7006a052c01486ed007a155c12f81de807b17c4280827908ea13a435f85a4805314040d3814b02361bbc01885f1005213a42d285a70c4a2e4c1ec855c805314040d3814b02361bbc01885f11a6a155c31284e507b22e4a00cc48708fa35143c4816300520d5400c402982c60dd428085f10a62155c3a08637182e1a1c4a0811b034e001c692401986ea058c508802906b21e240858a27090e351423a847d090626241908741073e006401e41638a621f240e1805f18fa058a01ec03d172e291a1cfc5010be214c42ab878906423514243847d08ea120c08d81a7000e052c5ef816704b626245138a11148e279401e874e86eb11f42d787891a8a121c1ba835586aa0f1a1bacd45090e11f42d783ca821704140d5810b014200cc1cf8374928326cc5238177182e27923a0c02912bd1bbe01b811a8ddb00a413c828706e208540d38cc6886710cc52146918f5a184a219cd39005210cc34889b113bd1a464a38d3112a510ce014894306b2046c0d380350062001c00a80370f921a442f9843312be00a44a1894112fe00f43778a2112e227e419f807700ce32943768a0b0dee30cc5ac46ef807a27d40be899313aa276c37787408d23250c00387c913710d66014848704f211d41438d291a720d64286811b034e00d4018803702960e9410a8691128635044c146918be2337c3488c20928726bc4a9894302e6251a4c1c4871a520d6408d800708fa35224bfc9e502fa28ca4a0c98302fa25fa1accd391a5200a4243847d06e235044a089471a620d644a949419a5200a469c83711a82121c23e894106b2277a4a0cd29005234e41b88d41090e11f44d883598f120d641e14371935a25044a1816b128d042e082810b06e126d64da816d13a126e623e84871a820f1a4d7c9c51a6d26b64d7817702e226b24d7c9b902da26ba4efc9df02f626ba4d8c17d136134de4ef8175137127160be8171138934c60bc817d128126c64a9817713611e262f885311a690dc60d5809c835b14340d6814c805334e43c480291a6e041423e8475020e01c409a836f06e213623c4cd3f0436352c6988501090e11f4036805100ae1e241e54d4b88ea120c1b484169a6311d4241802d082e009c2f8802d090e11d46948371074a34c269fcd391a9a00ac69f8d4b13be26c40b589c49a97352c0bc81731359352e4d7816f137134fe0168c571a9634a469f4d4d9a7234de6a689df1a6e26c40b58c451389353669c8d371a9a05e40b78c45137135364d78173188a26b260bc68d182d34de015811a99bf17c428085a69883014469b411b834e337a08cc119023631026a5c48308ea105a3a7c67b0e9d32ae2fa8caa9a5b14146964d498f920f1a6a3c0a5078534e61778d389a8b042c083805b038202f26a0c1c100b61f246a0407380e6053c10484189a8712d40904d41890e11f45ac83c09a7f121c23e80711a7b0d6c1e04d3b892a0a8c35b49f586820d244fa4b5980c62d6269cc105020e04ca69bc057078534ce0828107026931f62b1853705020a1c2808d3318fa2e64325823e9a6b14042ac4cd9896a3362699c501050e120c2b18c7d09de1a4c34686049a63140413c84750ab2157427486910d7e168a692c279050e) (q (ReplayFast.packedGroup 6 0x3468846178c2e328a2a3c3d10a8d2db62c8871b1bcd1aee25084c516da1aec59a8b7f04e6173c36b41f5894207d26e8c08b0af237442c84b6b820e2dac0944c9d88ea327400c4bb189422dfc35f47b38f6614ac5d84b2797f22c9c6134d37964e1ada2f1c5010bc518d628786349a0b0e0c1ec83a296d706d41484235856a2daa0dac23503691b4e28386d28c43341424441f38b3a188435e41b5819619b20c9c153049e06d41124111820207cc0c9811094670ac469b462989460ac404a8a3285870b0c3144e2785520d52712c0f513b5388e14b86b69c43128c5ff4e1f8a721ef2708c4bf1c22308270dc09502292c3e2f185631c3525c615989708c4f2c3c64b45138c4e144a70ec50d0b450e6624f848907321072665c2bf199531362368c4c8c5312c43144b198c462c9238fcb190e7e033c38f435589420d5270dc4e30ba9386615e825305c9379639c86e719d1354658686e71a8633f40528d509af30e0c0e18db31bca0f1a6a8c5af0399340e2fe8666993b15b4681475f85ae35e20fcc52f09dd07d631186ba832707e40fa875f032507ce14c81f28e3f181c589470185ae35420fec2a303f909be0438c9c83e71bf4380872d0e3e09bc0f981928373141c0a741b7837209b40db4e17968211fc5c2451385fe144a70acb19155207fc39f4e138c4e1a82706c5ed0145325e15b82e498cf0b046334a5d806e325a0fec6ff16222c640fe873e85c30a5c52e82e0801f002c00780689947189c27746158062328a308c031005e084226ec61509ba18426c5ce0d1b16027a708c3cb06220fb2707c215006a084a706c00d000e027a705c4b50592047a704c2af0c621af2703c027186d350e1648d429c0b127c1d5847f0839380e366802b042137366e681cc9c0311dc0944b6182e6297a2e9c4c90176276c1c185d316c237fe1e38db307b210f26fec18b01222fca612c62b184937ee2838503042d35f618884bf1af92d0617d8b4081e303c40ad4147828e085a67dc18b19f537e61c48bfe8db3130436c4df7855a333c6fac0dd1bc5335e67e82c9096a335a366c2111bc2053232ac50d0b4918a632186cc8c33079c31486190ca92fa63568be89be717342e884ee9be313a42d240eb81e203ac0094d238d56348a6f7c02f0062085a6f6c2af0b251e6e24f879a9827304c013800d01392dae2548bb716d6158c05140d9894e0ab406c43a187e2107420c8457074137ae1fc84889bd313446f3c29505cd37961ec87b499c30f1c1e2838919c1259e1568966847f0b5411f4bad8c562eb26acc62b094635626f1cde119820842664c4b505922c343738cc89bc3084428782149bbf13142e2838307ba25026eec6370889376e03080fc9bb315b44a34c8f83ce323a6acc0dd162509c63818270833335640cc4c9d8ada0f7464e4dd7857a0b9a589c459162537560198bb8962f2eac0038bb894bb2c5c39f45e5893e0e8a2a3c5470bc9296e1688d5e94ab296c52a817914b9374e2408473082d3746380871f032d373e5cf8ad09b6314ac6d84dcd96620f2a6e5c0f101d62e823c8c7950f21372667d85d10026057e0af81cc96d726bc051853316d5360e61e8d8300d1371e29b85d49b8b131436b86d50b9632da6e1c00d02c1370604780849b7f0a8c58c4dbd86260f126ddc5871a8a13ba385c2c9096a1c2c67e4a73864e29ca6dcc1e7047534c61518d309b23021c6c84705854612543824db7969232026dac46d08e20f2a6d9c383079536c629686d89b5f0c444e2c4bf078108061558201034a08244e24dad93de28f40bc89b69b5727bc51e8da982fa25826d3c291090a02126d2c53b00b605926d1c0511b4601a2369c5570f6614b43694da3801202f26d0c4c50c9a257c36b4d9f89660b2450580e70e15367656c8d9b9b2605cc0b88a7e9b3325840b889d29b2f0b1c674420384060a426cac37f072d364e55c8a5f02ee2a9a6c8c2eb1311363e29984eb0ccd363602f87c8971301645c44d8b801603f26c4c05502cd361e32889ae993332643e34d8589622fe2619c4a7186508fe32b80f5047d333e2518cce9b0701446404d8180be30226bfc00702c135f63e584409ae7079c6b18b1d0d5635ca698cb190e7e033c6984d7b852e1ad26bcc6610db135de3128b3e9aeb165c4d64d7383ce2c7416986ad0ca935a6299866e99eb33d414a871d1ad135c60c68d4482d30b742648ceb02d2337a6afc5c51abd35be2628af296df16545b74d6d86220f12385c70b023d33265108cc9023d359e26385c91acd35ae237847f075535a639d82e69acf02ec57942db8ba60b6a6b2c6ad03120a426b1c2ab028a18a41094d61897e2bca6a8c6511aa134de04d8d369abf131436b4b49816e2d22615c0b91855357608481e9163502d624a82a31aba0432057c0b5015d036606c8d169abb2ca439f4d5b99ea356638f8700965f2cbc2bf4d5781a603640094d55893e33e25d6c2ad1759354e06e813a969302c4009416982d22d2402d86ec9aa3131436a4d4f850a09dc10940af815e004a6a6c1eb0c09352e1098215006a053216dc2db19be35260c280bb13b62d1c0e64d45871215aa6a0c1e9002534fe31486989a73127c17d8c55082934de25381149a6b00a410c4d318c0e086265bc65f196d3216156810503ce0b6c354865f0cb632141484d298062327a692c05b02cd) (ReplayFast.packedGroup 6 0x1c3c0a0413f907e153c3b040e38a0207d2064c13d1ba101e641f85010aa201e406481f51249032634685510a0e140403c80c904a22aa4338868b0d0e1a3427885510a0e153c280850505c601e406480e304a22b5c09f85050d1a1a1c3388adf08a62b32071c25109962b7c5668adb1552009409e82f70e8e1d243ca87ad0c1e137c2c0838d07a60fb457e40c9819207d448b40c9935a235a03cc2e3107e141428085070aa213c434686870962230403c80c9118e092c48940c98d0e1a342a885070a02141441f82e311820a5c278863704a203245668adf15b62aa415e86090aea15bc67884ff0e721d0c37387810b621b1a064c07905c614b4343868d0aa2141c2808505107e23042788251159a2b7c56d8aa90c1215d42b784ff0e862e543c080e31572055c06484210c9d038e6928b31185e2a5c56881c317fa2b72064c16d0a4e29a46298ad080f30b8c34586870d1a1544283854f0a02141441f84b1118218dc32b865100f20b5407184b304a22b7c56d89ef155215d42bb81ff1252243c54e8ae7093e0eac20a802f033e06a40ee8477019202bc5b544b38c6e1a1c34684f10aa2141c280850505c620fc25888c10cae19440718297057a09446788acd15be2b6c55487390c1215d42b786e709fe1b1c3a185b10f0107de31b871a80f3194432b82e30d0e1a342a885070a02141441f84b1118218dc03c80e392321c6c48a40798aa2194432b821d0d0e1a3428385010a0a20fc17188c1052e1a8c31b885d0c9e24341288103057612cc1748acd15be2b6c55487390e7615d409f81f7161a13fc36f811f02421d0c03c80e501c5217638d88d0896323040f884f10c6e231c12588b50cae19440f388d111b2358c10982bd0962221415686c90aee21743e68b111a75231e5668adb155215d42bb80251a55193e32786570ca224b2327c91b0c9e247a38dc2bd0962341c6eb441f80aa107a171c6870d1a141c2a7883f1ca20b8c463827d049622e40f3821304f209ec62142e39ca21a2c34685510a0a2b5c56682e31a422f2a171c5510a9e20fc491868b0a0a394469086870d1a141c10b80dd0a0215442a781f51af62b5c5668297042e033c5e5890305c6325c38d8dbe85c70b8c48e865712552f2e192833f15a22f2c53442e385c623dc32888b885c718dc15e84b105c539462a788ad0aa2153c469854f107e39444634e53959a07ec5554e518d161a1c34685510a0a094456b841b159a0c9419f8ad114d2015c20f4aad8a0a141c5588aab155a0cfc6298a589af7153c47a483f8d0e140441f8d7b0fe1393e25784cf16c6288241fc83f0a9e1fb2726ce5114e1334e6698a5902d629a2669cd9314e21ed41928a7695cf11fc2388414958b21041e78844958715440384a8191be222c0458862907f1a342838501107e393c5408ac315ce2ad2388c0250e222b1241fc68b0d1a2b0c34385510a0e141441f8e4c958b05040b581fb15892af65568abd02d62b4241fc577107e1f6a52fc02503f61b8a41fca5f136620fc6698d9a94bf073c0388a5f067e3946555817715992b0e56185750fcd297e5388a5914d20c940b58a7716b2297a557caaf15d22bf401286e38dc60be2718c3d510792bf65578afd03f62b52561c5010a0e15443468e30956b2b6c55a816b158538c67188e4f956a05dc56d4e4d8a0e1544346868b00e236d656b8e4d15612b9e296805502ce195c62985050a0215445a78c571c0e36d45734e4d82ee29f2388c71105f138c60388a8099a7127c6694aad955a0c945554d7b85521af233ac29713aa26c43ba877f16221ba46bd867505c91a163428d7a8d770a5c2bb87291bcd18863128e308b370e0c26481070d4e1aec05189af0b3616242e786209c970aa45b74e49891e1f5a1c2c5890709391e2cd862d0d8539161648ce89c8712ac22584cc9ae30a6c0864d49858e26c267dc2d91a9107ce15981f2816702cc67d45cd8b9a35c208cc10302311c9615f8724986b12d461a410b891a042a67fc06119fd07b625681ed0999390614f810e9c7f11ec1e14e3d8812085271dc4ad095e204a594cb290ef92ed602f8bb49c7311ec24283c69c6f12fc2204e3580c20c7a006c00d000e02725a2cb45099d105e29e84ee8067106420b863300660c126cdcd9b0fc938ce5a3843e994f329c1cf4dbb89de06246dd4e31855e1b0a0f6c1ed0ee533ce2568cf284fb09f41398212981b30341e54e2f895a0af414a8b7a9c5312b415e8b7a80230044005809e9bdf12a43614bb988f612141e046cd8c222ee20f4cdf70269035e00581e901ae1b32667c2ad199d113622687e483370fd40cd4ba583d62e92647c107191d375e14b8dd69097212c1e788429b3b37bc5d44d9b88921fa26abc5030a0e084a677cb2d0d69290e14f8a428ff334643fc4c6b88da38a24d8c4ad1361202e1568d411aae0852401c2c9058222fa3fac8030fea1644405444d889a1fba0cdc1e918d50476257819b02392e9630f8ba498e312342458848841f2e5c20b820f0829002600480070179101663887ee87fb10141fe4b45968a047a63ac4af0336047a552c02b00d5081e1038cee94af1aa40f38c7494ab36746cd8a5702de05ec52a4a5794ae05d45524e2d899604ea715c48d1af538a623883c099330a5c64c8d7a844b0afc1124b87970e23a422488d49a230a5414b881c9947)))) (q (q (ReplayFast.packedGroup 6 0x387c52942f18ce21aac35489f703fe10d450141ff8ce219e433989d7087628020d9c5610bb215fa0a5c1f912aa1514020894b0a22105c4a281410a6a256423d84730d5a12141478e1f12ba1454190803703f225540ff894f029606cc4ab87950ac21ccc2fd895b16ce0b8e0b9894883ff050428a8a5d03e20d0c4a8840912b619cc2fd86130f521e042b086ef12ad06ce0a0853512b21dc41c68b97032207e44aa814b12ae0b8c60240418d561ab40ff84ef0a6a145423d8473090a0a3c70f841700820ce419e834109ee0c845e68951129e25144ae8959076a24ec0d982e3043e255c2b085bb0f3a2e2c2fd895b02e6113c4a441ff80820ce419e8341064200ec5e6894e8077143c28684f705060a241da82f1007601840318057127e25144a8895712b624ec28d83b312b215840d9833f12ba12c411d81fe867f17ec11184e10e320562178c50f05e211cc240843900de2582020c1f9008225541908bcc83f3141c0fc4041867e0cec1908a1d144613fc0208437134612c451c8b31138e088c146828307660ed451a81cd130a06cc44a443789620a0c144824116b2276c65f4041896228e42278a370bf613f41788061165610dc6148b7d0a2a0ed44e38a35130a01040d98521043a056438a871717161be42b08a310052311c4b9452188e612044c5841c89ff0c844f084ff165614f428f44ff93c20a0c14484ff0a3f05c44e341ff8d561aa429c81fe89ff2cc469387b4882f1ab4355841689bf15c45c544dd881638f2259c6ab0d5214ec33244b18d561aa4347843488ef0c9c62f443b8d561a9c21d44358a7210d43324453942a19cc50b444f8d561a9c10586950c6910ee1058634887300d420e4433835228620fcc6ad0d5607e21aec031034a2ea210fc5f3043d0d3e1a08be4866f1ab4242828f08f611cc5018e1f13e10c960b989c8861f19cc0a7840913d10c261ca82f485f327044de89bf0296272210fc6ad0d4e087a171c6ad0d4e175c2ec8957043f069c32a41ff886a19ba0fdc335068227c20faca23066a25420d4ca05065225820cfc19f12a2282419489f6833f067c4a5833313e1067e192833f1299060e4f7867914a5059e33b868313d5055e4ec804f1375053e33c867713b9050635686ab0a2213ba09fca0d13f60ca44aa411989ee13d4500406d85521afa02ac055005601b2074c3d30aea042a062c0c5109e15f442240c58af215dc42440c384122efa05ec2bd091a19d2055c5b316c901e61508577021501d62ae80790a5a1562033c2af0936164a025c2d10da900fe1c1843a804b0db4608401784161852001cd9302e205ac52c4001803e1a34296868b15ae27bc4f680250002000c534835d15a20cac06140038a5a0d1403a40018d1a00940008a6906d201c2000c68d00962a8401f8001150e005c001806680eb2fd456a40038d161a3456b804b154201d45688427007e3062000c68b0d1a2b5c0258aa100ea2b44213803f004a031454b83090ea61d543ab86f904ea1bc40338001000602ac07480bd036208746178ab8818b1a340128c5115aa1a2c56b804b154201d456884270ce2301c3b38b95015a2f9c55c851f03962b7205ec16d011a2aa203ac025069e1f92025c0250d1a012c568834f0879012e3468b471572012c63787a880970094346868715be007c296867100961d5c5cf404b8dea012c54b8bf515aa01d4543816d023102360d28b9680eb005c03b816d15522e5c377819115b60e4c046404b80b21bd4091816d15522fd45cb80370dde2b540c881a5029e2b6c54381f109f20e4c00b8613011a17e403a84ef0b9a02f2012c68d159a1a2c56b868715be009453484390e9a1bc400d804b018a2a8401f806682332aa4071c1a51a5103163468acd0d162b5c3438adf004a29a421c874d0de2006c0258b4715720104033402580961a1c346868b15ae2b3456f801f0a5a19c401280c399262b52012c4fd018610846298ad1084e2a845a38ab9018a00943a840c598a6373a061c44f09fa1da4012cb3305e62f4c1c78391004a2b6c5438029155102b62938b9c80971a34566868b15ae007c2968321066e324456a401f80f2141428385510d1a14b434580ad003e39346da833f064a334c52c865702d6364c53b806302cd007e34586870a021414071801f15d602b4171850709e22ac45828b03004a07ec2ba85770dc5007e05680e305c61414283855109e21a34343852d018615dc0258af11556394c0b58abb169e381c62b8b471b122a645448aef1546195c022801f18a60504572870d084e147c5ca830e8097038c17180c30aee15d405680790a0a141c2a884f10d1a1a1c296868b066e0c9455780c50cae362455e8711154e10f421983b507662a1454a8a9f00962adc010821f0366148417c871302b1031619284f118a62ab452f8af8818701e428285010a0e1a342968aed156a0c9402a816715ee195c62940ad81c601e4282868d0d162b5c566833f14d201e434586870d1a140456b8505159a0c9419b86a305c6141c2a884f115aa2b445548adb15be0ed421e8c53086600942ba856f0aee1acc3588a9715420ecc32b8a8705f2011403b8add16621d0c36d8ab90dee1cbc06280c3036602b40c1811881c704fc071883f119504fe09f80790a0a141c278868d0d0e1a2c3388ac31c9a36d419f8a5914d22a0c012825109ba) (ReplayFast.packedGroup 6 0x271c27d83278e8a0082024c47b090a0c1c00a82f3027e2814024898f169a0c9a19ec015033e01d2024c04909b50c8635686a71c390c26163848d13610bde29582f58baa07241e142f3860e00545dc4263802a08ee18384851c7d087e1c983d680eb1ab4353850d00e9055e0248c2c827f072c1e140ff8a562ee203ac1a70b55015600a8a1e804b069407f402180420c2200ac015004a111c09f4025802a111c0d440158082005402a8025067a01d44ee8a2d0cfe05f40b98951138614ec10f8c57189e28945148ca7130101d619e805500ea27bc0b981571b5508e629d851e804b0cf401284f7140900961a28025149d055e19f89d2804b32f428c8055002a010411789eb13ae2654344802305ee1d0c5ca8025047212cc4cf8421009a0c32012c519060e010414186a90512055c4dd830d02ea10844a48669004a08ea117c17d02e608bc64a8944845f143c35686ab067e257429d84ee80ab00545298055145d052635586a90a7608bc3334055889e11cc24080550839031e3a88b3307690156347807500821aac354839d0412052427884e30a1a098c332822f0842325419389fb12aa28c44e3801b015a1d4459981a505ea0e544b9401580ea0c1c02a80c7002a10cc1bc4015802a015406382f30412052423181d504cd0bce02a844f08e6120420e40c780aa00545178a05067a01d42eb80c7004a113c291847309020bcc1ce841c85e70104271850d16ba0bcc190895a85e713dc2fd86730a9a1e3c59987ab069e0bcc30784df12ad031e51e80410a4613dc063854d0f1e1e345998b95085a0d3c038893e80ab00542eb852300ea0c1c0208a05086a288c4ee814f09ee05cc2a689c30f1a2e5421689a1086e05f402a8950886f326c1bc4435867a281400a84f70bae148c02089ef0cf205cc0be854d0f1a2e542168961004a0cfc4ce443388e612045b484148663271c0b889e083871ab435481c31b8d0096015836d172100560128075147a28bc5258a05043e291435686a9002a138c2ea81c313a605d464a8960802b010400a8c8d12f60e540b18743172a10b44d58331086636344e9443382ea30f44b043318d5a1aac0158b99064f258408cc17513a5005600a8021029a06944bd40c78c6e0c9c2278182804b0cf401285d902c9009603a80c709c60cf45178041004a04642278331125e0db46d541198a4601d40208327023224bc2a6836d0f1e10cc6d5402580ea031c271833d0a4618dc0208671004a046434c854d0f1e10ce599839d076b293c502847713350e7601a8cb0804b19c41838075018e138c19e8a2f0c6e16bc29f852300821ab43538cbd089e28144cd84f7004615343c7878d16662e5417a842d071a26ac2d1805f148a0e544bd80251b550d263398345827e28aa1a1c9e302fa255a19fc02b06da30da19ec0751479031e35686ab018e13ba198c637030507ee10f895682cb087c52240c780ea14340638a450bb228f2063c0750a1e0c9c28684f10a4601040b28a3113fa29042a6878f0f1a2ccc5ca8477085a2ff44cc89a5130e031c02c8bdf075a1084697895682cb01d40fd850f064e01040b2833108ba234a198c457125d0c9e51e828d8ce6293a0b2c50f09e207ec03a8041147a158429186a90a9a1e345ca83b1085a2ff43c085fb134e263402c828d0c7e24c42dc836d0362256c0b2832182ea2732146c92b1a5e0db44ad41fb8a4601d40208a2313ee13dc0fd850d0a1e289451585d90ac217ec339854d17161e3a0fdc6ad0d5613ba03ac07506d607d609f81a9890211cc20a413f997a374a03ac5070a820c1c020848508f607ec03a85f503ea2d7c1e586a9027e02ec3548283027e0f3414686a70fda21c446c88d7119e35442ba87a2827f22643f640758a0e07ec09f8043008217d40fa855d00ea0fb43388a490996135c2288a28827f25842838307090a11ec1b781fb154a0f2a020c32117ba04fc3b881a9008228620fdc52b0bd507d60cf848508e6087c07183aa833f121423983a500520e8a09fcbdd008210cc0cf813f196632f45ee804106420504205852d03f60e740fa869b0ab907ee0fd894d140e0d14504419f827e0c840cf855d01c607d20fdc1fb129e0cac4a841fb865e0ccc50d41f5890a11cc0fa8b97074a17bc1d5419f827e2f740208473090207ec52e8bbb033d07ee13d84730512120431584190d2e08520fac48508e616642fa83a8827f07ec5ee8041064209ec144813f12aa28345cb8a5d0ee20ccc1978c3303ea2874204840b042a0c3e26b8cb483f701045ee81fb06421dc4187833d064e253419884d712a10c9e19a834909ae28220fdc1fb129a0c9c4a5433d80822f7413d8289067e2534198832712a20cf44a5433f808209ec1448341066a0d244f88a09067b2e5c52e8c330812102c09d82ef04290c3e3e0894f066a281a0a5c30f0ee101061908041179a052a187c48508e61bbc04683a88083010417cc1f9147901060208321068e0d242a2830f0a96150c0be817505f227cc4fb89d7137a087c258844f16b22cc43da89fd140628040d881c3043a10842fd89ff0c8a15843cf87ae85f30c1c3568485051e11ec2398037172e144452e81410ee2064420b8e1f03e214d41c682f91376273c4e58b67180a27343cb85fb0d210c3e33882f1067a19e4339830f0876293a19ec47b08e61ab4242828f0a22)) (q (ReplayFast.packedGroup 6 0x297400b8141008201c401d803713de01c46d4403b802a00f403880170282145402081f90a5614b401d894913b2278c4ee89e713d615845fb875113d213e42fd8b8a80770a24141852d0a6208f401d847b090210fc4a2895d129a25441108425123500ee298852d007605c402189c30e9e273a01bca3713c2288c4aa868111aa08e45aa4017802a297413d828909ba005c50f801500ca1ab435585111732292c00a814100ca14ec5298041002a297410580370a160d7c3b8838d00c62e5c0c88157149e291427a80c280c700540a080650a62018a032c01500ca018c034835f00aa274c032817500c501a600a80171382052c1b38175129d019600a83651956052a031c01514ba0a3c1418b970402005c1878a1c80ab01c44b04021943e005e00a8037090a11ec1e68021002e0d9c620806e8047053c0b38a2c802f005401083cd002e052c1a88bb8802f01540118017002a050429b86ef139205cc4f1405580420054288847309022da403140258bf62f845d186128047008400b801500460da43778a30804300540108017004a1bbc5074025804a0f3400a814b069a01a2012c021002e005428886ef141e278c0fc8417064a28c2010c017002a050437789570042278c1a18171146214c44e44021802e005437783cd0296050403483651462009451f85370041009600a86ef002e02341858974802f0f3400a8141002e07e407f401b88be136200bc01514ba0f340a5801b00ea01a400b862b0d41005e00a83cd0036052c039807500d200940a08055002e14cc032884c80eb0d9c4b04073802a297404683cd199e052c5cb81d500e6117c09d4073802a00941e6814b006e0dec62283cd002a15b40a080730a6617da039c015004a050428886ab0b7e14fa032c1831479009600a83cd0296006c2888417069a0d444a2806905c6255200dc025002a0f34034814b00360504288806503f214ac00b406580ca0dec20b83308037009403283cd002a05042a0801b06260dea034c0150a2200dc239848100e5018e1ce8418804b00540a0802306ca009429b8119147901562ef8a3c804b0054011834d002d008e1e6801b8296005200bc3cd1771005600b83cd003600545ac80630049005600d81f9147a046400a402182ea272200ac023002a07e44a68cc5032227c42838017079a067c02086ad090a11ec3548075191a283c4b784fb071e00843a3879500aa175c2ed82f71425015635686ab180a284c29584ee80470054011894d005601a400b83cd090a11ec0d64023802e0f340cf802300aa01d44ab405580aa07d2011c0230056312a012c7c9038238e2011c023002e010435686ab12aa25644a584f30a6a0e3c277850f12b600940638c7b0ed5031e4aa851b128a018c3e440258ce619f433f895d12a212c44a44023802e010401189551296009449c8b1f0e8e1d6c2ed821e804b005c2d783cd033e0d7471c4023979a008c287835b0351008e012802b029a0694015814d032213cc00b80150082008c19b896d03fe0e4c061c39f0f2206ca011c02b029a064423d84730d5a12141478e1f0a2e13cc02b801700820e3c0d987990f261d2c3c78b1f171a1dac4bb80230cee0d246448964804b00ac00b85db0ac201044fd84fb071e030c0a68c8d032200944b940c38a1e06a402ac35b1799005e00b801a807727642988171137d005e17c80170037005450c4017802e287c1d98a4a802f287c0b2801700aa176428b80c70076030c599817d02ca13cc020827b0512275c00d802102c604fc4b540c38a2e17642b0879d02ea05f410489ba807705942798041129200ec3c7854d0cfe19e4341895b045e254201dc94b02ca13cc020847309022ccc0108939191a143c01d84470829015600b80c70a2e05942ec856109e601040a4878f0f1a2ccc1d880550412070c4a5895b0042317c49c80c3127908266058b5883870154599816509e601040ba89bd139a008462f89691322030e0d280c280ab32f402a414982ca13cc020854d0ce210ec3568485051e11ec2398157038619f45298e1f096205244e1817500760bc20e1c95b149a05d40a489cc82af19c421d828c802f031c28b81650bb213cc00a804113e225340ab801716661e3c0ba854d137e19c40a4843b08a5005e020802112de069400b8bbf142a082462f899682af05f44ec413f871a06940508df5177d031e0b284f3002a01042398481018e27c40ab836d141204fc4ec8683073e1e3c599802112de06941078bbe82af00ac2d7848508f601ac1e5403b92a20d4c01d413f88e612045b48c950829031e1ab8bcc80ab113c6e940498ae21e02012cb2f0041005602a8015060e1ab4242847b0d520bcc012852b0bda0bd2012c2f3140a00941c78391002a067c1838041090a11ec03a813f146225d44e481a5191a0d740b98bbf0a1e261c4f18209018e055a012c2f3140a00540cf802500920c8451884fb0082070c4e3823b06ba0c9c4b94049804a00540cf830700820124493837700561e2c131404985e600940e18015033e0c84183848508f6177c4e4817512ae2d341e1402580920bcc00a819f060e121423d813f067a0cfc012835d12d205d45a68938804b25f44b18175004a24ea19fc307090a11ec6a3433d860e121423d8973006206945d483c28093175c1798a05002a0c1c020848508f60cf409f80491462) (q (ReplayFast.packedGroup 6 0xcd4181442589720f6c607441f8bfe1afa20cc28108fa1b5a0b6c08b1ab61642001c00315722aa40b68a6887d705ac560416f95b22ae40b78aa88037125c1f5801a882f17146b7432b81c23772181c48d05f108de30b8236831b074c0c6845904c204e200bc3f108b212fc18c801684c3125c195423789462d0c589418d93b603b40798c651c4a02ec16c85c907e2116425f8237039a074c142818b031a004c130843d0c92194c1e584ef0c2e0c0c573426187e2116425f843f0632185c30284ef0a9e0c0c34e8d2104c108de5988e32846733ac61786d0808b08dc1198290800b011403b800487e70fcc01f4401803e384a1ebc4bd02650ed615a8dee8017002c00380fc873f096c1cf4337893e0cda021c33900850ece00a8dac8697125c1a5433d892e0cf21d8c5e70bc50c86250832082cf0b2c0b342bf894a391a088c29f0221064e15f8192875f0ab46fa43a39946362a1cfc2d30c310e7625f8ce0872b0ae467a43938b7e36ea1c7c1c11af10e1612d8d72840f0054103437985ae37121b3c4c1060e1b521b2c4c1043f0aa4168821e85eb0fc422b82f4843f087c5b8436399b62d8c722436185a2343a1afc0e1181103fe07f84cc86bb2df42d4435b877a0c440004357897627921a9c4bb1a110d4612282970dba1ad21a7cb2d1c850d2e25b845509b10d262468c9880eb12a403a4345895e0d0e15080e8867f0a842bb83d502150cf622f828c866f0f9c67c43358d96176c2674333875e3032198c24505d105de37f8b1102ed07f658886ff053a07f470a432d822e04ca195c4b912fd0c9e24b846109b10c961f284d88643188c5894227887e110431b80e1044d09fe2468e4284ef160c13f86d708da11e459a82770ad509fe139827f166a11c42b54313996e2d6a147c65d051d03160628819103615d440e430f897e0c441ac430d831a0e12185c57d05f1087e10f86d4860f197432c84ee85f30a5c39482e685ef129472386a7020e131c01f83f307060f1c2d482f703fe100436140db856a12a406d8d1685ef0e0c1e385a903fe179217ac3111c6d0bce1c18dfe85e312ec02542e38ada3652160c6ff16221c7a147c4c10da10a361ef8c1e84eb1bfc5888dbf16461ad2131c4bb09361b5410f86d6847b182c12986848477173c4af42398a5a180c277422f898a2e02111c6bf08da1d0436a402f80fa00bc58a42218b1613ba10fc53316ea2cd2104c65113f108062958bc083ff158c29a84ee82c712d40b1417b8dfa1eec0bbc9891a76021c2b6898282c70b2458686e71a861b2c05285af13e902b656b8b0704422afa02ac66b14ae1992027c48d095a26c4266826919dd013624684ad02c5000602682010002374a026c00102f628f40bb8015136e1a5c038896102da274c3c38cab041100060bd8a3d02ee00544db80011a5a14c44e9816d00a900060008a1902f628f40bb850518c2294c2918201133600544db86ad0d5628bc21280ad009a1d5427782750a62274c0b6804f12c200b45c889ab0446300a056ca2f02f628f41008001143205dc239848106660cac4b08a1f08321a4c01b404d815a0c344e9804d17c626aa0bdc015136e05ec02a400182ee00544db848508f61204000821f147a05bc0bd89d312c2315c3da8c290a7a313c22181ff1841087e100817708e612042978bcf083a11cc2408d2d083100060bb8243043e28f400084b10a7211cc2408beb179e105210fc177002a26dc10f896117da05bc4e9421f802a05ec4db4177802a26dc4f7807102ee2582107c4e30cc9080600a89b7041e27bc0bb816b0401083e00a89b70d5a1aac239848100e225840bd816d147a274c298878909de2f3c282820919561052104ca05148a12142398a1f07460cec1c7883c8403258420f89d283ff00544db8cab00e228f40bd896083f70b4436c41f9850a09dc10841f58aba14b40cbc01f0ab104f609e81968387094417441b384ae0ba20d6c4c30271052615e84ad091a05220d4c4bb0da1067e16b86d6830713245b84165859605920b3c25916a502ae16380aa82cb096465641638dc21ada0abc32d068e29aa0a7cd3719f9053615d8de682970a5c6134149852e2de20a0c2450526189c633413f958a0f4c7184119866a29b207fcb7705c9031e16f8e2c81870acc2cb86bc80df0af40374075856a0452036c2a500d901ce157821480df0a4c6f28e1880db079c12c821480d30b1c0f64065857a26c2031c4bb09b1012625782c11689010e1a08a7280832ca42c8403d8c0e033c05a403b810e1c1201bc36f0bea1572012c4e309d2169a011c2a10aee123435b4021893601b200ac0150041005e329843e802b009400a8da9002d005600a8023002e00540a08a3d0a623662012c01500470d8c0384017802e005452e820b13dd005e00a8017004614441ce847309021062011c017002a050452e81f1008200dc1b183610696008c4a489e113ba27a44ec867d09ea010c01289eb0a7605d44dd4023802a00dc1b083630282008c29d803b02fa05cc4a2403b802a050429d851f12a9008e00a803706960d8452e801716aa008c23d8481087e28dc5118a0d14721a0421288e88047005c00a8a5d006e0d845aa82fb06960d8c011817d08f6005c240843f002a050428a8a5d03e21a9c0fd895b12ba25444a684f30bf610943098933126a01243d44037802a) (ReplayFast.packedGroup 6 0x1752122c69b0d3e140c25f869f087e2f1c18c8558848712146d7800081df03bc5d08044847b0f4c055422789823422101c7f90ffd06e62378c5481330c0404c83a6835b0e0c1ee83c08337208442180ab1081024e5a48092823b04246f540bd87060f044e8823a802f005c71640938a46024c0094095812a28ca00bc4cb002e04e408286a909820fc42518489071618a416e84710776028a05ac4af0dd5025608284a701360e0c101406589821102019c1cb0a6d005e3f984cb0272005c59f862907e21f8c15e84a90d4e090c08284c309120e241c58b7f1a3e0c64290848b0fcd005e265813900ca005c01940659ab200ca027c25b016900ce019804f0996090c04a844d18e20192019c4cb0272115c1f8804f048631c426584c3136a00cc28f80bd105a214c42888350c160d4205ec4ad057a02f4418882b048a078c1888226817b1f7c3f882e50fc100ce25180d31aa6333c18b80330a2902564da813880cb1fcc25684cd0efe1ba43f78d19105e06e4419404f809e04141f884a306b5013e08e8447014a132c1218c7107e202540cd804f017a18dc0d68444809f08f40328839106e013c414423d9076214c428823d1059066e31484a30562132c08a80d50a75025604a8cce823b132c09c8123033502f60708317023a201c4078811017a204a04ac0950821091612482448a772d2409c453783ce0902293c59f0b1a13ba291c523002513fe67384fe8a3f20ec41c8837105e0b944144387870e2d0a0bec17d046d104609c80d316910e963128b24840710441d24119802a080a079ca7900860464570408581e6347c5d08084862f023c28f403387e20c5c01942438136041429341b58be60fb2092c24305d1005e3148459086a049400b407f85b201fa092c2b1020a03b407981250246347c0da8ba1011e369a298c09b0a4f0e6c2398000809f182c027452397422fca290c3f10986066c22284470c6e26c228fc0951a3d005e1f880171c6d145604785148a370a5c71443bd877a37720fdcceb185e07ea28cc84707a62132186c3e10619145e6ea8c76881f264c09943b58b2a0ed408284a50d4e0f741c184c7081e31da28ac09500250e3e1c781cc896f0fd425b42218b3a0882288c2350271043e14d810e89db139c276450f8d3607d4350450b8ada35aa179c6a9099200fc1fa83f305ba0bca282c7a70f41140624684cf165a1df227fca5d075505f60be8b60882f018c20b44fd89f2184c3d6875888cb15fc3ca873287cb0fec01f406389320f94232806282f714040bd4403813628cc2018b4a86fb0bec231837c89f70b5464080eb1b960e2c6e044f7813611ca27acd5d163a03f202acd2300a913ce1e6803a89e300ec5c3423f853a03a20b3c7730eea1b9c58886cb0d6e16bc11f416582ca2ed40b3439387c60e4a274c08700e9138626286d50c8e3682269c2bd09a62fe226fc0cb00be03f226ec5530f61136e1e684470076366a1c9cbc50b8a191c32685870726153c2fb4349814e1bfc5888348892b12a42d08b250706026c519841307550d2615184951b7e043c61380bf003a1bca19ac4b505920a4c17387390dce1b2c364851d06920c0c19a86090c1a1e0a25ec773148d12de06a8b408967026c4c1426188c2098224bc45709030f6401d445d888e11721b3c5cb06cd11ee315806c88f3194c32484ee88ef0af46f48bf888e70e0c65242778b7a09da179c2ff060208ec2218db705e6337a238c4c31a3e04a2187c3d91aa900be1f8830f07062d040178b8488bb3454610430d86221b2c36485af0c6e0c3204bc091012e004a18bc3170335114e725813888a30ef422243a180ea12a41d083b488831984220875e851f17041474441876e11121fcc4a90881034e1fc80ed01a63172227c7650eee11a21a7c48d069e1d8a221c03f07ea2d2210fc4a1043d1106262821e87770eec6008b4880e7096c039417b9b6215520b1c16302f5105e2e284170c9a342c212443b8852288221ccb3f176e14242c183071789098e140827904c510de15d82f887af0bf468e439987ae136211fc56d0bed02d60f3823e80770bec05a86071a722b9c2b6803b17090c965b782b502650c3660a8dae840f126419241a38aea34ea0cdc4c319c5027e1528b9a80ff02bc094407d999e03741568df703460842018c03102561f8a018c30d199e0ab409680dd020a01fc12b82e90e761cf4588873705aa079c3f5848d1c56390c30387e919da086426189b507e20054103803100fa0e640d1809e80ff0c34156812d199e03744b381e7020a23bc03f82e91bae2d4412188fb1146378421b8c85194101fe16a81e70e762c44715860719da0864103803100fe03ac0cd430d855a079c06e8ccf061a1fc221bcccf03ce0ab46fb8611011e03aa0cdc19b1b6d0c3670486311a690afe0f38cc1043108de56c8a7f02e22b0206dc383056a0afc06d810509421a9c24483f31be60c341fa84ef185637f46d9831d002501ce0f38072802f005c2518105062208da21ac017097e128c082845907e210fc5e38237863600045ff8389071608da219c3db0f6d02d624f80b50e7e033c3e28d9118b50df62a983e706f909261268249115109164578245119110b602e87b085cb123466a8ccc83730af414b80bd091a0b9433d868119a233ca01ac03503710cd639e87370e721b9c15e84ad091a))))) (q (q (q (ReplayFast.packedGroup 6 0x5c61b08138828f051c1f6413f85a62e6a090cbf11c0504562c8808b0331009e2548364802f1f9c00b848b004e08341e683d3036a0644090813f109e208c07680410f761f143fe8b0d0e6e0454095880c824306d410683cd004e122c00b8121104a01043be8a5b0fee2c44413817102562012090c1b5032208341e680270916005c0908a5b10a6066c42580410f761f144008b0d0e6e04540958812824306d410683cf004e0b1c3f884ad00820a843be857d0f76013437384470d920c3431b844d086a1fea08ac4af058a048408f84cd014a038408a420d802e009c0da87f10082140425787d903df04ac3eb41b5801e1f6a0cdc8530efa207a0a3c31105e504562238d7c81ef21ec3be886a81eb18cc06f814681db222c3be88f480cb15d42bc888e804f005c713802680570bbc00140278056113400b802b0472122c01383cf001e212c40b84ad099a1dcc3ba86ff0b221fec095880900b30164179402784721fcc0138bb70916019459f856d08d21dd43ae8d490c6e1a9c106805906fe30541cb8083881a13a2013c017005608e415484cb001e02842508b35004e09240da8a8a804f132c00b80270552128435f861b166a163c2c184ef0ef6019400786a70916352431b84bf06322f6c09a8107059e03b407a8bff03de0e2c65d406588d21dcc11c8065104e005c095805905e62012032c4690eea1d7400b82a90916003c12680a112f2128411b82e31669009e00b8e270056113411c802711ee009c015813f08d208e43bc86e5001e122c0cd881f10a215e42a34027805604fc23487750dfe1dcc0078017004e0b94095805905e621da013c02b027e11a43ba86ff001e08e4245801701560194245812b004e0166353820d07161284082836f06320c6c5bf811480570c4400b82a9050a0f84122802b088e128459a86bf0be203dc6d1837a8057091414283e1062212fc11c86a70916003c71d84cd0ee61dd437386ff058200ac17985af100a1fd46b68daf18d6020c6a4810508fe01641de42c184721fca122c2850472005c0078245001e04ac08383e1062212fc353848b0fe612b426687750dfe01941638d4903da18dc2d782c0848b111c12242f38dce2c3425f8c351c16288423f832a804f12b426787730dce0d6c0158e4f0b5e18dc25684cf0ee62c34013835b014a0d7c70542e58ffa164440d42c19ada36bc635847f02461142142c00f03b109161f88bc705ea128415486a7020e0b3c07680f5046e0dbc1c5818f1a3e0a4417e82450cda081420a424d902a1fda124c8010116207a122c4a107ad08e600b84c1043d00be22b802e806b13ac01a420d820a388208cc20d023108b608382f280fb0a1403e409f8596027a10dc6ab07e507fe00787e883f712fc19941af85460b020cbcc2b1b9105f6250859a81ef186c31680f682f30f4c3f640ff891a03fa0b9c27702e503fe14b80fe82e70abc0b5861d08de1af42c78d1b060e35320b8c4af0f9a1c243ba8a2119fa382c6a184cd0c6e16bc07080a508b905ae157861d0d7d05862ba8e22822b2d0c1d040f78b7e0e7205fc0bf000902d615c80b481df15d418140b58afa0c0a042c2b91bcd019643f859110ad014e157862f0d790146246851a808b144409d4037849a225201acbb303fd005e0eb800f802e073c00b81d5001d00b63f78d190fc100ae0f68cfd058e2012013c35b016a0b241628826801f005c00781610596132c69982a707e2009c0d781970059009e0158161097e2d645a78da50766009c222402d82c22d6469981af026a128c314836f049238441e280ef06a100ae0b084bf16b230c41168444804f011407a8b88801f12fc00b82ef05da009c2658d33054e0214007802b088e0fc417a8bc7006e05f461f8c3d075a00b401a816e806f05d41d3800280570c4425f8d33005600dc64a821b075a01440298d6d0f9601946c78444806f2afc56b817302d62c0455880370f660eb402883c480570c4425f8d3302ea000c01587b3002a069c0ce81a50a0e3514148823901ee0dac6d783c518d611fc228811505c903de53e8abf02e22b5a007c085097e005c15386a917061b5436b81fb062e003c07b821b02de0da463c82f5187e106a07bc19d028a2e9a042c55d00e205d2013c01705de0bb42658d33054e12fc1f88459048a100423c86ad0712388409a808500e205f401383ad02dd0216699845907e2091420084790d5a0e247108135073606243248657000605d40d2808502f203dc17a43a78a5a330a11ec48b047906be4da8dc3035d01a62d98068816b02d41ad436f8d5a37e21b3cc4d08390d6e40688050156204a0fdcb8303f605d43698002805705d4015800286a30bd41f640ef890a121c02f80ee862f0b441b34085802a12fc08389b50252021414880ed028607ba124c1611706371a10dc003043605ba11bc6a709422ffa042cc8101da11c41c58084839711b45eb405b96b2072c02d8082835f26d46bf8470832f14c409a417d80a6015c6714065897e05f41e283c30f9611140328663049105f618887a482f30fb40bc8653032d05e634d82450a0611fc2ac83190a5627120b7c16f062e05cc0bc8aa682eb08dc0be8a6902ea2ae201acc79083500ae01a819d0231009e1c481891b060dbc013802b035e36ba18bc3eb15650b96091813482c32cec6808ceb02c230bc6c042498ace) (ReplayFast.packedGroup 6 0x14a041c70718cd019604580651521019e32188ba80370a7415188588007000c00d81d500361fac00181d30fce04c43ed8067172615b43ee818101921f5a02dc8650c722182015c8f90c7223aa00dc003005607443f3801b0fc500ce151827480371fac001802b04c2006c3ee87ef00662d4439c86e7057a33a43f483e3069500ce66e87f080371f7466e801b00b60ae43f987ef0fb209344d780a30fae06cc31b85af04a61ce439d87df0e421c9c01981930fc1006e3f88491003501d612588ba80370aec3f984bb05f215b41f185c51abe2f142fb801b06960b5c29687b880b723f44c9887a806f092c45e402b8fd6000c01587e70fc609843ed803706a6016c3f940678fae01043f8405b857a379c39d8b110efa1fc201bc7db00b6126c01b8067065a0af4353807510f221940838a430f0a092c15788bb166a04fc5fd89b480eb022c05086a7026625e416c8257150e099413389b503ce0abc0de406780b62edc2f9834a80b70d4c3f4805b1122223415e8ce90faa1ba40d9405b8fd200dc15e8de70e721b9c67487ee806f0d4c3f9402b8fd6000c01588871186226c01b88e507c601d404287390dce365c05f402b8fba1f8c02d802b0fb5016e3ed805b011600dc0c082b90fe21f5c3f9849b092605b452186a50ada044459a82af0fbd016e3ed849d0fe22edc59f856d09720f8c26c8083072900de3f387dd0fc6103c01b812d005621ac1f1805a806f1f8c04488a510fe103c11a816b087221b444a87e90576319c0a08b0d11261ce4033803713bd02264c98089111e21ac099816b0872220c3f481410ef62202044c133010a1ce458687d901121fa421c87f08113319c3f0816b0fe101d613088e080b72d4439c8d5f161a0d2c16b807480571244136402598ce16cc12440038fd6022400187ed1c4e1f9c5c9856d0d8200942d7812f0fe61fbc3ec8cfd0fa21b9419e85470fc9009636087f3004a073c09784b9172615b4154849b0d4e0bb40d081a7193a107c11080cb07be36f46d1805b0055032e0a587dd0fb212d42af40c9853e0452012c7ed1c4e1f9c3ed86c10fe62e4c01280210a12169c2b2813101160284065833d0aaa057406488648197022c0108b930a121b0406587e10aae03540aec549151d035635388af193a027a065c08b043a340c065877b115d032e31d8a928007000c0ef40bf8696236a03ac88318ce2222001c7e70112032c159835503ba0414159849b166a162c35f86a7000606ac03a841307be02fc30e82051636071c0e28dbc80070acc24d8b35035601d403881a7030a162c3bd8bb10c5203541338197037e000a0a5c3d10fc9032e04482b306aa07740448133020e0acc24d8b3503421afc28486a705b2107c11080cb029610241cc414b82660b6408381a109ae37cc4ed80bb07be33ec0fd81cd02960c12065c0890566126c59a81a10266041c35382d9083e1afc0d58509019602fc09f8df301760e740da40cb81120acc24d8b35034204cc08386a705b2107c11086bf0b161ae40d5850909ae37cc4ed80bb19f6032c0fd81cd032e052e0ae800a817f099c05f80cd8f0a16b412a88c8806f225c01b88a2817f2b34543839115a902263f580890199022e3eb808b0fb502263f387ed017e1fc4098814b01121f5a0a5c7d70aea068c3f987bb0f862dcc58686e50b5e052c3f785490bc1052e10483610fc2319c3f440bf825e1f62044c4b50aea0a8c0d18705164e1eec3e28089161a0bac7058d43017e36fa066c7f1046e1f8c06688dd02961f1c3748b51167a227a066c7e3019a08da136c2b90615094e305825305c103363f387ed052e309c3e386e916a20334142826d0fb90a1614b8c270f8a0bac3ec87db0b2204b43eb426d819a0b6c3ec40cd8aea124421b40138c522d0c0668012849b04b43ec42378fe61fb43f887e30fce15d424882bd05f1066e47e8d9f1179052e47688f1029623120b5cbb70b1e09dc15a824c810326bc040866a828709dc0b584e30285014e32d8cb71a36014a0c1c6a9055e323c0c18259135e15a432f8cb70c3a014c2868d4e82871704189403383ce00cc1558142831f1a941638d490e6a18fc320819a818704640c580128103028c2de85c7135e0b7408386a90bfa180c0618291031e020411b424d862617045d841478556041c16a825b03ce33b470782131aca358c08c864b028d092638187d3058509161d1807484730aac647423799461bb2113c2a7006609646434223854e00cc12c8c62841b005c3f441f387f204d20c3c2ab0c4a26b40f9858b0445050e58886ff1a6100ce35482ab191e061c16b81e7020e35940a28143196e03ac66f80330dd907962998054836b0b6405d89db098e02c20cdc1e50eb1051e6e58406816306140e68dcd00be121427a40798c5213ec09180b701622d245a180cc80e718940394027941624246cb890a802f1f9c013801700f20f3c0bc8c650fc901e600b8b3d004e06d424587f3095a133c3ba86ff0b221f5c0958e2f0fc5016614a8b6d04da0452013c7d9099604e40a380590996009c1b0848b02f212bc26787751622003c076806500f212bc26787790dca339203cc8f900f222320a3c017044e01660cd81790fe6132c0cd800f091612bc2678773028e1dd4588820d00b231ca106c4e501da019457d419b92a6074c00b41999aee04d2013c0270269)) (q (ReplayFast.packedGroup 6 0x46404f8213081a28ba013c10705b2079c5f4877b004e03ac06f830101ea321c2d280151ad600fa005c0450842328c0058669022e07c401281b1099604ec15281cf05de027406b80fd00be01dc01e847308cd01de22587ee808f18cc30f8df2808b083404c87e8807b2a6c5468b07157e02b403b80470a4a02a40ac402783162fca012c04502de007c013803d004a132c0868134823f139c271866e821b10844b381d50341009600f87dd02de0114012802681a7319c45c40c791b2367c45a4025807a097c26581990fb2009416581e7037a1bf423d8967019e1fc46df87d6804b1f6425584210346066c586848d0ee606d40d384cf0892061c1e680c7004a034c08640c7999e30cc612808711a605b4442403d89961c0412f84ab033204d43ec81a3161a1dcc0a084470c56333c06e815d0d41009e022816f0fba007c01380c704b2079c16584cb0ef600f40de8773037e064c08f8146837f12ac2108c71037d00f643c887b007a21f20deccc90fe5031e0228a5b004e01140b787dd003e1dec0634191899a390c4798a4711c1047e246848f10cd039607688de818f09640f382a5095606f43b98775161a071c0ee82c5018e047c65781910fda1fc43eb80e50691077643d8a1110a9071e12c82a5038b041403e8a56837b12ac21084050283133424687f0818f1dd458887ed02821fc2013c01f02de031c0138773084212ac3bd81bd033612340dfc405099906f643c827f10f5009e58686e70346009c43e41b5858a12ac2668c750ee6039c37388b91b0a22fa0d3c48b02f2133a063c04514b6007c0b780450366031c0d38773161a068c3ec41a798e2069c72185188367132c0f940c7808a05bc00f84cb026a0b442108105098a33dc06386d4828f069c1e684ab0842390c26688f9028e21920d3c4ab19b6133c24688f88347319c3f041a18c56097c66780dd175a085c0f58c8d1a52138c3378698832f1aa426283c8832730cc12c81e703d1063e24580ee804b21a4431802510b5061e45b8d9f11c905be0b787e8830b16144a34183802e05ce2658d33005d05be00f804f18e505b60c085050045013e027801682d71bfc588898904de34ea0aec0e3042d013e082802e808b254c00fc7dd003e1f7a01ec44b0c720c2200fc15d009e011409587d7003e060c1138223007a1fc200fc7d713261fb472481ff0956003c2648169003e101426687750dfe2c440b5821f0fe105ae26486a9020e26240d18d3b010e1f9c2b6803f045a35aa00fc4c905ba097c02584e1003e05140b740c78b9e031a074c0e9110d059e4c48d3b010e142a0aec04f132607620a5c2e511bd050e0508a8b099e2a04045877510be221c3b688e2808b01143f140ef889603ba027c04f008a07bc3f1414180461f6a08ac02f002d03e650588b2809f011402787f30ef603e43f187e702231fc402081d50fb503e624787ed015603060bc87e680a70f9c01d404f809e02643f980c10ef60b1c256848f0fd2034c0f68d49099a16d42db85b30c7218fc32187751622014c151804d09fa1ad2029c911126e014c49040d38fd2123c223844901a602ac6cd84f30fe1034e47a848111a503063bd82c7091e1fa406981ed018216cc42740d3888e366c24087f08133041c017c39b00020f6401782f4809f034c02281150286013c44881d51199013e16385d7071a123c3f4814b0546013c4dc81ed1a9201343ba85b50b6e18fc088404f87ba111c224804f0b320f74263810701f200ec04c814115e5052e46581d5111d050e06987e9028623f414f83dd091e127c08689b90eea1bfc5888e410d6e021c6ec410d888e112401d88d881830b1c3528181053e123c08089b903da352402687730eea1dfc2da86430af61cb437f818f018204320a1c2c70d4a041c26380d30fd2060414f83dd0706123c08080f9035a1fc40a181471372352402687730c6e18e4321856d0e5a20dc418833703c20b3c12c8cff080d051e22384f08287131c08383dd01f22bcc05b81ad0fd212ac14f848f09ba18ac0a1844702ce26e20a1c4c7020e00ec3b781418002110a08ac4c7020e0f741cd80f90485044658886b509f2119207cc5c30706086c2df858505fe179206ac5911111031e10d866a80a718ac0a3404f80762212022c7dd0fbe013c02280c701aa0b7c15c81db00a60ed400b87e9080a1fbc3f987e70c72122c4d840ef8c7226c206ace090356333a069c2af16dd013e02282b9009e07fc00784ab080a1fbc3f8825701fd013e68880c7008a0ae43f787f1091a0b7c173804f0e7a1fa439b8e4280b3241c63e8904809f005c06980d9002e2d240ed83dd1ac217a406a40458fba016402785d7008a1f7c1d287e702f2122c05587f305ba061a022c059009e0b7c26580450fe61f6c256847680b3013c16f84cb0fba1f7c3f882b9091a1aec07787db18921f9a027c04f0fda1fc43ef8d771aea03e44d687d70fb61f9c2b6805881f312946f6404f81f21fb43ee87df009e289c3bf404f809e1fa412d8d870fe612344ea84471b36154c31581f70d3903e63f687e11326092c14b82df192e1ce437387f3141607fc0eb40d5894e130c1c18b49128e0f0c18d809681970e0c24f8b57175e3162064c2ff18ed02fe03080f88113320c1b340818a6613ba029c053055e028c04485c101010226147817280a709dc0a18bc30cbe) (q (ReplayFast.packedGroup 6 0x33dc2d78a5b00ce21ec435887710ea0a742bb816d0956042c043823f079a032c4394067815e1f6c14e86a3058a296c0c080670aee065401140b1914221b44528895113a21fc041c0830045019e4738067117102be162888f11d622f40c0829901ce26a403340ad98e602b400580a90fbd02b608286a90736005a054c7e9013f1fc41a787ee8123002c3ef40578aa60f9c1be82fb08c612dc1b98057012e2e141c38e16810b1cac392872302fe06dc0528b6a80cf040c0334031891a1a8c255803080cb0a74032407f8526134a03ec0c1000501ee6868416807b127c01e402583e20092039c4c5017900ce1e684cf0eea1bfc5888167006501b6164826b08523362032c0650ef9017e14a8085177a017c39c40518f9a1c243ba80510999019e0f1827118cd01962be87bb00be0132002cb0d0009017e58686e700a310ec7054049889e10ba023ca0b09a20cc201ec10907ea065a018c04d0af600c2002ce0b000a350a013c40900bd002e00584cb0272009c0f881cf0049009e01381f1004a074c0234031820613343b98b0d059207b44d88d431c16158428e863f08561ccc398807b0701009e0058031007a009c024806500a2019c46f8877111603b402087bb10c62c344b380d280cf002c01e80270092014403284ab18e2019c3f182bb052e1aec074405180ca12ac63888f510f6223c46588e3052a0aec1e98b7a809300f4013800b0092237c43b888b11ea12bc0608500809307c40128b3d006200f4013800b00ca12ac033806d00a231c400b896701822e3c02484ab030e0d0c441406d895607c401282cd11c601f425e406790e621ec1a1886a804f002c2658139006200f4028806700e601fc24687e901b2002c0f88025004e2e3c6128b3d1006031c2248c74804f07c401282cd04be0ab4082800b03ce1c045f4839f00da009c0b2818b0c6e202c0ad80e117921fca03fc7e903e2009416684af00fa1dcc0a08449184a235a03ec25f161a319c45e81e70e02332447e407380a23564018406780161f62028c4cb001604d201ec00b0062132c0cc4031801600c43bd8c7100ca01443ba877f16221ba4033803d0fc603940a6888f02c2221a01ec0310ef631c4005806500a21dd45888773161a019c633807303ce07c401282d309560964664803d015a05e4472403d80621dec638800b00ca01443ba8b110ee62c340338c6700e6096401e82ad038900f600584cb026e1dec0188c710016019402887751622019c3b98b0d18ce01cc0f382a504b200f2039c8b711061df445e406781ee21ca032c01710ea236c4738889068a23aa028c4ab002e0642023c00b12a5011600b88db01aa218201bc383061d00c60f88025167a00c40b984048063132c0058135199e024406c80dd02720a940f8802505de378c6a081e701ae34cc01787e90cd230ac01b849f05f60f6418a87cb00620f1201bc46700cd00c6023841c804f079c09f80150425002e005802703e2009401881ff0956074406081cf020e0e14265813b0946333c0d5862118e2133c3b9877f0dce1ba416d8036806307c40128027039e132c6244027801607c4012804503a6009c00b803104b601fc7164031804e002c02281f1004a074c31584cb0276333c0188d9d03e200940228027002e002c0e9862b05b238b42518ccf01ba0e8c0288216804f009c0224051972e014202fcb970816085a028ce01083901160288065008a0194060805118e2005c3f484ab099e1dfc37487730dce002c315812b199e00c43f183a3024a367437680ad1c5e017a032c00b020e07c4012802f03be131c083821b0706276c05d85d30c560a9412f80d700ca376c03980a907960a242878df31ad20ffc6fd8d3e80e7352c04f811f1a7d019615282d9020e079c078806d0426383c0614051801607c401284cb1c4e276c2638d530276036c19080730489011663880c1002e1fa425584cf0eea1bfc27280a10fce01940a54037808a0ba401b829700a201f417340ad9122239428088fc8153131c1ac409f9aae352a04ecdb10a7d01f615b88be80bf220c5058890808b03e4466403d8fae28443f8400b83e2009400580450842132c0e981d10276333c018807d03a2132c0e9813b055a00c413280d70842171c3348ba5199e0b6406c80af007a017c2338b8700cf019c583405f83a20ab406b80d9015e0b641f382fb00be072c094403d812203640e8811b0b0a17a401e405f85f60f9c0e882ad01ae00c40938c391bb6017c2f6837680cf18f403388fa80ff333c03ec3a313b5017e16c82ad01b237dc03e80d7015e01fc26f81cc807b044c1d781f902be3502013c1f11ace0092005c1f1004a02ec022842103e2009416c81070016009c0958ccf01ba00c44ed84c7074602c40d28265008e085a013c00b008a07c40128027099601dc01e40278016030402284210996119c3bd8c710956041c0f8802502760a940e782ef0142050c1b6836b167a276c059802703ce03ac06f8c87002a06ec0ba402781820314013403d8276073c0508a8d01161f9a005c1f1004a2cf4005812b1866077a005c1f1004a002c4ed402780ee11a43b987750dce2c44013848d0d6e34ec13482a111fe33a4480402780ee11a43bc86e50ee61b9c4298a0b11f23394490400b8016079c02281f1004a0b6408384cb024e04ec15281cf05de01dc0138de317de) (ReplayFast.packedGroup 6 0xdc3f24049863a01241e2404b87ea1072024c52b005d011e02380751191011e12b824f116500de01b8a6314c20cbc563402f86ee00bc3f24041870626cc0be8040808b0fec0dc401d88b60072021c3db004a30ec01189f48083098c25d86a907fa2cfc099403f86ae0fa424c8353097600042e28ddf18b210641f2403d9c960c9201dc4e7041d002e24c8383001500de5648acf0652299201ac2b11c3500ce04c8002806308640f38264805f00bc079804302ad00be079802f06760c8c53a402f94de0cbc571402d87060f6c25c8433006a0f1a012c3db0932145c4c14023801a2df4219401b89c637c2003c1cf03a6308c0e081cf000e006a00ec9b30005001e011848704f211d414380190ada0074003812106e22e5c1d58002803b1e2c00e402384f2041414386cc803f0f6c001401b8392074c0e081cf090e041423e8475020e006c038813507be34f4146401b9846006a00ec371193e250a00dc371198e250a00bc289002a0842002c0050fd5000e0028002801f0ee4218400b89721222002c00b012200bc0028017001e012c00e87f1095a007c0ff87e90046063400d40238fb61fb424b833f0fc9007e24784470842366c01d849f05f600ca00ec017009600bc3f884ad00361f9c020823f0fb607443f640178046389c007c00500ee060c3f44005800a003c02584ad005e123c26687730eea1b9c37f8b110fe21d8c00b87e9003e127c0d787ee802f282c3f0400f800a008c017848f0536005c12e804b095a13343ba87f1004a01342b68b110e7e181c37f848f021e003c0458d71019e021c3f38e0502a207f200bc48f0fe2012c25684cd0eea2c443b187ee800b012c00280231c4e005c247802c802f389c0078e490405001602584ad004600bc24784cd0eea1bfc0878d71003a034471387ef095a13343b982a9001e006c0d880050fb2009404587e7002e12b431c81070d4e006c4ed80bb098e038417b803f079a0fbc024402f801e1f5a011c00f1c59007e00781ff0089005e71287e8801f041402c8017006e007c01787db002e003c3f9801b1c4e1fc424680311622008c0e987ec806f04ac3ec402f802e00960e7801a802f003c3f987e3057a00943f8848d005e07fc3ed86bb002e1fb2017c01f004a1fc4246800f0fe61f8c15e84ad0122108401787db0d761fb412880ff182e366c2be80570fcd00be3f1800f0fe6024402387e1004a1fc401780790fb100be00787f30122006c0d88334804b344c00fc01f020a002c0418058803f0244082800f022a1fa400f8105022a1fa4007802502561f643f687f30fde0d8c722807d07aa1f3424a87e50e3a1f6c01b84730ada021c09e4025820a045401287e8803f00940958e4b0fb21fcc164803c802f006c2e481050fd2005c25f8d610172007a012c04b00be1f8a00dc01b0fb9007e0d683dd094e0e0c121811d0632122404b83f70309006e027801f00960b1c2568025020e39243eb801b005e1fa407787ef1c4e1fc402887ed02d61dd4266844700a6366a028c06909b602aa00dc2c7002e1f9c00d87e9007a389c088404f9c5a007e0278025020e1f8c02c8025009612b400f8051053a134c3f686af03e2108404180470fc201e43ed80b502921f9c02b8d9a80bf01bc3f74051804a04ac012805f00a21fa400b83b50fe1017e02582c7004a01443f883b51a2600f2028c04b095a009400f87e300fe1fb2027c12b004b1f640128c72806312bc0284025820a0164030805f0016108402780250fbe01941c680571b36012c3f887db053a00c2032c04b0fe21f9c03287da80bf002c02f4061804a07544a9405f8106013e639804f0fb9016608a87e8809f0b1401284cb0096013c3f48453002d013e68984cb08a600f63f7818f0fcd00963ec800b0fba1f7c01e804f099634cc012404f809600f41c6804f0fe21fb4246829d0d4a12bc0818bf90b6602ac03487cd0f9e1f4c385814f0852109c2118b1100da15cc2b785df08d61ad405383810c121ccc0aa8528809f1fb40278e49092a0762027c4af17f21f4c2d9870b0f9a1bfc35282c5020602ac0778069079a0f54211846b06fe013c3ed87ef00be389c3f1404f894a0e342d083a9010e026c0878b1900b1012e00787f2807b1f7400dc00f0fe61fb411e87e6801f002c3ef801b0096264c030803d001e12343ed87ed0d760ae459e87dc807b012c4c9804b009e003c030803d03fe1234255807d099e1dfc37481c280c3012c11a87f0801f003c3f1403d845a174c2648105043600f41c184a305ba026c03c8629075605a40498db70b3e163429380610e8208ec04e404f8036013c11a804a809f1fbc3f8801b069e013c3f4404b801e254a012c02f0fd1006e716800f967a003c00d84c9043d006e0d9800f804a04ac012801f03e2132403382a705a21aa43ee87f10fae1a8c00d8101001e361c02580a30fc218dc2d781e302a6091c0428224801f003c054402580ce31cc01287f114b6003c3f487ed09560b443ef8083047e1f9c26284f7070608bc32684e1094618a404d804b03ea13fc29385128107027c3ef406780ce04ac3ee87db00ce007c3f880830016006c011818102da1eec04586a30992041c35487d70fce04041c18ccb0f361f843f48d87013d020e52d87ec80cf02b438083610016296c0588067110222c443788ad1156020c453406781f6)))) (q (q (ReplayFast.packedGroup 5 0xcf4021812f1366001c0048021007a1b04204801d0059002600181310032126419e8043001201b400d4009800601b400187e9000e04c400c8499067a010c09789b307b600345b980090046032a006c4ed0fda000400189b307b612643f98b0f005a199431c842500de29440074007800604c400c8499067a010c09789b3167a074c3f987ed0a92000400387e9001a13b400d866516422c22003c2cd09720e0c010858907fa2dfc14580070ba20e3a00ecb1716950066001812f026201b400c400d800600ac02d863902c621e2004c0030932007422f803f0012007c0cb4009800600fc004806b07b61b1400684bb050204141318419077e05ec00c8baf005d007603180031306377c362801d004a04c40ed401f80061b1400680610012007c0d482f102660efc24183db09761aa422f83e5008a00cc201806b076200ba00fc48307b60e0c00484bb0d52117c1f2804500d62cdc4a083bf0d9e007a030c4bb0d52126408383830912028c4d783bf0c0212ec24c83db016e01cc22f82dd182208b4022801f82f600ba00cc01f0976000c030801880c7000c25d806188be081a00cc01f02662dcc17885330d8a12ec0018499003a15b42c6859f070600643de401f8006018400f83831366073c0998a330136102c59c40618002007c00184b907b6025460d401f8fe6000c4b88499097226cc1ed845f0002025400f87d900c602944fa85a9005a01d463b83e500c228ea031c00319ae350c2d98709114a05dc42b401f800621dc47a816310c500763f980030932007400f80c906f10076001801d096604ca00ec01d05de0754006855d0fe612ec1198071000629540d28982803b2cf43f9400d8fe601f40028b3d0976000c031820909321aa4006839313660f6c04a813305a22dcc17884e119d601c40fa868f13a2069452a400d800601ec168813116e612ec0318499003a13841ed89d1162e00341ae407b83b601ec001407d8fe6001400184c907b60c9a03cc3bf087a1bb203bc0011639003e007842c80eb2f541008c7680df2c2457f85dd161501b6036800507c612e409881d503a604bc4f2838300de17a42128941069a2d2a037c499004a34141a6843280db00141f1813103aa074c001807107060bbc036807500ee17a4037898280ef00141f1838300da10945ac8a5480eb12641f185f10bda0094645804280df304c00687bf14a901b65cb8c6d00522cda034c5351c69019e2fe808080cb079436b40618a961f9202fc3410fc9016619d87e480af0ce43f24053865e1f92028c3290fc9013e19187e480830d1c3f240338d82010200bc27b002d007600e803302e10136007831e806f) (ReplayFast.packedGroup 4 0x3401a808f003618cc03b8941090a0ee41c484ef0092004c1148bd880370034044804b00ba30ac5d54017806600ac01e8071002a013409982ad01ba333c082800f04ca079c01f802f0f6a00b400680690a6a0edc00b824105060ff42448021005201140014017807608ac02a8c1d1c3e062415f400f807a0994019802b00e20054026802f005a00fc59e82d7033e32e41bc85cb003601e40998105199e03741568021001e051463f4015807e001c0158033007a005413380cd00e2007200ac00308160fec204803d002a09940138017055608541438004801f00c400740158006102c1fd840903ce014c10c8015009d014e13c827b00090146066801c809f02345cb8ccf033a08e4099404d819a099c00f400b80ba0132002c00b0009010e4fa8004808326cc002403f88aa001201ec461000900ce22f8004806312ec002402d89aa0012015c4d70009006e31980668013006c00440258a0e0082011c12d000900260048ae8804300c4133401d803a29a456a805300822b445f58ad8803f008400f805900ae299a010cac914ca017c569401f94c20104565401d94d22b3402c8ad48037006c027805314e1006e53b805915c9006601d8374801f019436a400d893e000a004ca7b00a22bd2003c005000612e41ed83270fde000c09880190932)) (q (ReplayFast.packedGroup 3 0x3740994001805600540198071007a00fc017804d0002007c02381e7000a09cc16a8133199e03746fb81a5042100160f387b519fe36e2000c033000200cc015803d00e20054026802f04ca001416a8023007e1ed4016800b0a6e048c03482d5020e079c02183c7071603ac06f8089041600e45ec80a0801700f413282d5020e00b4019800d046214e40058128800b003c019802b007a01c400a804d005e00fc0068133020a037400b80050a7212c460e800b0111001600b8033005600f400a8133007e00b4038802f0f6a01340008ba5199e0414132801303ae0b4c29b80bf07ea0014008401381ba333c08281e7005e) (q (ReplayFast.packedGroup 2 0x1bec2168c68801700cc015801500e20022002c02b002a00cc038803f000a1ed40044005807a00cc000855d00560054038803f000a00dc066804703ce00340058132801b333c06e82ad01c60842005c2d516a6383400c4005807a00cc000802d005601c401f86fb085a14bc5e8855b00a2141c13e8dfb0252) (ReplayFast.packedGroup 1 0xc0208001007e001a000c02b002a00cc0388009007a0014133800b02660ab406e8001006614bc6548bd10049002e01e800504ca000401f80330016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18727 : (runProg 6 (evenMask 217) (s18727,get4 s18727 0) p18727).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h64 h72 h76 h80 h84 h88 h103 h106 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z3973 u8 8) u12 12) u72 72) u76 76)
  have u81 := (R (R (R (R Z3974 u8 8) u12 12) u72 72) u76 76)
  have u33 := (R (R (R (R Z3975 u8 8) u12 12) u72 72) u76 76)
  have u97 := (R (R (R (R Z3976 u8 8) u12 12) u72 72) u76 76)
  have u20 := (R (R (R (R (R Z4735 u8 8) u12 12) u72 72) u76 76) u84 84)
  have good : Claims4 f s18727 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4767 u8 8) u72 72),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1335,Z6560,Z1335,Z1335⟩,(R u106 Z2170 106),(R u113 Z2933 113)⟩,⟨⟨(R u65 Z232 65),(R (R Z4953 u12 12) u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1491 93),(R (R Z6877 u64 64) u128 128),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u109 Z2323 109),Z3068⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5101,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u106 Z1756 106),(R (R Z7822 u64 64) u128 128),(R u106 Z1756 106),(R u106 Z1756 106)⟩,(R u113 Z2549 113),Z3455⟩,⟨⟨(R u29 Z1044 29),Z6144,(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R (R Z1894 u33 33) u39 39),Z2759,Z3765⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4816 u8 8) u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1369,Z6630,Z1369,Z1369⟩,Z2189,Z2983⟩,⟨⟨(R Z297 u72 72),(R (R Z4975 u12 12) u76 76),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u29 Z1509 29),(R (R Z7352 u64 64) u128 128),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u109 (R u106 Z2361 106) 109),(R Z3104 u128 128)⟩,⟨⟨(R Z748 u16 16),Z5703,(R Z748 u16 16),(R Z748 u16 16)⟩,Z1818,(R u49 Z2588 49),Z3536⟩,⟨⟨(R u88 Z1125 88),Z6268,(R u88 Z1125 88),(R u88 Z1125 88)⟩,Z1969,Z2780,Z3823⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4864 u8 8) u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1412,Z6680,Z1412,Z1412⟩,Z2237,Z3016⟩,⟨⟨(R u1 Z414 1),(R (R Z5002 u12 12) u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u29 Z1565 29),(R (R Z7622 u64 64) u128 128),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u109 Z2420 109),(R Z3208 u128 128)⟩,⟨⟨(R Z908 u17 17),Z5974,(R Z908 u17 17),(R Z908 u17 17)⟩,Z1834,Z2628,Z3620⟩,⟨⟨(R u88 Z1180 88),Z6420,(R u88 Z1180 88),(R u88 Z1180 88)⟩,(R u103 Z2024 103),Z2818,Z3876⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4915 u12 12) u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1460 u76 76) u84 84),Z6829,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,(R u106 Z2280 106),Z3044⟩,⟨⟨Z512,(R (R Z5026 u12 12) u76 76),Z512,Z512⟩,⟨(R (R Z1627 u16 16) u24 24),Z7733,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3331⟩,⟨⟨(R (R Z983 u81 81) u84 84),(R (R Z6028 u64 64) u128 128),(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,Z1856,(R u49 Z2682 49),Z3690⟩,⟨⟨Z1254,Z6512,Z1254,Z1254⟩,(R u103 Z2062 103),(R (R Z2862 u24 24) u64 64),(R (R (R (R Z4739 u8 8) u12 12) u72 72) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4774 u8 8) u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1347,Z6576,Z1347,Z1347⟩,(R u106 Z2176 106),Z2953⟩,⟨⟨Z265,(R (R Z4960 u12 12) u76 76),Z265,Z265⟩,⟨(R u93 Z1495 93),(R (R Z7000 u64 64) u128 128),(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u109 Z2328 109),Z3081⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5223,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1787 u33 33) u39 39),(R (R Z7842 u64 64) u128 128),(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,(R u113 Z2553 113),Z3462⟩,⟨⟨(R u93 Z1077 93),Z6154,(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R u109 (R u103 Z1911 103) 109),Z2768,Z3774⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4827 u8 8) u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1392,Z6640,Z1392,Z1392⟩,Z2199,Z2987⟩,⟨⟨(R Z321 u8 8),(R (R Z4980 u12 12) u76 76),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u93 Z1530 93),(R (R Z7521 u64 64) u128 128),(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u109 Z2365 109),(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z776,Z5760,Z776,Z776⟩,Z1822,Z2600,Z3575⟩,⟨⟨(R u88 Z1135 88),(R (R Z6291 u64 64) u128 128),(R u88 Z1135 88),(R u88 Z1135 88)⟩,Z1974,Z2784,Z3842⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4874 u8 8) u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1417,Z6696,Z1417,Z1417⟩,Z2247,Z3028⟩,⟨⟨(R u65 Z441 65),(R (R Z5009 u12 12) u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1569 29),Z7689,(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u109 Z2424 109),(R Z3234 u64 64)⟩,⟨⟨(R (R Z930 u81 81) u84 84),Z5988,(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,Z1838,(R u20 Z2646 20),Z3637⟩,⟨⟨(R u88 Z1184 88),Z6432,(R u88 Z1184 88),(R u88 Z1184 88)⟩,(R u103 Z2028 103),(R u103 Z2823 103),Z3880⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R (R Z4920 u12 12) u76 76),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R u29 Z1468 29),(R (R Z6838 u64 64) u128 128),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u45 Z2297 45),Z3048⟩,⟨⟨(R Z536 u12 12),(R (R Z5044 u12 12) u76 76),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z7747 u64 64) u128 128),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,(R u113 Z2511 113),Z3339⟩,⟨⟨(R Z988 u81 81),Z6052,(R Z988 u81 81),(R Z988 u81 81)⟩,Z1860,(R u113 Z2720 113),Z3726⟩,⟨⟨(R u93 Z1286 93),Z6524,(R u93 Z1286 93),(R u93 Z1286 93)⟩,Z2070,(R u88 Z2870 88),(R (R (R (R Z4745 u8 8) u12 12) u72 72) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4782 u8 8) u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1354,Z6586,Z1354,Z1354⟩,(R u106 Z2180 106),(R Z2969 u42 42)⟩,⟨⟨Z282,(R (R Z4965 u12 12) u76 76),Z282,Z282⟩,⟨(R u93 Z1499 93),(R (R Z7030 u64 64) u128 128),(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u45 Z2337 45),Z3092⟩,⟨⟨Z696,Z5504,Z696,Z696⟩,(R u103 Z1796 103),(R u113 Z2558 113),Z3495⟩,⟨⟨Z1095,Z6184,Z1095,Z1095⟩,Z1937,Z2772,Z3795⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4846 u8 8) u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1396,Z6656,Z1396,Z1396⟩,Z2217,(R u106 Z2991 106)⟩,⟨⟨(R u103 Z341 103),(R (R Z4989 u12 12) u76 76),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u93 Z1534 93),(R (R Z7551 u64 64) u128 128),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u45 Z2394 45),Z3175⟩,⟨⟨(R u80 Z819 80),Z5785,(R u80 Z819 80),(R u80 Z819 80)⟩,Z1826,(R u113 Z2605 113),Z3594⟩,⟨⟨Z1148,Z6378,Z1148,Z1148⟩,(R u103 Z2008 103),Z2792,Z3854⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4902 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u20 Z1424 20),(R (R Z6710 u64 64) u128 128),(R u20 Z1424 20),(R u20 Z1424 20)⟩,(R Z2267 u12 12),Z3032⟩,⟨⟨Z465,(R (R Z5015 u12 12) u76 76),Z465,Z465⟩,⟨(R u93 Z1583 93),(R (R Z7704 u64 64) u128 128),(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R (R Z2460 u16 16) u64 64),(R Z3258 u128 128)⟩,⟨⟨(R Z934 u81 81),Z6004,(R Z934 u81 81),(R Z934 u81 81)⟩,Z1848,Z2668,Z3644⟩,⟨⟨(R u88 Z1231 88),(R (R Z6446 u64 64) u128 128),(R u88 Z1231 88),(R u88 Z1231 88)⟩,Z2042,(R u103 Z2832 103),Z3884⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R (R Z4927 u12 12) u76 76),(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨(R u29 Z1483 29),(R (R Z6847 u64 64) u128 128),(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u109 Z2315 109),Z3052⟩,⟨⟨Z555,(R (R Z5049 u12 12) u76 76),Z555,Z555⟩,⟨Z1712,(R (R Z7767 u64 64) u128 128),Z1712,Z1712⟩,Z2522,Z3359⟩,⟨⟨(R u20 Z997 20),Z6078,(R u20 Z997 20),(R u20 Z997 20)⟩,Z1864,Z2742,Z3756⟩,⟨⟨Z1307,Z6536,Z1307,Z1307⟩,(R u109 (R u106 Z2110 106) 109),(R u88 Z2879 88),(R (R (R (R Z4749 u8 8) u12 12) u72 72) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z4804 u8 8) u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1358,(R (R Z6600 u64 64) u128 128),Z1358,Z1358⟩,(R u106 Z2185 106),Z2976⟩,⟨⟨Z292,(R (R Z4969 u12 12) u76 76),Z292,Z292⟩,⟨(R u29 Z1505 29),(R (R Z7136 u64 64) u128 128),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u109 Z2357 109),(R Z3100 u128 128)⟩,⟨⟨Z741,Z5616,Z741,Z741⟩,(R u103 Z1808 103),(R u49 Z2578 49),Z3506⟩,⟨⟨(R Z1119 u24 24),Z6216,(R Z1119 u24 24),(R Z1119 u24 24)⟩,Z1957,Z2776,Z3816⟩⟩,⟨⟨⟨Z87,(R (R Z4857 u8 8) u72 72),Z87,Z87⟩,⟨Z1406,Z6668,Z1406,Z1406⟩,Z2225,Z3005⟩,⟨⟨(R u103 Z345 103),(R (R Z4998 u12 12) u76 76),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u29 Z1555 29),(R (R Z7587 u64 64) u128 128),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u109 (R u103 Z2410 103) 109),Z3202⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z5956,(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,Z1830,(R u113 Z2615 113),Z3614⟩,⟨⟨(R Z1173 u24 24),Z6406,(R Z1173 u24 24),(R Z1173 u24 24)⟩,(R u103 Z2016 103),Z2809,Z3868⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4908 u12 12) u76 76),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1440,(R (R Z6805 u64 64) u128 128),Z1440,Z1440⟩,(R u106 Z2271 106),Z3037⟩,⟨⟨Z502,(R (R Z5020 u12 12) u76 76),Z502,Z502⟩,⟨(R u93 Z1593 93),(R (R Z7722 u64 64) u128 128),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R Z2482 u128 128),Z3263⟩,⟨⟨(R Z962 u17 17),Z6016,(R Z962 u17 17),(R Z962 u17 17)⟩,Z1852,(R Z2677 u84 84),Z3661⟩,⟨⟨(R u88 (R (R Z1250 u72 72) u84 84) 88),Z6500,(R u88 (R (R Z1250 u72 72) u84 84) 88),(R u88 (R (R Z1250 u72 72) u84 84) 88)⟩,(R u103 Z2057 103),Z2841,(R (R (R (R Z4734 u8 8) u12 12) u72 72) u76 76)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z4934 u12 12) u76 76),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u93 Z1487 93),Z6857,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u109 Z2319 109),Z3061⟩,⟨⟨(R Z560 u76 76),(R (R Z5054 u12 12) u76 76),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R (R Z1737 u33 33) u42 42),(R (R Z7795 u64 64) u128 128),(R (R Z1737 u33 33) u42 42),(R (R Z1737 u33 33) u42 42)⟩,(R u49 Z2527 49),Z3385⟩,⟨⟨(R u20 Z1004 20),(R (R Z6098 u64 64) u128 128),(R u20 Z1004 20),(R u20 Z1004 20)⟩,Z1868,Z2750,Z3761⟩,⟨⟨Z1321,Z6546,Z1321,Z1321⟩,(R u109 Z2122 109),Z2893,(R (R Z4756 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4769 u8 8) u72 72),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1341,Z6564,Z1341,Z1341⟩,(R u106 Z2171 106),(R u113 Z2934 113)⟩,⟨⟨(R u65 Z233 65),(R (R Z4954 u12 12) u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1492 93),(R (R Z6882 u64 64) u128 128),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u109 Z2324 109),Z3072⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5153,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u106 Z1758 106),(R (R Z7826 u64 64) u128 128),(R u106 Z1758 106),(R u106 Z1758 106)⟩,(R u113 Z2550 113),Z3456⟩,⟨⟨(R Z1065 u17 17),Z6146,(R Z1065 u17 17),(R Z1065 u17 17)⟩,(R u109 (R u103 Z1899 103) 109),Z2762,Z3767⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4822 u8 8) u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1380,Z6632,Z1380,Z1380⟩,Z2193,(R u106 Z2984 106)⟩,⟨⟨(R Z299 u72 72),(R (R Z4976 u12 12) u76 76),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u29 Z1510 29),(R (R Z7361 u64 64) u128 128),(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u109 (R u106 Z2362 106) 109),(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u80 Z755 80),Z5713,(R u80 Z755 80),(R u80 Z755 80)⟩,Z1819,(R u49 Z2589 49),Z3540⟩,⟨⟨Z1127,Z6272,Z1127,Z1127⟩,Z1971,Z2781,Z3826⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4867 u8 8) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1413,(R (R Z6686 u64 64) u128 128),Z1413,Z1413⟩,Z2238,Z3018⟩,⟨⟨(R u1 Z420 1),(R (R Z5003 u12 12) u76 76),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u29 Z1566 29),(R (R Z7626 u64 64) u128 128),(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u109 Z2421 109),Z3209⟩,⟨⟨Z926,Z5978,Z926,Z926⟩,Z1835,(R u20 Z2638 20),Z3632⟩,⟨⟨(R u88 Z1181 88),Z6424,(R u88 Z1181 88),(R u88 Z1181 88)⟩,(R u103 Z2025 103),(R u103 Z2819 103),Z3877⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4917 u12 12) u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1463 u76 76) u84 84),Z6830,(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,(R u106 Z2282 106),Z3045⟩,⟨⟨Z525,(R (R Z5027 u12 12) u76 76),Z525,Z525⟩,⟨(R (R Z1628 u24 24) u64 64),Z7735,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,(R u113 Z2506 113),Z3333⟩,⟨⟨(R (R Z984 u81 81) u84 84),Z6032,(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,Z1857,(R u113 Z2708 113),Z3691⟩,⟨⟨(R u29 Z1255 29),Z6516,(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u103 Z2064 103),(R (R Z2864 u24 24) u64 64),(R (R (R (R Z4740 u8 8) u12 12) u72 72) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4775 u8 8) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1348,Z6578,Z1348,Z1348⟩,(R u106 Z2177 106),Z2959⟩,⟨⟨Z267,(R (R Z4962 u12 12) u76 76),Z267,Z267⟩,⟨(R u93 Z1496 93),(R (R Z7015 u64 64) u128 128),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u45 Z2331 45),Z3086⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5255,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1788 u33 33) u39 39),(R (R Z7851 u64 64) u128 128),(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,(R u113 Z2554 113),Z3465⟩,⟨⟨(R u93 Z1082 93),Z6156,(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R u109 (R u103 Z1912 103) 109),Z2769,Z3787⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4835 u8 8) u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1393,Z6644,Z1393,Z1393⟩,Z2205,(R u106 Z2988 106)⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R (R Z4985 u12 12) u76 76),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u93 Z1531 93),(R (R Z7530 u64 64) u128 128),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u45 Z2383 45),(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u80 Z806 80),Z5775,(R u80 Z806 80),(R u80 Z806 80)⟩,Z1823,(R u113 Z2602 113),Z3577⟩,⟨⟨(R u88 Z1137 88),(R (R Z6292 u64 64) u128 128),(R u88 Z1137 88),(R u88 Z1137 88)⟩,Z1975,Z2785,Z3843⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4875 u8 8) u72 72),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u20 Z1418 20),(R (R Z6700 u64 64) u128 128),(R u20 Z1418 20),(R u20 Z1418 20)⟩,Z2248,Z3029⟩,⟨⟨(R u65 Z446 65),(R (R Z5010 u12 12) u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1580 93),Z7691,(R u93 Z1580 93),(R u93 Z1580 93)⟩,Z2435,(R Z3235 u64 64)⟩,⟨⟨(R (R Z931 u81 81) u84 84),Z5992,(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,Z1845,(R u20 Z2647 20),Z3639⟩,⟨⟨Z1193,Z6436,Z1193,Z1193⟩,(R u103 Z2029 103),(R u103 Z2827 103),Z3881⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R (R Z4922 u12 12) u76 76),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u29 Z1470 29),Z6839,(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u45 Z2312 45),Z3049⟩,⟨⟨Z550,(R (R Z5045 u12 12) u76 76),Z550,Z550⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z7753 u64 64) u128 128),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,(R u113 Z2512 113),Z3341⟩,⟨⟨(R u20 Z991 20),Z6060,(R u20 Z991 20),(R u20 Z991 20)⟩,Z1861,Z2731,Z3729⟩,⟨⟨(R u93 Z1287 93),Z6528,(R u93 Z1287 93),(R u93 Z1287 93)⟩,Z2073,Z2872,(R (R (R (R Z4746 u8 8) u12 12) u72 72) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z4783 u8 8) u72 72),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1355,Z6588,Z1355,Z1355⟩,(R u106 Z2182 106),(R Z2970 u42 42)⟩,⟨⟨Z283,(R (R Z4966 u12 12) u76 76),Z283,Z283⟩,⟨(R u29 Z1501 29),(R (R Z7036 u64 64) u128 128),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u45 Z2338 45),Z3093⟩,⟨⟨(R u80 Z708 80),Z5588,(R u80 Z708 80),(R u80 Z708 80)⟩,(R u103 Z1797 103),Z2574,Z3498⟩,⟨⟨(R Z1116 u24 24),Z6190,(R Z1116 u24 24),(R Z1116 u24 24)⟩,Z1940,Z2773,Z3811⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4847 u8 8) u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1400,Z6658,Z1400,Z1400⟩,Z2220,(R u106 Z2992 106)⟩,⟨⟨(R u103 Z342 103),(R (R Z4991 u12 12) u76 76),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u93 Z1535 93),(R (R Z7556 u64 64) u128 128),(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u45 Z2395 45),Z3176⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),Z5804,(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,Z1827,(R u113 Z2612 113),Z3595⟩,⟨⟨Z1167,Z6386,Z1167,Z1167⟩,(R u103 Z2009 103),Z2796,Z3860⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4903 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1426,(R (R Z6712 u64 64) u128 128),Z1426,Z1426⟩,(R (R Z2268 u12 12) u42 42),Z3033⟩,⟨⟨Z491,(R (R Z5017 u12 12) u76 76),Z491,Z491⟩,⟨(R u93 Z1590 93),Z7706,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R (R Z2461 u16 16) u64 64),(R Z3259 u128 128)⟩,⟨⟨(R u20 Z941 20),Z6006,(R u20 Z941 20),(R u20 Z941 20)⟩,Z1849,Z2671,Z3645⟩,⟨⟨(R u88 Z1236 88),(R (R Z6448 u64 64) u128 128),(R u88 Z1236 88),(R u88 Z1236 88)⟩,Z2044,(R u103 Z2833 103),Z3885⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R (R Z4928 u12 12) u76 76),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨(R u93 Z1484 93),Z6848,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u109 Z2316 109),Z3054⟩,⟨⟨Z556,(R (R Z5051 u12 12) u76 76),Z556,Z556⟩,⟨(R (R Z1733 u33 33) u42 42),Z7770,(R (R Z1733 u33 33) u42 42),(R (R Z1733 u33 33) u42 42)⟩,(R u49 Z2523 49),Z3372⟩,⟨⟨(R u20 Z998 20),Z6080,(R u20 Z998 20),(R u20 Z998 20)⟩,Z1865,Z2745,Z3758⟩,⟨⟨Z1309,Z6540,Z1309,Z1309⟩,(R u109 (R u106 Z2115 106) 109),(R u88 Z2882 88),(R (R (R (R Z4750 u8 8) u12 12) u72 72) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z4809 u8 8) u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1359,Z6604,Z1359,Z1359⟩,(R u106 Z2186 106),(R u106 Z2978 106)⟩,⟨⟨Z293,(R (R Z4970 u12 12) u76 76),Z293,Z293⟩,⟨(R u29 Z1506 29),(R (R Z7157 u64 64) u128 128),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u109 Z2358 109),(R Z3101 u128 128)⟩,⟨⟨Z742,Z5666,Z742,Z742⟩,(R u103 Z1809 103),(R u49 Z2579 49),Z3517⟩,⟨⟨(R Z1121 u24 24),(R (R Z6232 u64 64) u128 128),(R Z1121 u24 24),(R Z1121 u24 24)⟩,Z1962,Z2777,Z3818⟩⟩,⟨⟨⟨Z88,(R (R Z4858 u8 8) u72 72),Z88,Z88⟩,⟨Z1407,(R (R Z6670 u64 64) u128 128),Z1407,Z1407⟩,Z2230,Z3006⟩,⟨⟨(R u103 Z346 103),(R (R Z4999 u12 12) u76 76),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u29 Z1556 29),(R (R Z7596 u64 64) u128 128),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u109 Z2411 109),(R Z3205 u128 128)⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z5960,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,Z1831,(R u113 Z2616 113),Z3615⟩,⟨⟨(R u88 Z1175 88),Z6408,(R u88 Z1175 88),(R u88 Z1175 88)⟩,(R u103 Z2019 103),(R Z2810 u39 39),Z3873⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4909 u12 12) u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1443,Z6807,Z1443,Z1443⟩,Z2274,Z3038⟩,⟨⟨(R u106 Z503 106),(R (R Z5023 u12 12) u76 76),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u93 Z1594 93),(R (R Z7726 u64 64) u128 128),(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u49 Z2490 49),Z3317⟩,⟨⟨Z979,Z6020,Z979,Z979⟩,Z1853,(R Z2678 u84 84),Z3665⟩,⟨⟨(R u88 (R Z1251 u72 72) 88),Z6506,(R u88 (R Z1251 u72 72) 88),(R u88 (R Z1251 u72 72) 88)⟩,(R u103 Z2058 103),Z2843,(R (R (R (R Z4736 u8 8) u12 12) u72 72) u76 76)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z4935 u12 12) u76 76),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u93 Z1488 93),(R (R Z6862 u64 64) u128 128),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u109 Z2320 109),Z3062⟩,⟨⟨(R Z561 u76 76),(R (R Z5055 u12 12) u76 76),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u106 Z1749 106),(R (R Z7811 u64 64) u128 128),(R u106 Z1749 106),(R u106 Z1749 106)⟩,(R u49 Z2528 49),Z3427⟩,⟨⟨(R u20 Z1005 20),(R (R Z6100 u64 64) u128 128),(R u20 Z1005 20),(R u20 Z1005 20)⟩,Z1869,Z2752,Z3762⟩,⟨⟨Z1322,Z6548,Z1322,Z1322⟩,(R u106 Z2164 106),(R u49 Z2895 49),(R (R Z4758 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z4770 u8 8) u72 72),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1343,(R (R Z6568 u64 64) u128 128),Z1343,Z1343⟩,(R u106 Z2174 106),Z2942⟩,⟨⟨Z244,(R (R Z4956 u12 12) u76 76),Z244,Z244⟩,⟨(R u93 Z1493 93),(R (R Z6958 u64 64) u128 128),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u109 Z2325 109),(R Z3075 u64 64)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5154,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1761 u97 97),(R (R Z7831 u64 64) u128 128),(R Z1761 u97 97),(R Z1761 u97 97)⟩,(R u113 Z2551 113),Z3458⟩,⟨⟨(R u93 Z1070 93),Z6148,(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R u109 Z1905 109),Z2763,Z3769⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4824 u8 8) u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1382,Z6636,Z1382,Z1382⟩,Z2197,Z2985⟩,⟨⟨Z300,(R (R Z4977 u12 12) u76 76),Z300,Z300⟩,⟨(R u93 Z1527 93),Z7490,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u109 Z2363 109),(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u80 Z756 80),Z5715,(R u80 Z756 80),(R u80 Z756 80)⟩,Z1820,(R u49 Z2590 49),Z3559⟩,⟨⟨(R u88 Z1133 88),Z6276,(R u88 Z1133 88),(R u88 Z1133 88)⟩,Z1972,Z2782,Z3829⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4872 u8 8) u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1414,(R (R Z6688 u64 64) u128 128),Z1414,Z1414⟩,Z2241,Z3023⟩,⟨⟨(R u1 Z421 1),(R (R Z5007 u12 12) u76 76),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u29 Z1567 29),(R (R Z7631 u64 64) u128 128),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u109 (R u103 Z2422 103) 109),Z3211⟩,⟨⟨Z927,Z5980,Z927,Z927⟩,Z1836,(R u20 Z2644 20),Z3633⟩,⟨⟨(R u88 Z1182 88),Z6426,(R u88 Z1182 88),(R u88 Z1182 88)⟩,(R u103 Z2026 103),(R u103 Z2821 103),Z3878⟩⟩,⟨⟨⟨Z141,(R (R Z4918 u12 12) u76 76),Z141,Z141⟩,⟨(R (R Z1464 u76 76) u84 84),Z6831,(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,Z2285,Z3046⟩,⟨⟨Z530,(R (R Z5028 u12 12) u76 76),Z530,Z530⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z7740 u64 64) u128 128),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u113 Z2507 113),Z3335⟩,⟨⟨(R (R Z985 u81 81) u84 84),Z6036,(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,Z1858,(R u113 Z2714 113),Z3719⟩,⟨⟨(R Z1278 u17 17),Z6518,(R Z1278 u17 17),(R Z1278 u17 17)⟩,Z2067,(R (R Z2866 u24 24) u64 64),(R (R (R (R Z4741 u8 8) u12 12) u72 72) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4780 u8 8) u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1350,Z6580,Z1350,Z1350⟩,(R u106 Z2178 106),Z2964⟩,⟨⟨(R Z270 u8 8),(R (R Z4963 u12 12) u76 76),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u93 Z1497 93),(R (R Z7021 u64 64) u128 128),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u45 Z2332 45),Z3087⟩,⟨⟨(R Z694 u16 16),Z5276,(R Z694 u16 16),(R Z694 u16 16)⟩,(R Z1789 u33 33),(R u113 Z2555 113),Z3488⟩,⟨⟨(R u93 Z1083 93),Z6160,(R u93 Z1083 93),(R u93 Z1083 93)⟩,Z1924,Z2770,Z3793⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4837 u8 8) u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1394,Z6648,Z1394,Z1394⟩,Z2209,(R u106 Z2989 106)⟩,⟨⟨(R Z326 u39 39),(R (R Z4987 u12 12) u76 76),(R Z326 u39 39),(R Z326 u39 39)⟩,⟨(R u93 Z1532 93),(R (R Z7538 u64 64) u128 128),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u45 Z2385 45),(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u80 Z807 80),Z5778,(R u80 Z807 80),(R u80 Z807 80)⟩,Z1824,(R u113 Z2603 113),Z3589⟩,⟨⟨Z1140,Z6350,Z1140,Z1140⟩,Z1976,Z2786,Z3847⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4898 u8 8) u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1420,Z6704,Z1420,Z1420⟩,Z2259,Z3030⟩,⟨⟨Z455,(R (R Z5011 u12 12) u76 76),Z455,Z455⟩,⟨(R u93 Z1581 93),(R (R Z7696 u64 64) u128 128),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R (R Z2458 u16 16) u64 64),Z3237⟩,⟨⟨(R (R Z932 u81 81) u84 84),Z5996,(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,Z1846,Z2649,Z3641⟩,⟨⟨Z1200,Z6440,Z1200,Z1200⟩,Z2030,(R u103 Z2829 103),Z3882⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R (R Z4923 u12 12) u76 76),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R u29 Z1474 29),Z6840,(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u109 Z2313 109),Z3050⟩,⟨⟨Z551,(R (R Z5047 u12 12) u76 76),Z551,Z551⟩,⟨(R u88 (R u80 Z1640 80) 88),(R (R Z7762 u64 64) u128 128),(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,(R u113 Z2515 113),Z3351⟩,⟨⟨(R u20 Z992 20),Z6064,(R u20 Z992 20),(R u20 Z992 20)⟩,Z1862,Z2734,Z3735⟩,⟨⟨(R u93 Z1292 93),(R (R Z6530 u64 64) u128 128),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R Z2082 u72 72),(R u88 Z2873 88),(R (R (R (R Z4747 u8 8) u12 12) u72 72) u76 76)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4799 u8 8) u72 72),Z35,Z35⟩,⟨Z1356,Z6592,Z1356,Z1356⟩,(R u106 Z2183 106),(R Z2972 u42 42)⟩,⟨⟨Z290,(R (R Z4967 u12 12) u76 76),Z290,Z290⟩,⟨(R u29 Z1502 29),(R (R Z7094 u64 64) u128 128),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u45 Z2339 45),Z3094⟩,⟨⟨Z722,Z5611,Z722,Z722⟩,(R u103 Z1798 103),Z2575,Z3500⟩,⟨⟨(R Z1117 u24 24),Z6192,(R Z1117 u24 24),(R Z1117 u24 24)⟩,Z1943,Z2774,Z3813⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4848 u8 8) u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1402,Z6660,Z1402,Z1402⟩,Z2223,Z2994⟩,⟨⟨Z343,(R (R Z4992 u12 12) u76 76),Z343,Z343⟩,⟨(R u93 Z1536 93),(R (R Z7560 u64 64) u128 128),(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R u45 Z2398 45),(R Z3181 u64 64)⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z5860,(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,Z1828,(R u113 Z2613 113),Z3596⟩,⟨⟨(R Z1170 u24 24),(R (R Z6398 u64 64) u128 128),(R Z1170 u24 24),(R Z1170 u24 24)⟩,(R u103 Z2010 103),Z2802,Z3861⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4904 u12 12) u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u20 Z1428 20),Z6793,(R u20 Z1428 20),(R u20 Z1428 20)⟩,(R u106 Z2269 106),Z3034⟩,⟨⟨(R u106 Z492 106),(R (R Z5018 u12 12) u76 76),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u93 Z1591 93),(R (R Z7711 u64 64) u128 128),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u80 Z2468 80),(R Z3260 u128 128)⟩,⟨⟨(R u20 Z943 20),Z6008,(R u20 Z943 20),(R u20 Z943 20)⟩,Z1850,Z2675,Z3647⟩,⟨⟨(R u88 Z1242 88),Z6494,(R u88 Z1242 88),(R u88 Z1242 88)⟩,Z2047,Z2835,Z3886⟩⟩,⟨⟨⟨Z194,(R (R Z4931 u12 12) u76 76),Z194,Z194⟩,⟨(R u93 Z1485 93),Z6850,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u109 Z2317 109),Z3056⟩,⟨⟨Z557,(R (R Z5052 u12 12) u76 76),Z557,Z557⟩,⟨(R Z1735 u33 33),(R (R Z7775 u64 64) u128 128),(R Z1735 u33 33),(R Z1735 u33 33)⟩,(R u49 Z2524 49),Z3380⟩,⟨⟨(R u20 Z999 20),Z6084,(R u20 Z999 20),(R u20 Z999 20)⟩,Z1866,Z2748,Z3759⟩,⟨⟨Z1310,Z6542,Z1310,Z1310⟩,(R u109 (R u106 Z2116 106) 109),(R u88 Z2885 88),(R (R Z4751 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z4811 u8 8) u72 72),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1360,Z6608,Z1360,Z1360⟩,(R u106 Z2187 106),Z2979⟩,⟨⟨(R Z294 u72 72),(R (R Z4973 u12 12) u76 76),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u29 Z1507 29),(R (R Z7247 u64 64) u128 128),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u109 Z2359 109),Z3102⟩,⟨⟨(R Z746 u16 16),Z5668,(R Z746 u16 16),(R Z746 u16 16)⟩,(R u103 Z1810 103),(R u49 Z2586 49),Z3528⟩,⟨⟨(R u88 Z1122 88),Z6244,(R u88 Z1122 88),(R u88 Z1122 88)⟩,Z1963,Z2778,Z3820⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4859 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1408,(R (R Z6672 u64 64) u128 128),Z1408,Z1408⟩,Z2235,Z3009⟩,⟨⟨(R Z347 u72 72),(R (R Z5000 u12 12) u76 76),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u29 Z1557 29),(R (R Z7604 u64 64) u128 128),(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u109 Z2412 109),(R Z3206 u128 128)⟩,⟨⟨(R u20 Z894 20),Z5964,(R u20 Z894 20),(R u20 Z894 20)⟩,Z1832,(R u113 Z2617 113),Z3618⟩,⟨⟨(R u88 Z1177 88),Z6412,(R u88 Z1177 88),(R u88 Z1177 88)⟩,(R u103 Z2021 103),Z2815,Z3874⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4911 u12 12) u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1446,Z6812,Z1446,Z1446⟩,Z2276,Z3042⟩,⟨⟨(R u106 Z504 106),(R (R Z5024 u12 12) u76 76),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u93 Z1595 93),(R (R Z7729 u64 64) u128 128),(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u49 Z2492 49),Z3318⟩,⟨⟨Z980,Z6024,Z980,Z980⟩,Z1854,(R Z2679 u84 84),Z3672⟩,⟨⟨(R u88 (R (R Z1252 u72 72) u84 84) 88),Z6508,(R u88 (R (R Z1252 u72 72) u84 84) 88),(R u88 (R (R Z1252 u72 72) u84 84) 88)⟩,(R u103 Z2059 103),Z2846,(R (R (R (R Z4737 u8 8) u12 12) u72 72) u76 76)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4936 u12 12) u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1489 93),(R (R Z6868 u64 64) u128 128),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u109 Z2321 109),Z3066⟩,⟨⟨(R Z562 u76 76),(R (R Z5056 u12 12) u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u106 Z1753 106),(R (R Z7816 u64 64) u128 128),(R u106 Z1753 106),(R u106 Z1753 106)⟩,(R u49 Z2530 49),Z3451⟩,⟨⟨(R u20 Z1009 20),Z6120,(R u20 Z1009 20),(R u20 Z1009 20)⟩,Z1870,Z2754,Z3763⟩,⟨⟨Z1323,Z6552,Z1323,Z1323⟩,(R u106 Z2165 106),(R u113 Z2921 113),(R (R Z4764 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4773 u8 8) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1344,Z6572,Z1344,Z1344⟩,(R u106 Z2175 106),Z2946⟩,⟨⟨Z247,(R (R Z4957 u12 12) u76 76),Z247,Z247⟩,⟨(R u93 Z1494 93),(R (R Z6991 u64 64) u128 128),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u109 Z2326 109),Z3080⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5162,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1765,(R (R Z7832 u64 64) u128 128),Z1765,Z1765⟩,(R u113 Z2552 113),Z3460⟩,⟨⟨(R u93 Z1076 93),Z6152,(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u109 Z1906 109),Z2764,Z3771⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4825 u8 8) u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1383,Z6638,Z1383,Z1383⟩,Z2198,(R u106 Z2986 106)⟩,⟨⟨Z314,(R (R Z4979 u12 12) u76 76),Z314,Z314⟩,⟨(R u93 Z1528 93),(R (R Z7500 u64 64) u128 128),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u109 Z2364 109),(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u80 Z757 80),Z5757,(R u80 Z757 80),(R u80 Z757 80)⟩,Z1821,(R u49 Z2591 49),Z3572⟩,⟨⟨(R u88 Z1134 88),Z6284,(R u88 Z1134 88),(R u88 Z1134 88)⟩,Z1973,Z2783,Z3830⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4873 u8 8) u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u20 Z1415 20),Z6694,(R u20 Z1415 20),(R u20 Z1415 20)⟩,Z2242,Z3026⟩,⟨⟨(R u65 Z434 65),(R (R Z5008 u12 12) u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1568 29),Z7688,(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u109 (R u103 Z2423 103) 109),(R Z3233 u64 64)⟩,⟨⟨Z929,Z5986,Z929,Z929⟩,Z1837,Z2645,Z3635⟩,⟨⟨(R u88 Z1183 88),Z6428,(R u88 Z1183 88),(R u88 Z1183 88)⟩,(R u103 Z2027 103),Z2822,Z3879⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),(R (R Z4919 u12 12) u76 76),(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨(R (R Z1465 u76 76) u84 84),Z6833,(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,(R Z2293 u76 76),Z3047⟩,⟨⟨Z531,(R (R Z5043 u12 12) u76 76),Z531,Z531⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z7742,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,(R u113 Z2508 113),Z3337⟩,⟨⟨(R (R Z986 u81 81) u84 84),Z6046,(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,Z1859,(R u113 Z2719 113),Z3725⟩,⟨⟨(R u93 Z1281 93),Z6520,(R u93 Z1281 93),(R u93 Z1281 93)⟩,Z2068,Z2867,(R (R (R (R Z4742 u8 8) u12 12) u72 72) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4781 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1353,Z6584,Z1353,Z1353⟩,(R u106 Z2179 106),(R Z2967 u42 42)⟩,⟨⟨Z281,(R (R Z4964 u12 12) u76 76),Z281,Z281⟩,⟨(R u93 Z1498 93),(R (R Z7026 u64 64) u128 128),(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u45 Z2333 45),Z3088⟩,⟨⟨(R Z695 u16 16),Z5472,(R Z695 u16 16),(R Z695 u16 16)⟩,(R (R Z1791 u33 33) u39 39),(R u113 Z2557 113),Z3493⟩,⟨⟨(R Z1091 u81 81),(R (R Z6168 u64 64) u128 128),(R Z1091 u81 81),(R Z1091 u81 81)⟩,Z1936,Z2771,Z3794⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4838 u8 8) u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1395,(R (R Z6652 u64 64) u128 128),Z1395,Z1395⟩,Z2212,Z2990⟩,⟨⟨Z340,(R (R Z4988 u12 12) u76 76),Z340,Z340⟩,⟨(R u93 Z1533 93),(R (R Z7545 u64 64) u128 128),(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u45 Z2386 45),Z3158⟩,⟨⟨(R u80 Z813 80),Z5783,(R u80 Z813 80),(R u80 Z813 80)⟩,Z1825,(R u113 Z2604 113),Z3591⟩,⟨⟨Z1146,Z6358,Z1146,Z1146⟩,(R u103 Z2004 103),Z2787,Z3853⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4899 u8 8) u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u20 Z1422 20),(R (R Z6708 u64 64) u128 128),(R u20 Z1422 20),(R u20 Z1422 20)⟩,(R (R Z2266 u12 12) u42 42),Z3031⟩,⟨⟨Z459,(R (R Z5012 u12 12) u76 76),Z459,Z459⟩,⟨(R u93 Z1582 93),Z7697,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R (R Z2459 u16 16) u64 64),Z3255⟩,⟨⟨(R (R Z933 u81 81) u84 84),Z6000,(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,Z1847,Z2665,Z3642⟩,⟨⟨(R u88 Z1229 88),Z6444,(R u88 Z1229 88),(R u88 Z1229 88)⟩,Z2041,(R u103 Z2830 103),Z3883⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4924 u12 12) u76 76),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u29 Z1477 29),Z6842,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u109 Z2314 109),Z3051⟩,⟨⟨Z554,(R (R Z5048 u12 12) u76 76),Z554,Z554⟩,⟨(R u88 (R u80 Z1649 80) 88),(R (R Z7765 u64 64) u128 128),(R u88 (R u80 Z1649 80) 88),(R u88 (R u80 Z1649 80) 88)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3352⟩,⟨⟨(R u20 Z993 20),Z6068,(R u20 Z993 20),(R u20 Z993 20)⟩,Z1863,Z2736,Z3739⟩,⟨⟨(R Z1304 u81 81),(R (R Z6532 u64 64) u128 128),(R Z1304 u81 81),(R Z1304 u81 81)⟩,Z2083,Z2878,(R (R (R (R Z4748 u8 8) u12 12) u72 72) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4803 u8 8) u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1357,Z6596,Z1357,Z1357⟩,(R u106 Z2184 106),(R u106 Z2975 106)⟩,⟨⟨Z291,(R (R Z4968 u12 12) u76 76),Z291,Z291⟩,⟨(R u29 Z1504 29),(R (R Z7127 u64 64) u128 128),(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u109 (R u106 Z2356 106) 109),Z3098⟩,⟨⟨Z724,Z5615,Z724,Z724⟩,Z1800,(R u49 Z2576 49),Z3501⟩,⟨⟨(R Z1118 u24 24),Z6200,(R Z1118 u24 24),(R Z1118 u24 24)⟩,Z1948,Z2775,Z3814⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4856 u8 8) u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1403,Z6664,Z1403,Z1403⟩,Z2224,Z2999⟩,⟨⟨(R u103 Z344 103),(R (R Z4993 u12 12) u76 76),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u29 Z1554 29),(R (R Z7563 u64 64) u128 128),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u109 Z2409 109),(R Z3182 u64 64)⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z5869,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,Z1829,(R u113 Z2614 113),Z3613⟩,⟨⟨(R Z1171 u24 24),(R (R Z6400 u64 64) u128 128),(R Z1171 u24 24),(R Z1171 u24 24)⟩,(R u103 Z2015 103),Z2805,Z3866⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4907 u12 12) u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u20 Z1431 20),Z6795,(R u20 Z1431 20),(R u20 Z1431 20)⟩,(R u106 Z2270 106),Z3035⟩,⟨⟨(R u106 Z495 106),(R (R Z5019 u12 12) u76 76),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u93 Z1592 93),(R (R Z7717 u64 64) u128 128),(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u80 Z2479 80),(R Z3261 u128 128)⟩,⟨⟨(R u20 Z945 20),Z6012,(R u20 Z945 20),(R u20 Z945 20)⟩,Z1851,(R Z2676 u84 84),Z3651⟩,⟨⟨(R u88 (R (R Z1248 u72 72) u84 84) 88),Z6496,(R u88 (R (R Z1248 u72 72) u84 84) 88),(R u88 (R (R Z1248 u72 72) u84 84) 88)⟩,(R (R Z2053 u8 8) u39 39),Z2840,(R (R (R (R Z4733 u8 8) u12 12) u72 72) u76 76)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4933 u12 12) u76 76),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1486 93),(R (R Z6855 u64 64) u128 128),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u109 Z2318 109),Z3060⟩,⟨⟨(R Z559 u76 76),(R (R Z5053 u12 12) u76 76),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R (R Z1736 u33 33) u42 42),(R (R Z7790 u64 64) u128 128),(R (R Z1736 u33 33) u42 42),(R (R Z1736 u33 33) u42 42)⟩,(R u49 Z2525 49),Z3382⟩,⟨⟨(R u20 Z1003 20),Z6096,(R u20 Z1003 20),(R u20 Z1003 20)⟩,Z1867,Z2749,Z3760⟩,⟨⟨Z1316,Z6544,Z1316,Z1316⟩,(R u109 Z2121 109),(R Z2887 u128 128),(R (R Z4754 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z4812 u8 8) u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1368,(R (R Z6628 u64 64) u128 128),Z1368,Z1368⟩,(R u106 Z2188 106),(R u106 Z2982 106)⟩,⟨⟨(R Z296 u72 72),(R (R Z4974 u12 12) u76 76),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u29 Z1508 29),(R (R Z7319 u64 64) u128 128),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u109 (R u106 Z2360 106) 109),(R Z3103 u128 128)⟩,⟨⟨(R Z747 u16 16),Z5671,(R Z747 u16 16),(R Z747 u16 16)⟩,(R Z1815 u97 97),(R u49 Z2587 49),Z3531⟩,⟨⟨(R u88 Z1124 88),Z6252,(R u88 Z1124 88),(R u88 Z1124 88)⟩,Z1966,Z2779,Z3821⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4863 u8 8) u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1409,Z6676,Z1409,Z1409⟩,Z2236,Z3011⟩,⟨⟨(R u1 Z408 1),(R (R Z5001 u12 12) u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1564 29),(R (R Z7617 u64 64) u128 128),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u109 (R u103 Z2419 103) 109),(R Z3207 u128 128)⟩,⟨⟨(R u20 Z897 20),Z5968,(R u20 Z897 20),(R u20 Z897 20)⟩,Z1833,Z2626,Z3619⟩,⟨⟨(R u88 Z1179 88),Z6416,(R u88 Z1179 88),(R u88 Z1179 88)⟩,(R u103 Z2022 103),(R u103 Z2816 103),Z3875⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4912 u12 12) u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1452,(R (R Z6817 u64 64) u128 128),Z1452,Z1452⟩,(R u106 Z2279 106),Z3043⟩,⟨⟨(R u106 Z505 106),(R (R Z5025 u12 12) u76 76),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1606,(R (R Z7731 u64 64) u128 128),Z1606,Z1606⟩,(R u49 Z2499 49),Z3321⟩,⟨⟨Z981,(R (R Z6026 u64 64) u128 128),Z981,Z981⟩,Z1855,(R Z2680 u84 84),Z3689⟩,⟨⟨(R u88 (R (R Z1253 u72 72) u84 84) 88),Z6510,(R u88 (R (R Z1253 u72 72) u84 84) 88),(R u88 (R (R Z1253 u72 72) u84 84) 88)⟩,(R u103 Z2061 103),Z2852,(R (R (R (R Z4738 u8 8) u12 12) u72 72) u76 76)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4952 u12 12) u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1490 93),(R (R Z6873 u64 64) u128 128),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u109 Z2322 109),Z3067⟩,⟨⟨(R Z563 u76 76),Z5099,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u106 Z1755 106),(R (R Z7817 u64 64) u128 128),(R u106 Z1755 106),(R u106 Z1755 106)⟩,(R u49 Z2532 49),Z3452⟩,⟨⟨Z1042,Z6126,Z1042,Z1042⟩,Z1871,Z2757,Z3764⟩,⟨⟨Z1327,Z6556,Z1327,Z1327⟩,(R u106 Z2166 106),(R u113 Z2928 113),(R (R Z4765 u8 8) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18727 ok18727)
