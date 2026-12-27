import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s24001 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14228414548) (lf 57349) (lf 57349)) (node (lf 10847144907794593103878) (lf 7822284274044454305838) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5302214667) (lf 1130533258909286422) (lf 5302214667) (lf 5302214667)) (lf 135805189939383)) (node (node (lf 1188963496369373188) (lf 810731503327019032) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 131404458746023) (lf 12080382004) (lf 131404458746023) (lf 131404458746023)) (node (lf 53332287332377) (lf 1130537662861443182) (lf 53332287332377) (lf 53332287332377)) (lf 3260681)) (node (node (lf 83418980840614172431630340) (lf 95668115193886) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9076653869361651925158) (lf 1144019866925006912) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1990851) (lf 1062931982679670806) (lf 1990851) (lf 1990851)) (lf 3490125)) (node (node (lf 48932092846089) (lf 139649252049008) (lf 48932092846089) (lf 48932092846089)) (node (lf 8523341879) (lf 139646433362016) (lf 8523341879) (lf 8523341879)) (node (lf 62129722466349) (lf 9445804923614265196600) (lf 62129722466349) (lf 62129722466349)) (lf 107213659242520))) (node (node (node (lf 1204363) (lf 17046986878) (lf 1204363) (lf 1204363)) (node (lf 128104447402149) (lf 1135002771931119662) (lf 128104447402149) (lf 128104447402149)) (node (lf 16309215443) (lf 138001997414448) (lf 16309215443) (lf 16309215443)) (lf 114852675792889672658419772)) (node (node (lf 11342651529) (lf 105563317338136) (lf 11342651529) (lf 11342651529)) (node (lf 16308936883) (lf 954863182198439990) (lf 16308936883) (lf 16308936883)) (node (lf 1810635) (lf 738665108900970504) (lf 1810635) (lf 1810635)) (lf 3309861)) (node (node (lf 47830836387863) (lf 9298023791147809767454) (lf 47830836387863) (lf 47830836387863)) (node (lf 101717107974297) (lf 7516979276) (lf 101717107974297) (lf 101717107974297)) (node (lf 15638241445) (lf 747687701318516772) (lf 15638241445) (lf 15638241445)) (lf 3440987)) (node (node (lf 221195) (lf 100067101294636) (lf 221195) (lf 221195)) (node (lf 4362543153) (lf 1130485978969063432) (lf 4362543153) (lf 4362543153)) (node (lf 140203773485231) (lf 9445795942803289505896) (lf 140203773485231) (lf 140203773485231)) (lf 89620801650718))) (node (node (node (lf 10000343173) (lf 92369178198040) (lf 10000343173) (lf 10000343173)) (node (lf 11745452171) (lf 1144009971320356910) (lf 11745452171) (lf 11745452171)) (node (lf 134704470204565) (lf 1153059505665212472) (lf 134704470204565) (lf 134704470204565)) (lf 9445881521099733975230)) (node (node (lf 1417357) (lf 1143997876692172824) (lf 1417357) (lf 1417357)) (node (lf 134702322573461) (lf 12214730806) (lf 134702322573461) (lf 134702322573461)) (node (lf 16980353237) (lf 8781713103371979554824) (lf 16980353237) (lf 16980353237)) (lf 3391797)) (node (node (lf 118209782161559) (lf 1144001175227203614) (lf 118209782161559) (lf 118209782161559)) (node (lf 1548467) (lf 786510) (lf 1548467) (lf 1548467)) (node (lf 6912794663) (lf 9445831934216913190948) (lf 6912794663) (lf 6912794663)) (lf 3342697)) (node (node (lf 999903581552427150) (lf 11543363628) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1630403) (lf 1130504670935449612) (lf 1630403) (lf 1630403)) (lf 70926084153393) (lf 864785697394393132))) (node (node (node (lf 2617434119) (lf 7084333434206809341976) (lf 2617434119) (lf 2617434119)) (node (lf 846771849111306380) (lf 98963563315252) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 122610110881943) (lf 1130531064315183192) (lf 122610110881943) (lf 122610110881943)) (lf 141304291885248)) (node (node (lf 9597722761) (lf 138548666662936) (lf 9597722761) (lf 9597722761)) (node (lf 65424633159703) (lf 7896161332227578953792) (lf 65424633159703) (lf 65424633159703)) (node (lf 139652943757470) (lf 9076861011850404134926) (lf 139652943757470) (lf 139652943757470)) (lf 3506497)) (node (node (lf 31337759301653) (lf 1144019869743693888) (lf 31337759301653) (lf 31337759301653)) (node (lf 12953559221) (lf 1135023662652325972) (lf 12953559221) (lf 12953559221)) (node (lf 197919610052710) (lf 1062958370958917680) (lf 197919610052710) (lf 197919610052710)) (lf 3441021)) (node (node (lf 10773348927598900822020) (lf 9372080991117006307372) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1035945575395639430) (lf 1130504671472320532) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 139104664330421) (lf 12215148598)))) (node (node (node (node (lf 155655) (lf 14362894422) (lf 155655) (lf 155655)) (node (lf 96218610196615) (lf 105564793733166) (lf 96218610196615) (lf 96218610196615)) (node (lf 12249124504285601153036) (lf 1130504672680280102) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 1112522164304265398)) (node (node (lf 11342520455) (lf 7084369463003828371480) (lf 11342520455) (lf 11342520455)) (node (lf 1071952929991475342) (lf 1135006070466281524) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 119311441764505) (lf 1153055653616320539) (lf 119311441764505) (lf 119311441764505)) (lf 3244301)) (node (node (lf 12147925139) (lf 810734800788160542) (lf 12147925139) (lf 12147925139)) (node (lf 1515577) (lf 117653516173388) (lf 1515577) (lf 1515577)) (node (lf 7315726437) (lf 8781478923887937257494) (lf 7315726437) (lf 7315726437)) (lf 3457359)) (node (node (lf 119307280507029) (lf 7895990184446622285868) (lf 119307280507029) (lf 119307280507029)) (node (lf 12953575607) (lf 16912449648) (lf 12953575607) (lf 12953575607)) (node (lf 138554371817700) (lf 9445795923012080205892) (lf 138554371817700) (lf 138554371817700)) (lf 878307490654584856))) (node (node (node (lf 7158066364012550996100) (lf 6346391613663047041048) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 128105521160357) (lf 9298113871936450363438) (lf 128105521160357) (lf 128105521160357)) (node (lf 64327135158341) (lf 138004547862576) (lf 64327135158341) (lf 64327135158341)) (lf 9445872513900345000124)) (node (node (lf 11476770955) (lf 954846689524023320) (lf 11476770955) (lf 11476770955)) (node (lf 1482805) (lf 1135007169977614390) (lf 1482805) (lf 1482805)) (node (lf 2056415) (lf 1062924286098276360) (lf 2056415) (lf 2056415)) (lf 3326247)) (node (node (lf 47832447049751) (lf 86868935409694) (lf 47832447049751) (lf 47832447049751)) (node (lf 106115288703145) (lf 917580) (lf 106115288703145) (lf 106115288703145)) (node (lf 16443547845) (lf 972867685371478052) (lf 16443547845) (lf 16443547845)) (lf 3375457)) (node (node (lf 14765162636) (lf 864785692898099244) (lf 14765162636) (lf 14765162636)) (node (lf 96718788228421268288241712) (lf 1130511267736879112) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 131407344877742) (lf 9445804952201567518828) (lf 131407344877742) (lf 131407344877742)) (lf 94569275613228))) (node (node (node (lf 13221601413) (lf 6641602569237720039448) (lf 13221601413) (lf 13221601413)) (node (lf 24741897609229) (lf 819754094670823476) (lf 24741897609229) (lf 24741897609229)) (node (lf 9003002017000365523092) (lf 1130533261996294212) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 70927023841393)) (node (node (lf 43433863536651) (lf 9371900836136794882072) (lf 43433863536651) (lf 43433863536651)) (node (lf 134702591025301) (lf 105559559340096) (lf 134702591025301) (lf 134702591025301)) (node (lf 6510338135) (lf 1062926485121531916) (lf 6510338135) (lf 6510338135)) (lf 3408183)) (node (node (lf 118208171532423) (lf 94569275064364) (lf 118208171532423) (lf 118208171532423)) (node (lf 1564843) (lf 138546787516494) (lf 1564843) (lf 1564843)) (node (lf 15638257831) (lf 1153012772662280230) (lf 15638257831) (lf 15638257831)) (lf 3408241)) (node (node (lf 6510092313) (lf 9371900847131911159852) (lf 6510092313) (lf 6510092313)) (node (lf 11953940565911115702338) (lf 1130531059214909452) (lf 11953940565911115702338) (lf 11953940565911115702338)) (lf 13577380161132188991536) (lf 107213927350316))) (node (node (node (lf 11208302727) (lf 7895990173451506008088) (lf 11208302727) (lf 11208302727)) (node (lf 1062952877763625100) (lf 963869282075787316) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 135804116164759) (lf 1130538760896692312) (lf 135804116164759) (lf 135804116164759)) (lf 17249042624)) (node (node (lf 9530605704) (lf 92369580720158) (lf 9530605704) (lf 9530605704)) (node (lf 93696104730989123407757334) (lf 9371900858127027437632) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1892581) (lf 1153002877057630228) (lf 1892581) (lf 1892581)) (lf 3195205)) (node (node (lf 31337759301641) (lf 139649252048972) (lf 31337759301641) (lf 31337759301641)) (node (lf 12685058221) (lf 9372081013107238862932) (lf 12685058221) (lf 12685058221)) (node (lf 128108541542568) (lf 1108004263508508720) (lf 128108541542568) (lf 128108541542568)) (lf 3359103)) (node (node (lf 125906229469349) (lf 98967723868206) (lf 125906229469349) (lf 125906229469349)) (node (lf 1908935) (lf 1130531059751780372) (lf 1908935) (lf 1908935)) (lf 1103514964915290292) (lf 105564055797824)))) (node (node (node (node (lf 1106053) (lf 1335408) (lf 1106053) (lf 1106053)) (node (lf 127004935774343) (lf 95663954690094) (lf 127004935774343) (lf 127004935774343)) (node (lf 52232104501263) (lf 1130531060959739942) (lf 52232104501263) (lf 52232104501263)) (lf 1024123)) (node (node (lf 10268778629) (lf 100065759117336) (lf 10268778629) (lf 10268778629)) (node (lf 62125695688749) (lf 9372080995515052818484) (lf 62125695688749) (lf 62125695688749)) (node (lf 761939) (lf 6789068426640514777096) (lf 761939) (lf 761939)) (lf 3326231)) (node (node (lf 14295441557) (lf 819742000042917918) (lf 14295441557) (lf 14295441557)) (node (lf 35737953542169) (lf 138546787237964) (lf 35737953542169) (lf 35737953542169)) (node (lf 7315693637) (lf 9002983967960930648086) (lf 7315693637) (lf 7315693637)) (lf 3424599)) (node (node (lf 828746454143238280) (lf 810742496161595436) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12819292335) (lf 137998641618964) (lf 12819292335) (lf 12819292335)) (node (lf 1135037413930598572) (lf 9003074076237361938520) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 13087473688))) (node (node (node (lf 2483101701) (lf 711652311524687896) (lf 2483101701) (lf 2483101701)) (node (lf 8560118005452542083208) (lf 9298122879135705120814) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 64327135043605) (lf 140754333728816) (lf 64327135043605) (lf 64327135043605)) (lf 70927023792239)) (node (node (lf 909820592747806859) (lf 1134990677303197720) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 64325255864357) (lf 116560447045686) (lf 64325255864357) (lf 64325255864357)) (node (lf 1126021967398977738) (lf 7969822176946659196936) (lf 1126021967398977738) (lf 1126021967398977738)) (lf 3506477)) (node (node (lf 87421443301523) (lf 10603839518) (lf 87421443301523) (lf 87421443301523)) (node (lf 864792845495992472) (lf 116555749425230) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 7449944167) (lf 1107975676205858852) (lf 7449944167) (lf 7449944167)) (lf 3514795)) (node (node (lf 1302559) (lf 963864884029259820) (lf 1302559) (lf 1302559)) (node (lf 1153027620231151800) (lf 1130533257969762312) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 62129856946281) (lf 9445831974898843418734) (lf 62129856946281) (lf 62129856946281)) (lf 11275206691))) (node (node (node (lf 1105927) (lf 7822194189957278826520) (lf 1105927) (lf 1105927)) (node (lf 59926403915789) (lf 864790089736650804) (lf 59926403915789) (lf 59926403915789)) (node (lf 65426915254295) (lf 1153059506470518852) (lf 65426915254295) (lf 65426915254295)) (lf 70927023743041)) (node (node (lf 9961593105864873598982) (lf 9298122867041077215256) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 6936804533563976614036) (lf 1144019866924712000) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6376054863) (lf 9076861010750892507148) (lf 6376054863) (lf 6376054863)) (lf 3309881)) (node (node (lf 7895918115861830975622) (lf 11678318638) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 2056363) (lf 963886876006727764) (lf 2056363) (lf 2056363)) (node (lf 16577781959) (lf 9076861025044543668262) (lf 16577781959) (lf 16577781959)) (lf 3252619)) (node (node (lf 303139) (lf 9371909854331165917228) (lf 303139) (lf 303139)) (node (lf 15369543813) (lf 1130494775464869902) (lf 15369543813) (lf 15369543813)) (lf 16577880275) (lf 95668451278894))) (node (node (node (lf 11208417415) (lf 9297942723055982067736) (lf 11208417415) (lf 11208417415)) (node (lf 61026184060943) (lf 1135006070466002996) (lf 61026184060943) (lf 61026184060943)) (node (lf 9076798002144061571222) (lf 1130538761970434152) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3293443)) (node (node (lf 12013707411) (lf 774706002426953758) (lf 12013707411) (lf 12013707411)) (node (lf 135802505339063) (lf 9298122889031309770816) (lf 135802505339063) (lf 135802505339063)) (node (lf 1876131) (lf 8707836061681529323540) (lf 1876131) (lf 1876131)) (lf 3342661)) (node (node (lf 3825410069) (lf 14228455508) (lf 3825410069) (lf 3825410069)) (node (lf 16980091053) (lf 14362214486) (lf 16980091053) (lf 16980091053)) (node (lf 15906726059) (lf 1153051255569743920) (lf 15906726059) (lf 15906726059)) (lf 3473791)) (node (node (lf 6641602578041397330052) (lf 7896026214343152943150) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1908933) (lf 1153059503249293332) (lf 1908933) (lf 1908933)) (lf 69826975260759) (lf 1135012670153392192)))) (node (node (node (node (lf 1138823) (lf 139648916504688) (lf 1138823) (lf 1138823)) (node (lf 8486285992611741450374) (lf 954858784151945262) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5839167571) (lf 1130538757541249062) (lf 5839167571) (lf 5839167571)) (lf 2056435)) (node (node (lf 10268778629) (lf 7822284261949826400280) (lf 10268778629) (lf 10268778629)) (node (lf 1369155862660497452) (lf 864791190456238134) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 778315) (lf 7305586267904576503816) (lf 778315) (lf 778315)) (lf 3211553)) (node (node (lf 14295670933) (lf 7896071241543333707806) (lf 14295670933) (lf 14295670933)) (node (lf 1405158271937331224) (lf 1144030862041055308) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 6778560549) (lf 9003074039953478221846) (lf 6778560549) (lf 6778560549)) (lf 3277145)) (node (node (lf 972878684850667656) (lf 9297969755648862617644) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 17114325167) (lf 138005084799003) (lf 17114325167) (lf 17114325167)) (node (lf 69826572574767) (lf 9445831962804215513176) (lf 69826572574767) (lf 69826572574767)) (lf 864780749256523806))) (node (node (node (lf 2483200005) (lf 864783497632940056) (lf 2483200005) (lf 2483200005)) (node (lf 3154485291) (lf 1135002771931267118) (lf 3154485291) (lf 3154485291)) (node (lf 121510599237781) (lf 1130531062167699512) (lf 121510599237781) (lf 121510599237781)) (lf 141304358953199)) (node (node (lf 11610988683) (lf 83569326800920) (lf 11610988683) (lf 11610988683)) (node (lf 93091568025198314593337364) (lf 100063075106870) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8389402717) (lf 9076680864566774104072) (lf 8389402717) (lf 8389402717)) (lf 3457327)) (node (node (lf 100615985504407) (lf 9371909846634584522782) (lf 100615985504407) (lf 100615985504407)) (node (lf 516147) (lf 14362001486) (lf 516147) (lf 516147)) (node (lf 7449927751) (lf 9445705833427346587684) (lf 7449927751) (lf 7449927751)) (lf 3178857)) (node (node (lf 104464276177038) (lf 1135001672419475500) (lf 104464276177038) (lf 104464276177038)) (node (lf 140750441906360) (lf 1153059502443986952) (lf 140750441906360) (lf 140750441906360)) (lf 62129856913457) (lf 1597608))) (node (node (node (lf 4764803079) (lf 94568200896536) (lf 4764803079) (lf 4764803079)) (node (lf 130303739125901) (lf 105565196386356) (lf 130303739125901) (lf 130303739125901)) (node (lf 65426780905495) (lf 1130534361642156102) (lf 65426780905495) (lf 65426780905495)) (lf 70926889394241)) (node (node (lf 11745222791) (lf 1143997876692320280) (lf 11745222791) (lf 11745222791)) (node (lf 1499191) (lf 105560633098304) (lf 1499191) (lf 1499191)) (node (lf 8523603999) (lf 1152999578522746894) (lf 8523603999) (lf 8523603999)) (lf 3522875)) (node (node (lf 7896026205551422750854) (lf 12215189558) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8389140541) (lf 116555749523540) (lf 8389140541) (lf 8389140541)) (node (lf 1908841) (lf 1071957873766367280) (lf 1908841) (lf 1908841)) (lf 3219847)) (node (node (lf 1400995) (lf 1144008871808598060) (lf 1400995) (lf 1400995)) (node (lf 12027736546106338197510) (lf 1130533258372415502) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 2007157) (lf 878307492533633076))) (node (node (node (lf 1122313) (lf 810731501045317656) (lf 1122313) (lf 1122313)) (node (lf 91277957943850287122169894) (lf 9371900851529957670964) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1777753) (lf 1108015258624950299) (lf 1777753) (lf 1777753)) (lf 3383707)) (node (node (lf 945853788350218387) (lf 9297933719155262193694) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 100617327796375) (lf 1135012667535917120) (lf 100617327796375) (lf 100617327796375)) (node (lf 1892515) (lf 738672805482364950) (lf 1892515) (lf 1892515)) (lf 3293511)) (node (node (lf 48932092846101) (lf 1376352) (lf 48932092846101) (lf 48932092846101)) (node (lf 4362592303) (lf 139652339056726) (lf 4362592303) (lf 4362592303)) (node (lf 68726792478797) (lf 1153056753127964720) (lf 68726792478797) (lf 68726792478797)) (lf 734173610880778264)) (node (node (lf 8412526040113556504708) (lf 9297978763947629002798) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1777801) (lf 1130511268676403222) (lf 1777801) (lf 1777801)) (lf 140204310421719) (lf 116561319460940))))) (node (node (node (node (node (lf 155653) (lf 14228676692) (lf 155653) (lf 155653)) (node (lf 10847144912192639614982) (lf 7896071250339426730030) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 128656485138570) (lf 1130534358420930582) (lf 128656485138570) (lf 128656485138570)) (lf 1144050111280365782)) (node (node (lf 145137145552902) (lf 98966247473176) (lf 145137145552902) (lf 145137145552902)) (node (lf 131403384938639) (lf 1135006070466150452) (lf 131403384938639) (lf 131403384938639)) (node (lf 1549287205854937112) (lf 1130538762373087342) (lf 1549287205854937112) (lf 1549287205854937112)) (lf 3293449)) (node (node (lf 10268876947) (lf 9371729702649489375262) (lf 10268876947) (lf 10268876947)) (node (lf 9076626847213796245654) (lf 138551351017536) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1990819) (lf 1098960780235505686) (lf 1990819) (lf 1990819)) (lf 3539277)) (node (node (lf 84628054252196339615170568) (lf 16912810108) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 4228243487) (lf 16912449632) (lf 4228243487) (lf 4228243487)) (node (lf 68726792233005) (lf 9445831945212029468728) (lf 68726792233005) (lf 68726792233005)) (lf 878296495538143256))) (node (node (node (lf 1597579) (lf 17047249022) (lf 1597579) (lf 1597579)) (node (lf 101716168335497) (lf 954858784957300782) (lf 101716168335497) (lf 101716168335497)) (node (lf 14430134419) (lf 138003205521456) (lf 14430134419) (lf 14430134419)) (lf 114852675792889672658288700)) (node (node (lf 1138699) (lf 9298023787849274884120) (lf 1138699) (lf 1138699)) (node (lf 12282388627) (lf 963870381587398710) (lf 12282388627) (lf 12282388627)) (node (lf 2056413) (lf 8781388844198808289288) (lf 2056413) (lf 2056413)) (lf 3162407)) (node (node (lf 47832447000599) (lf 954849988058906654) (lf 47832447000599) (lf 47832447000599)) (node (lf 106115288719529) (lf 786508) (lf 106115288719529) (lf 106115288719529)) (node (lf 16443613413) (lf 828752495148138532) (lf 16443613413) (lf 16443613413)) (lf 3473755)) (node (node (lf 12684796045) (lf 864785691555921964) (lf 12684796045) (lf 12684796045)) (node (lf 70922862534705) (lf 1130494775062216712) (lf 70922862534705) (lf 70922862534705)) (node (lf 140203773452463) (lf 9445831971600308535400) (lf 140203773452463) (lf 140203773452463)) (lf 10940039198))) (node (node (node (lf 11074084997) (lf 11275534360) (lf 11074084997) (lf 11074084997)) (node (lf 15772016811) (lf 138550143057966) (lf 15772016811) (lf 15772016811)) (node (lf 9003002018649834406084) (lf 1130512371275055172) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 9445881521099197104318)) (node (node (lf 11610988677) (lf 954846691403137048) (lf 11610988677) (lf 11610988677)) (node (lf 103916265447589) (lf 138550679928886) (lf 103916265447589) (lf 103916265447589)) (node (lf 1810645) (lf 9003074032256896827400) (lf 1810645) (lf 1810645)) (lf 3424565)) (node (node (lf 100615985488019) (lf 10604118046) (lf 100615985488019) (lf 100615985488019)) (node (lf 1548459) (lf 138546787385422) (lf 1548459) (lf 1548459)) (node (lf 16040927463) (lf 972868784883105830) (lf 16040927463) (lf 16040927463)) (lf 3309933)) (node (node (lf 4362330137) (lf 954857685445673004) (lf 4362330137) (lf 4362330137)) (node (lf 1663171) (lf 1130511268005314572) (lf 1663171) (lf 1663171)) (lf 13577380161132323242088) (lf 878307491996762156))) (node (node (node (lf 4764917767) (lf 783709903146827800) (lf 4764917767) (lf 4764917767)) (node (lf 1062952877763674276) (lf 12080218164) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 135804250415303) (lf 1130533263338471512) (lf 135804250415303) (lf 135804250415303)) (lf 141304291885248)) (node (node (lf 1171597) (lf 139648178307096) (lf 1171597) (lf 1171597)) (node (lf 93694038668630720082395158) (lf 954868680561950784) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12987084341976450695256) (lf 8707538824106122330132) (lf 12987084341976450695256) (lf 12987084341976450695256)) (lf 3522881)) (node (node (lf 1677910025) (lf 11275075660) (lf 1677910025) (lf 1677910025)) (node (lf 12953559213) (lf 1144030862041284692) (lf 12953559213) (lf 12953559213)) (node (lf 197919610052708) (lf 1153030364848504880) (lf 197919610052708) (lf 197919610052708)) (lf 3473789)) (node (node (lf 99517413531813) (lf 810743595673223214) (lf 99517413531813) (lf 99517413531813)) (node (lf 1630405) (lf 1130511268542185492) (lf 1630405) (lf 1630405)) (lf 1135041812513980628) (lf 13087719478)))) (node (node (node (node (lf 548871) (lf 1335392) (lf 548871) (lf 548871)) (node (lf 127005338443943) (lf 9298023799943902789678) (lf 127005338443943) (lf 127005338443943)) (node (lf 61028197556295) (lf 1130511269750145062) (lf 61028197556295) (lf 61028197556295)) (lf 1144050110474928310)) (node (node (lf 1122439) (lf 7896026202248525037592) (lf 1122439) (lf 1122439)) (node (lf 1071961176664260750) (lf 1144013269855240244) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14564384921) (lf 1153059509691744372) (lf 14564384921) (lf 14564384921)) (lf 3162383)) (node (node (lf 14295408787) (lf 98966650126366) (lf 14295408787) (lf 14295408787)) (node (lf 35737953558581) (lf 6443089996) (lf 35737953558581) (lf 35737953558581)) (node (lf 7852597349) (lf 9445561710542689075222) (lf 7852597349) (lf 7852597349)) (lf 3539279)) (node (node (lf 119309428007063) (lf 783720899605282860) (lf 119309428007063) (lf 119309428007063)) (node (lf 12953575599) (lf 17046683760) (lf 12953575599) (lf 12953575599)) (node (lf 1135037413930598572) (lf 9076861042636729712710) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 107212584878104))) (node (node (node (lf 1089541) (lf 6420178589958019465240) (lf 1089541) (lf 1089541)) (node (lf 128104447385737) (lf 9371900848231422787630) (lf 128104447385737) (lf 128104447385737)) (node (lf 51133264076869) (lf 138004682096688) (lf 51133264076869) (lf 51133264076869)) (lf 9445872513899808129212)) (node (node (lf 13624254603) (lf 963853888912982040) (lf 13624254603) (lf 13624254603)) (node (lf 31339638579237) (lf 963870381587415094) (lf 31339638579237) (lf 31339638579237)) (node (lf 1728715) (lf 1071931485487235080) (lf 1728715) (lf 1728715)) (lf 3375405)) (node (node (lf 84022336846697872777953286) (lf 10603823134) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 106115288703129) (lf 138546787516492) (lf 106115288703129) (lf 106115288703129)) (node (lf 16443547813) (lf 1044925280483147812) (lf 16443547813) (lf 16443547813)) (lf 3408225)) (node (node (lf 14765490324) (lf 864785693971841068) (lf 14765490324) (lf 14765490324)) (node (lf 141300197744825) (lf 1130512367248523272) (lf 141300197744825) (lf 141300197744825)) (node (lf 139654017663150) (lf 9076897092324469669996) (lf 139654017663150) (lf 139654017663150)) (lf 107213927809068))) (node (node (node (lf 11074183301) (lf 6715389545532692463640) (lf 11074183301) (lf 11074183301)) (node (lf 26941055082509) (lf 100067638165556) (lf 26941055082509) (lf 26941055082509)) (node (lf 1761367) (lf 1130534361507938372) (lf 1761367) (lf 1761367)) (lf 70927023841377)) (node (node (lf 43433863667727) (lf 963853889584152600) (lf 43433863667727) (lf 43433863667727)) (node (lf 103915996881045) (lf 105560633081920) (lf 103915996881045) (lf 103915996881045)) (node (lf 6510338127) (lf 8707836057283482812428) (lf 6510338127) (lf 6510338127)) (lf 3424567)) (node (node (lf 118209782210711) (lf 1144008874627416108) (lf 118209782210711) (lf 118209782210711)) (node (lf 2056383) (lf 16912449614) (lf 2056383) (lf 2056383)) (node (lf 16577847527) (lf 9445561719338782097446) (lf 16577847527) (lf 16577847527)) (lf 3457393)) (node (node (lf 158333969612824) (lf 963864884700430380) (lf 158333969612824) (lf 158333969612824)) (node (lf 11953940561512599404548) (lf 1130534357749841932) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 7986913395) (lf 11544059948))) (node (node (node (lf 10134610055) (lf 783709904489005080) (lf 10134610055) (lf 10134610055)) (node (lf 1433647) (lf 98962489589812) (lf 1433647) (lf 1433647)) (node (lf 135804116066455) (lf 1130533264412213352) (lf 135804116066455) (lf 135804116066455)) (lf 3187075)) (node (node (lf 1204243) (lf 11275583518) (lf 1204243) (lf 1204243)) (node (lf 101717107957911) (lf 963875879816708160) (lf 101717107957911) (lf 101717107957911)) (node (lf 1925349) (lf 7969822183543728963604) (lf 1925349) (lf 1925349)) (lf 3227973)) (node (node (lf 48929945346057) (lf 11275075662) (lf 48929945346057) (lf 48929945346057)) (node (lf 1548469) (lf 117655261151318) (lf 1548469) (lf 1548469)) (node (lf 7449976939) (lf 1153040260453302320) (lf 7449976939) (lf 7449976939)) (lf 3383707)) (node (node (lf 125905424130181) (lf 9371756733043346669614) (lf 125905424130181) (lf 125905424130181)) (node (lf 1630345) (lf 1130533258775068692) (lf 1630345) (lf 1630345)) (lf 9298262528114529304756) (lf 105564055928896)))) (node (node (node (node (lf 1138821) (lf 1597552) (lf 1138821) (lf 1138821)) (node (lf 100617059360903) (lf 95665028431918) (lf 100617059360903) (lf 100617059360903)) (node (lf 61028197523471) (lf 1130533259983028262) (lf 61028197523471) (lf 61028197523471)) (lf 1040507)) (node (node (lf 11342520453) (lf 9297978751853001097240) (lf 11342520453) (lf 11342520453)) (node (lf 62126769446959) (lf 864791189114060854) (lf 62126769446959) (lf 62126769446959)) (node (lf 761931) (lf 7969660047360073564168) (lf 761931) (lf 761931)) (lf 3424537)) (node (node (lf 117110136316053) (lf 100066161770526) (lf 117110136316053) (lf 117110136316053)) (node (lf 11511056563710617616408) (lf 116555749425228) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 7315693605) (lf 9076770944255903072278) (lf 7315693605) (lf 7315693605)) (lf 3490135)) (node (node (lf 972861642219094152) (lf 810742497369554988) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12819292319) (lf 137998775836694) (lf 12819292319) (lf 12819292319)) (node (lf 138554371768492) (lf 9076861052532334362712) (lf 138554371768492) (lf 138554371768492)) (lf 1135014318682636312))) (node (node (node (lf 4630585349) (lf 86871619387416) (lf 4630585349) (lf 4630585349)) (node (lf 1044936279962468488) (lf 9371909855430677545006) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 102762974726248130400632852) (lf 1130511270958104632) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 115457138711704186634747998)) (node (node (lf 1155085) (lf 1143997876692156440) (lf 1155085) (lf 1155085)) (node (lf 64324987297813) (lf 963870382258569270) (lf 64324987297813) (lf 64324987297813)) (node (lf 1810525) (lf 8781478916191355863048) (lf 1810525) (lf 1810525)) (lf 3522861)) (node (node (lf 100615582834835) (lf 116558836432926) (lf 100615582834835) (lf 100615582834835)) (node (lf 833265998702641304) (lf 14227767374) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 7986815079) (lf 1153011673150652452) (lf 7986815079) (lf 7986815079)) (lf 3539297)) (node (node (lf 2080563215) (lf 94564443062316) (lf 2080563215) (lf 2080563215)) (node (lf 1153027620231151800) (lf 1130534357481406472) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 70926084202605) (lf 11275624560))) (node (node (node (lf 1006706695) (lf 7895981166252251250712) (lf 1006706695) (lf 1006706695)) (node (lf 90673421238059478307651620) (lf 7822284277342989189172) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 65426781003847) (lf 1130522267014070342) (lf 65426781003847) (lf 65426781003847)) (lf 70927023611969)) (node (node (lf 10671480971) (lf 9371909843336049639448) (lf 10671480971) (lf 10671480971)) (node (lf 9002857885867424759972) (lf 954868679756595264) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8523604055) (lf 8707529813608332689422) (lf 8523604055) (lf 8523604055)) (lf 3359035)) (node (node (lf 7896026205551489900690) (lf 1135002774884286510) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1126004373065187498) (lf 117661971955796) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 16577781927) (lf 9445795906519405789222) (lf 16577781927) (lf 16577781927)) (lf 3277175)) (node (node (lf 319523) (lf 94565516967980) (lf 319523) (lf 319523)) (node (lf 1026937276495052932) (lf 1130511268139532302) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 16577880243) (lf 11678277678))) (node (node (node (lf 13355901063) (lf 9371729699350954491928) (lf 13355901063) (lf 13355901063)) (node (lf 25841409253391) (lf 1144013269854961716) (lf 25841409253391) (lf 25841409253391)) (node (lf 9076770979996205891734) (lf 1153059508886437992) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3449251)) (node (node (lf 14161191059) (lf 774706003769131038) (lf 14161191059) (lf 14161191059)) (node (lf 101717107859607) (lf 9371909865326282195008) (lf 101717107859607) (lf 101717107859607)) (node (lf 1925351) (lf 8707908119275567382548) (lf 1925351) (lf 1925351)) (lf 3162439)) (node (node (lf 5972893717) (lf 117659019247702) (lf 5972893717) (lf 5972893717)) (node (lf 2072765) (lf 1135024762163953750) (lf 2072765) (lf 2072765)) (node (lf 16040943819) (lf 1153052355081388080) (lf 16040943819) (lf 16040943819)) (lf 3506559)) (node (node (lf 8412526040113757855906) (lf 819750796135940142) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1613961) (lf 1130494776001740822) (lf 1613961) (lf 1613961)) (lf 65428660084791) (lf 1135014321366990912)))) (node (node (node (node (lf 1204359) (lf 139651063988336) (lf 1204359) (lf 1204359)) (node (lf 8486322021408760414342) (lf 963865983540903982) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14430150867) (lf 1153059504457252902) (lf 14430150867) (lf 14430150867)) (lf 2056427)) (node (node (lf 11342651529) (lf 7896071238244798824472) (lf 11342651529) (lf 11342651529)) (node (lf 3691421747) (lf 105565330604086) (lf 3691421747) (lf 3691421747)) (node (lf 104576584825608356753915930) (lf 8707538817509052563464) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3244321)) (node (node (lf 7822230218758660702340) (lf 864777996316704798) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1405158271937314840) (lf 117655261069388) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 15906709733) (lf 9076861016248450646038) (lf 15906709733) (lf 15906709733)) (lf 3342681)) (node (node (lf 972878684850651272) (lf 9371756731943835041836) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 17114325151) (lf 1130480481410842632) (lf 17114325151) (lf 17114325151)) (node (lf 62129856700463) (lf 9445840970003470270552) (lf 62129856700463) (lf 62129856700463)) (lf 878307491057238046))) (node (node (node (lf 4630683653) (lf 92369177903128) (lf 4630683653) (lf 4630683653)) (node (lf 11745468587) (lf 1144009971320225838) (lf 11745468587) (lf 11745468587)) (node (lf 119311307415701) (lf 1130534360702631992) (lf 119311307415701) (lf 119311307415701)) (lf 141304358887647)) (node (node (lf 11610988683) (lf 83570400542744) (lf 11610988683) (lf 11610988683)) (node (lf 101716973740197) (lf 12214599734) (lf 101716973740197) (lf 101716973740197)) (node (lf 6241820749) (lf 8707754990291166740488) (lf 6241820749) (lf 6241820749)) (lf 3506479)) (node (node (lf 118208171548823) (lf 86868935573534) (lf 118208171548823) (lf 118208171548823)) (node (lf 516123) (lf 1135024762163740750) (lf 516123) (lf 516123)) (node (lf 7449927719) (lf 9003074047650059616292) (lf 7449927719) (lf 7449927719)) (lf 3211625)) (node (node (lf 122056462221454) (lf 954857684640317484) (lf 122056462221454) (lf 122056462221454)) (node (lf 565315) (lf 1130484879725854732) (lf 565315) (lf 565315)) (lf 70926084186217) (lf 138551552704636))) (node (node (node (lf 1543626759) (lf 9297933715856727310360) (lf 1543626759) (lf 1543626759)) (node (lf 103915460010125) (lf 9298023803242437673012) (lf 103915460010125) (lf 103915460010125)) (node (lf 103367511432038939215151174) (lf 1130537660177088582) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 70926084087873)) (node (node (lf 11745353871) (lf 10201464856) (lf 11745353871) (lf 11745353871)) (node (lf 31339772698647) (lf 12885540928) (lf 31339772698647) (lf 31339772698647)) (node (lf 17114587351) (lf 8781623034677966864398) (lf 17114587351) (lf 17114587351)) (lf 3350935)) (node (node (lf 1253401) (lf 105564391342144) (lf 1253401) (lf 1253401)) (node (lf 4094074925) (lf 14227865684) (lf 4094074925) (lf 4094074925)) (node (lf 1621357445551800420) (lf 1098979471933243440) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3375485)) (node (node (lf 1466531) (lf 11543642156) (lf 1466531) (lf 1466531)) (node (lf 12027736550504384708614) (lf 1130534357884059662) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 68727329169461) (lf 12080930868))) (node (node (node (lf 1188963496369373188) (lf 7822230218754297856024) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 91277957943850287122169870) (lf 117659824472116) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 53332287348821) (lf 1108015258960576620) (lf 53332287348821) (lf 53332287348821)) (lf 3178761)) (node (node (lf 1220629) (lf 783713201681711134) (lf 1220629) (lf 1220629)) (node (lf 135801968418967) (lf 1144019866924875840) (lf 135801968418967) (lf 135801968418967)) (node (lf 1990891) (lf 8707601875600417259542) (lf 1990891) (lf 1990891)) (lf 3342663)) (node (node (lf 3825410057) (lf 138549740404832) (lf 3825410057) (lf 3825410057)) (node (lf 4362592287) (lf 9372081014206750490710) (lf 4362592287) (lf 4362592287)) (node (lf 68727060930661) (lf 9002983986652628320312) (lf 68727060930661) (lf 68727060930661)) (lf 878288798956634136)) (node (node (lf 1368103) (lf 9371765740242601426990) (lf 1368103) (lf 1368103)) (node (lf 1908873) (lf 1130512368188047382) (lf 1908873) (lf 1908873)) (lf 140204310421687) (lf 138551552344140))))) (node (node (node (node (node (lf 286725) (lf 1135023667417153620) (lf 286725) (lf 286725)) (node (lf 88859811120685952352403462) (lf 864786792409727022) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 59928551661581) (lf 1130538756467507222) (lf 59928551661581) (lf 59928551661581)) (lf 1144050111280365750)) (node (node (lf 145137145552900) (lf 9297969744653746339864) (lf 145137145552900) (lf 145137145552900)) (node (lf 855780147877691534) (lf 1144013269855109172) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1549291054346977304) (lf 1153059509289091182) (lf 1549291054346977304) (lf 1549291054346977304)) (lf 3326217)) (node (node (lf 99516071190675) (lf 7084360459103108497438) (lf 99516071190675) (lf 99516071190675)) (node (lf 9076653869361651826838) (lf 139650862661696) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8929278100447367282850) (lf 1153003976569258006) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3359055)) (node (node (lf 84122774184073) (lf 17047027838) (lf 84122774184073) (lf 84122774184073)) (node (lf 8523341871) (lf 17046683744) (lf 8523341871) (lf 8523341871)) (node (lf 110016382146554406048989228) (lf 9445840952411284226104) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 783709901133471768))) (node (node (node (lf 1335443) (lf 1144052854756982908) (lf 1335443) (lf 1335443)) (node (lf 128105521160359) (lf 954858786031042606) (lf 128105521160359) (lf 128105521160359)) (node (lf 1744981) (lf 138004279394352) (lf 1744981) (lf 1744981)) (lf 114852675792889672121417788)) (node (node (lf 1006739467) (lf 9371810764144247308312) (lf 1006739467) (lf 1006739467)) (node (lf 16308953267) (lf 100063074943030) (lf 16308953267) (lf 16308953267)) (node (lf 1827027) (lf 9076536749378697986056) (lf 1827027) (lf 1827027)) (lf 3211559)) (node (node (lf 47830836371475) (lf 963857187447865374) (lf 47830836371475) (lf 47830836371475)) (node (lf 106115288719513) (lf 138546787385420) (lf 106115288719513) (lf 106115288719513)) (node (lf 15906676933) (lf 882795691481890852) (lf 15906676933) (lf 15906676933)) (lf 3490139)) (node (node (lf 14832279693) (lf 864785691690139692) (lf 14832279693) (lf 14832279693)) (node (lf 8657575993) (lf 137997836484616) (lf 8657575993) (lf 8657575993)) (node (lf 139654017663206) (lf 9003083094431732973676) (lf 139654017663206) (lf 139654017663206)) (lf 13087522846))) (node (node (node (lf 10000375941) (lf 1144006674530418712) (lf 10000375941) (lf 10000375941)) (node (lf 8633859947400709554314) (lf 139649654702126) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8117540287063797563540) (lf 1130522266879852612) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 9408965512754617893054)) (node (node (lf 1171471) (lf 116558433779736) (lf 1171471) (lf 1171471)) (node (lf 101716973625493) (lf 954868679756578880) (lf 101716973625493) (lf 101716973625493)) (node (lf 2072797) (lf 9076861008551869251592) (lf 2072797) (lf 2072797)) (lf 3473717)) (node (node (lf 118208171532435) (lf 138549069316126) (lf 118208171532435) (lf 118208171532435)) (node (lf 2056381) (lf 139646433230926) (lf 2056381) (lf 2056381)) (node (lf 16577798375) (lf 1062940778772693030) (lf 16577798375) (lf 16577798375)) (lf 3285391)) (node (node (lf 6509813785) (lf 954857686519414828) (lf 6509813785) (lf 6509813785)) (node (lf 1728707) (lf 1130512367516958732) (lf 1728707) (lf 1728707)) (lf 13577380161132323242032) (lf 94568939356204))) (node (node (node (lf 4765048839) (lf 783709903281045528) (lf 4765048839) (lf 4765048839)) (node (lf 1062944631225090188) (lf 1135006070465986612) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 119311441649815) (lf 1130534362850115672) (lf 119311441649815) (lf 119311441649815)) (lf 141304291885248)) (node (node (lf 1171593) (lf 9372080980121890029592) (lf 1171593) (lf 1171593)) (node (lf 93696104730989123407855638) (lf 954868681635692608) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 843877) (lf 738671705970737172) (lf 843877) (lf 843877)) (lf 3547567)) (node (node (lf 3825410071) (lf 1376332) (lf 3825410071) (lf 3825410071)) (node (lf 1581245) (lf 138552693194836) (lf 1581245) (lf 1581245)) (node (lf 15638257833) (lf 1062968266563715120) (lf 15638257833) (lf 15638257833)) (lf 3506557)) (node (node (lf 95119098552453) (lf 810743596881182766) (lf 95119098552453) (lf 95119098552453)) (node (lf 15637995717) (lf 1130512368053829652) (lf 15637995717) (lf 15637995717)) (lf 1135041812513980596) (lf 107215269232704)))) (node (node (node (node (lf 155659) (lf 1597536) (lf 155659) (lf 155659)) (node (lf 100616656707719) (lf 9371810776238875213870) (lf 100616656707719) (lf 100616656707719)) (node (lf 43435743043599) (lf 1130512369261789222) (lf 43435743043599) (lf 43435743043599)) (lf 9372058511608756486326)) (node (node (lf 92919001325703) (lf 819738701508034584) (lf 92919001325703) (lf 92919001325703)) (node (lf 1071961176664227982) (lf 138550545711156) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14564368537) (lf 1153059509825962102) (lf 14564368537) (lf 14564368537)) (lf 3195157)) (node (node (lf 10268876933) (lf 7084369466302363254814) (lf 10268876933) (lf 10268876933)) (node (lf 31339772813337) (lf 7516831820) (lf 31339772813337) (lf 31339772813337)) (node (lf 7047258181) (lf 9445624760937472376854) (lf 7047258181) (lf 7047258181)) (lf 3424597)) (node (node (lf 101715094446217) (lf 95669054717996) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953575583) (lf 1144052852273938544) (lf 12953575583) (lf 12953575583)) (node (lf 130307833233580) (lf 9445795924111591833670) (lf 130307833233580) (lf 130307833233580)) (lf 89620398997528))) (node (node (node (lf 872488965) (lf 6641539518842936737816) (lf 872488965) (lf 872488965)) (node (lf 828755251310133384) (lf 963865985285799982) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 64327403610181) (lf 138005084799024) (lf 64327403610181) (lf 64327403610181)) (lf 9335178535360133824700)) (node (node (lf 11476787339) (lf 83570400526360) (lf 11476787339) (lf 11476787339)) (node (lf 64324987412517) (lf 12214452278) (lf 64324987412517) (lf 64324987412517)) (node (lf 2056403) (lf 1107960283043069960) (lf 2056403) (lf 2056403)) (lf 3391789)) (node (node (lf 84023517438318590189256710) (lf 1134993975838081054) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 101716973658265) (lf 16912449612) (lf 101716973658265) (lf 101716973658265)) (node (lf 15369543845) (lf 1062939679261065252) (lf 15369543845) (lf 15369543845)) (lf 3473761)) (node (node (lf 14765490316) (lf 105564659515436) (lf 14765490316) (lf 14765490316)) (node (lf 141300197728441) (lf 1130522262853320712) (lf 141300197728441) (lf 141300197728441)) (node (lf 139654017630382) (lf 9445831973799331790956) (lf 139654017630382) (lf 139654017630382)) (lf 107214062026798))) (node (node (node (lf 13221666949) (lf 7084324427007554584600) (lf 13221666949) (lf 13221666949)) (node (lf 59926672416805) (lf 9297978767246163886132) (lf 59926672416805) (lf 59926672416805)) (node (lf 65426915254343) (lf 1130537660042870852) (lf 65426915254343) (lf 65426915254343)) (lf 70927023841345)) (node (node (lf 9961448981879698046982) (lf 963853890657894424) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 134702859460773) (lf 12885524544) (lf 134702859460773) (lf 134702859460773)) (node (lf 8523620447) (lf 8707908114877520871436) (lf 8523620447) (lf 8523620447)) (lf 3178809)) (node (node (lf 118209782145159) (lf 95668786528302) (lf 118209782145159) (lf 118209782145159)) (node (lf 1466539) (lf 17046683726) (lf 1466539) (lf 1466539)) (node (lf 16040911047) (lf 8781623047872106397734) (lf 16040911047) (lf 16040911047)) (lf 3482023)) (node (node (lf 158336117096472) (lf 117659287601196) (lf 158336117096472) (lf 158336117096472)) (node (lf 11953940565910645915652) (lf 1130537656284774412) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 16577896691) (lf 1135001675037114412))) (node (node (node (lf 11208351879) (lf 783709905562746904) (lf 11208351879) (lf 11208351879)) (node (lf 26941189316623) (lf 98963563331636) (lf 26941189316623) (lf 26941189316623)) (node (lf 9076798002144061571270) (lf 1130534363923857512) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3195139)) (node (node (lf 1543675923) (lf 6641602572536254922782) (lf 1543675923) (lf 1543675923)) (node (lf 135802102669491) (lf 963875880890449984) (lf 135802102669491) (lf 135802102669491)) (node (lf 1990885) (lf 8707745989688981749780) (lf 1990885) (lf 1990885)) (lf 3260741)) (node (node (lf 48932092846103) (lf 1376334) (lf 48932092846103) (lf 48932092846103)) (node (lf 16980091061) (lf 14362083414) (lf 16980091061) (lf 16980091061)) (node (lf 16040960235) (lf 1099008059235991600) (lf 16040960235) (lf 16040960235)) (lf 3408255)) (node (node (lf 99517413499013) (lf 7084369475098456277038) (lf 99517413499013) (lf 99517413499013)) (node (lf 15638143175) (lf 1130534358286712852) (lf 15638143175) (lf 15638143175)) (lf 1135041811574325428) (lf 12886237248)))) (node (node (node (node (lf 1204357) (lf 138549404860528) (lf 1204357) (lf 1204357)) (node (lf 6715398561535624495238) (lf 11677564974) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12322920488879339946054) (lf 1130534359494672422) (lf 12322920488879339946054) (lf 12322920488879339946054)) (lf 2072827)) (node (node (lf 1122437) (lf 864774696439644184) (lf 1122437) (lf 1122437)) (node (lf 62126769446957) (lf 864791189248278582) (lf 62126769446957) (lf 62126769446957)) (node (lf 761883) (lf 8707529810309797806088) (lf 761883) (lf 761883)) (lf 3408159)) (node (node (lf 12147925125) (lf 864777994974527518) (lf 12147925125) (lf 12147925125)) (node (lf 1405158271937331252) (lf 14227767372) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 7852564549) (lf 8707908120375079010326) (lf 7852564549) (lf 7852564549)) (lf 3178841)) (node (node (lf 972878684850667668) (lf 810742498443296812) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 17114325175) (lf 137999849668635) (lf 17114325175) (lf 17114325175)) (node (lf 1957999) (lf 9445795934007196483672) (lf 1957999) (lf 1957999)) (lf 107213659291678))) (node (node (node (lf 2483134469) (lf 9371657641756916432920) (lf 2483134469) (lf 2483134469)) (node (lf 1044936279962452104) (lf 95665028595758) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 119311307530389) (lf 1130512370469748792) (lf 119311307530389) (lf 119311307530389)) (lf 115457138711704186634616894)) (node (node (lf 1206988890263601156) (lf 954846689524039704) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 93089501971846011145191444) (lf 117659958689846) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 6510321749) (lf 8707745983091911983112) (lf 6510321749) (lf 6510321749)) (lf 3359023)) (node (node (lf 118207768879251) (lf 963857188119035934) (lf 118207768879251) (lf 118207768879251)) (node (lf 864792845495894168) (lf 1144030862041055310) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 7047274567) (lf 9445561718239270469668) (lf 7047274567) (lf 7047274567)) (lf 3162467)) (node (node (lf 86441664369572064459407374) (lf 94565516804140) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 140750441922748) (lf 1130537656016338952) (lf 140750441922748) (lf 140750441922748)) (lf 62129856946225) (lf 13087604848))) (node (node (node (lf 1543577607) (lf 774702705234247704) (lf 1543577607) (lf 1543577607)) (node (lf 90673421238059478307651596) (lf 864790090944610356) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 47834326425623) (lf 1130531063107223622) (lf 47834326425623) (lf 47834326425623)) (lf 70926889525345)) (node (node (lf 11745222795) (lf 10201333784) (lf 11745222795) (lf 11745222795)) (node (lf 9002857885867424759956) (lf 963875879145553984) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8523604047) (lf 7969741115451901263886) (lf 8523604047) (lf 8523604047)) (lf 3391803)) (node (node (lf 7896026202252887867526) (lf 98967321411636) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4362575925) (lf 9298122900026426048596) (lf 4362575925) (lf 4362575925)) (node (lf 15503777959) (lf 1044936275599491120) (lf 15503777959) (lf 15503777959)) (lf 3449251)) (node (node (lf 1351843) (lf 11543511084) (lf 1351843) (lf 1351843)) (node (lf 1630279) (lf 1130512367651176462) (lf 1630279) (lf 1630279)) (lf 16309182643) (lf 13087653934))) (node (node (node (lf 13356032135) (lf 6715425574329711493144) (lf 13356032135) (lf 13356032135)) (node (lf 34637770711055) (lf 954862083492184116) (lf 34637770711055) (lf 34637770711055)) (node (lf 9076798002144061472918) (lf 1130534364192292972) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3482023)) (node (node (lf 12013723795) (lf 774706004842872862) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669479) (lf 105560633245760) (lf 135802102669479) (lf 135802102669479)) (node (lf 1990887) (lf 8781713109969049321492) (lf 1990887) (lf 1990887)) (lf 3211591)) (node (node (lf 31337759285257) (lf 14362673238) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564735) (lf 1144031961552912470) (lf 1564735) (lf 1564735)) (node (lf 16040943787) (lf 1108019656671526960) (lf 16040943787) (lf 16040943787)) (lf 3539327)) (node (node (lf 8412490009117514285188) (lf 819750797209681966) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15638143173) (lf 137998776008726) (lf 15638143173) (lf 15638143173)) (lf 69826975031351) (lf 1144019866924613667)))) (node (node (node (node (lf 1335431) (lf 16912769148) (lf 1335431) (lf 1335431)) (node (lf 8486322024707295297670) (lf 95663954706478) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16309199059) (lf 138001057775664) (lf 16309199059) (lf 16309199059)) (lf 2072701)) (node (node (lf 1253513) (lf 864774697781821464) (lf 1253513) (lf 1253513)) (node (lf 12282405043) (lf 9298023804341949300790) (lf 12282405043) (lf 12282405043)) (node (lf 1827037) (lf 8781325793804024987656) (lf 1827037) (lf 1827037)) (lf 3195173)) (node (node (lf 1237015) (lf 864777997390446622) (lf 1237015) (lf 1237015)) (node (lf 106115288719541) (lf 14362001484) (lf 106115288719541) (lf 106115288719541)) (node (lf 16443580645) (lf 9445795897723312766998) (lf 16443580645) (lf 16443580645)) (lf 3359067)) (node (node (lf 253979) (lf 819749695282135084) (lf 253979) (lf 253979)) (node (lf 1581121) (lf 1130481580922486792) (lf 1581121) (lf 1581121)) (node (lf 61030076637231) (lf 9003074085033454960744) (lf 61030076637231) (lf 61030076637231)) (lf 107212987531294))) (node (node (node (lf 4630814725) (lf 92369177919512) (lf 4630814725) (lf 4630814725)) (node (lf 11611234443) (lf 11677859886) (lf 11611234443) (lf 11611234443)) (node (lf 134704738771093) (lf 1130537659237564472) (lf 134704738771093) (lf 134704738771093)) (lf 141304358887615)) (node (node (lf 1155205) (lf 10201186328) (lf 1155205) (lf 1155205)) (node (lf 101716973740181) (lf 1135007169977778230) (lf 101716973740181) (lf 101716973740181)) (node (lf 8389369941) (lf 8707836055084459556872) (lf 8389369941) (lf 8389369941)) (lf 3522863)) (node (node (lf 100615582834823) (lf 10603986974) (lf 100615582834823) (lf 100615582834823)) (node (lf 94905178124558540946620442) (lf 1144031961552699470) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 7986798663) (lf 9076861023945032040484) (lf 7986798663) (lf 7986798663)) (lf 3260777)) (node (node (lf 122058542669974) (lf 963864884029276204) (lf 122058542669974) (lf 122058542669974)) (node (lf 581699) (lf 1130485979237498892) (lf 581699) (lf 581699)) (lf 62129722695729) (lf 139651064332414))) (node (node (node (lf 2617368583) (lf 9371720692151699734552) (lf 2617368583) (lf 2617368583)) (node (lf 130304812884133) (lf 98961281613876) (lf 130304812884133) (lf 130304812884133)) (node (lf 103367511432038939215151126) (lf 1130538759688732742) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 141304359002305)) (node (node (lf 96217938911367) (lf 1134990677303492632) (lf 96217938911367) (lf 96217938911367)) (node (lf 65424767508519) (lf 1135012667535769664) (lf 65424767508519) (lf 65424767508519)) (node (lf 14967038111) (lf 9076770939857856561166) (lf 14967038111) (lf 14967038111)) (lf 3375425)) (node (node (lf 1677910037) (lf 12886278208) (lf 1677910037) (lf 1677910037)) (node (lf 8389107765) (lf 1144030862041153620) (lf 8389107765) (lf 8389107765)) (node (lf 1621357445551800420) (lf 1153022668266995760) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3391869)) (node (node (lf 1351717) (lf 138550008840236) (lf 1351717) (lf 1351717)) (node (lf 15503909063) (lf 1130494775867523092) (lf 15503909063) (lf 15503909063)) (lf 13724936101522781798484) (lf 13087703092))) (node (node (node (lf 1188963496369373188) (lf 7896017195049270280216) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 131403384971431) (lf 9371909858729212428340) (lf 131403384971431) (lf 131403384971431)) (node (lf 48934106603545) (lf 1130538762238869612) (lf 48934106603545) (lf 48934106603545)) (lf 3211529)) (node (node (lf 46732801155093) (lf 783713203023888414) (lf 46732801155093) (lf 46732801155093)) (node (lf 135801968320663) (lf 12885819456) (lf 135801968320663) (lf 135801968320663)) (node (lf 1925315) (lf 7305658333195195957270) (lf 1925315) (lf 1925315)) (lf 3391821)) (node (node (lf 5972893705) (lf 1376368) (lf 5972893705) (lf 5972893705)) (node (lf 8523358271) (lf 917600) (lf 8523358271) (lf 8523358271)) (node (lf 68727060930637) (lf 9076861034940148318264) (lf 68727060930637) (lf 68727060930637)) (lf 92369177567256)) (node (node (lf 10846928735012479320070) (lf 864786791067549742) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1044953874094915720) (lf 1130522263792844822) (lf 1044953874094915720) (lf 1044953874094915720)) (lf 140204310323415) (lf 1597518))))) (node (node (node (node (node (lf 90119) (lf 117660831318102) (lf 90119) (lf 90119)) (node (lf 100617059377319) (lf 864786793483468846) (lf 100617059377319) (lf 100617059377319)) (node (lf 12249124504285601153092) (lf 137999849750566) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 1144050111280234678)) (node (node (lf 10268778631) (lf 9371756720948718764056) (lf 10268778631) (lf 10268778631)) (node (lf 1071961176664260774) (lf 12080513076) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14564384981) (lf 1130538762775740532) (lf 14564384981) (lf 14564384981)) (lf 3195149)) (node (node (lf 117108257235091) (lf 810734799445983262) (lf 117108257235091) (lf 117108257235091)) (node (lf 9076653868811560468630) (lf 9372081002112122585152) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1876069) (lf 8707691947592964833302) (lf 1876069) (lf 1876069)) (lf 3408207)) (node (node (lf 101715094462613) (lf 1144052855092527228) (lf 101715094462613) (lf 101715094462613)) (node (lf 8523341855) (lf 1144052852273938528) (lf 8523341855) (lf 8523341855)) (node (lf 139104127590573) (lf 9076861041537218084932) (lf 139104127590573) (lf 139104127590573)) (lf 864780748853870616))) (node (node (node (lf 1597587) (lf 756691609017630744) (lf 1597587) (lf 1597587)) (node (lf 128104447402121) (lf 116559910174766) (lf 128104447402121) (lf 128104447402121)) (node (lf 48933972369477) (lf 129750627352624) (lf 48933972369477) (lf 48933972369477)) (lf 141304224719085)) (node (node (lf 9597722763) (lf 83568118824984) (lf 9597722763) (lf 9597722763)) (node (lf 8929043885775664726162) (lf 12214435894) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1827019) (lf 7305658325498614562824) (lf 1827019) (lf 1827019)) (lf 3309863)) (node (node (lf 47832446984211) (lf 86867861667870) (lf 47832446984211) (lf 47832446984211)) (node (lf 101717107875993) (lf 139646433230924) (lf 101717107875993) (lf 101717107875993)) (node (lf 15906676901) (lf 891802890870849572) (lf 15906676901) (lf 15906676901)) (lf 3318163)) (node (node (lf 12617678988) (lf 7896071249239915102252) (lf 12617678988) (lf 12617678988)) (node (lf 8657575985) (lf 1130504670667014152) (lf 8657575985) (lf 8657575985)) (node (lf 1144045712696983726) (lf 9076870070726705397868) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 1135014319085289502))) (node (node (node (lf 11074117765) (lf 6420241640352802766872) (lf 11074117765) (lf 11074117765)) (node (lf 1417261) (lf 9372080992216517935150) (lf 1417261) (lf 1417261)) (node (lf 9003002018649834406036) (lf 1130531062973005892) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 2105473)) (node (node (lf 43432789794827) (lf 9298113859841822457880) (lf 43432789794827) (lf 43432789794827)) (node (lf 134702591025317) (lf 963875879145537600) (lf 134702591025317) (lf 134702591025317)) (node (lf 1826911) (lf 9445795890026731372552) (lf 1826911) (lf 1826911)) (lf 3359031)) (node (node (lf 100615985488007) (lf 139648580960286) (lf 100615985488007) (lf 100615985488007)) (node (lf 1564851) (lf 917582) (lf 1564851) (lf 1564851)) (node (lf 15638257863) (lf 1098969576328527910) (lf 15638257863) (lf 15638257863)) (lf 3375473)) (node (node (lf 6510092319) (lf 116559775957036) (lf 6510092319) (lf 6510092319)) (node (lf 1613893) (lf 1130522263121756172) (lf 1613893) (lf 1613893)) (lf 13577380161132323209264) (lf 94568939651116))) (node (node (node (lf 10134560903) (lf 7822203197156533583896) (lf 10134560903) (lf 10134560903)) (node (lf 1062952877763674252) (lf 1144013269854945332) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 135804250415255) (lf 1130537661385048152) (lf 135804250415255) (lf 135804250415255)) (lf 17249059008)) (node (node (lf 1155209) (lf 92369580556318) (lf 1155209) (lf 1155209)) (node (lf 93696104703966975552176150) (lf 116561118134336) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 106994141370981130044981282) (lf 1062930883168043028) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3178821)) (node (node (lf 5972893719) (lf 138549740404812) (lf 5972893719) (lf 5972893719)) (node (lf 16980123837) (lf 139652204838996) (lf 16980123837) (lf 16980123837)) (node (lf 15638241449) (lf 1071975465952673840) (lf 15638241449) (lf 15638241449)) (lf 3539325)) (node (node (lf 125905692598437) (lf 810743597954924590) (lf 125905692598437) (lf 125905692598437)) (node (lf 1777863) (lf 1130522263658627092) (lf 1777863) (lf 1777863)) (lf 1135041812513849524) (lf 954870336271843392)))) (node (node (node (node (lf 77978150488493595035746308) (lf 917539) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005875314855) (lf 963865983540887598) (lf 127005875314855) (lf 127005875314855)) (node (lf 61029271330887) (lf 1130522264866586662) (lf 61029271330887) (lf 61029271330887)) (lf 2056315)) (node (node (lf 10268778631) (lf 819738702581776408) (lf 10268778631) (lf 10268778631)) (node (lf 35737416622125) (lf 139650057355316) (lf 35737416622125) (lf 35737416622125)) (node (lf 119311374647448) (lf 8707502788712033533960) (lf 119311374647448) (lf 119311374647448)) (lf 3162391)) (node (node (lf 12147957909) (lf 819741998700740638) (lf 12147957909) (lf 12147957909)) (node (lf 35737953558553) (lf 639052) (lf 35737953558553) (lf 35737953558553)) (node (lf 7047258149) (lf 8707836062781040951318) (lf 7047258149) (lf 7047258149)) (lf 3359063)) (node (node (lf 119309428007061) (lf 9371729710346070769708) (lf 119309428007061) (lf 119309428007061)) (node (lf 17114341567) (lf 139654889193596) (lf 17114341567) (lf 17114341567)) (node (lf 138554371817644) (lf 9076843038133824847960) (lf 138554371817644) (lf 138554371817644)) (lf 10939990040))) (node (node (node (lf 1409359877) (lf 711652310450946072) (lf 1409359877) (lf 1409359877)) (node (lf 1044928033423917192) (lf 117659421818926) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 48933972254741) (lf 138005219033136) (lf 48933972254741) (lf 48933972254741)) (lf 2089087)) (node (node (lf 13624270987) (lf 10201169944) (lf 13624270987) (lf 13624270987)) (node (lf 31339638464533) (lf 1144014369366589494) (lf 31339638464533) (lf 31339638464533)) (node (lf 2056395) (lf 1152996279987863560) (lf 2056395) (lf 2056395)) (lf 3457325)) (node (node (lf 84023517546404981246148614) (lf 86867861684254) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 106115288604825) (lf 17046683724) (lf 106115288604825) (lf 106115288604825)) (node (lf 1892455) (lf 1098968476816900132) (lf 1892455) (lf 1892455)) (lf 3490145)) (node (node (lf 120958896734348) (lf 9371810775139363586092) (lf 120958896734348) (lf 120958896734348)) (node (lf 106115624304824) (lf 1130531058946473992) (lf 106115624304824) (lf 106115624304824)) (node (lf 1144045712696983726) (lf 9445840980998586548332) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 13087604812))) (node (node (node (lf 13221798021) (lf 774702704026288152) (lf 13221798021) (lf 13221798021)) (node (lf 59926672416781) (lf 864790089602433076) (lf 59926672416781) (lf 59926672416781)) (node (lf 48934106488855) (lf 1130538759554515012) (lf 48934106488855) (lf 48934106488855)) (lf 70927023743073)) (node (node (lf 9961593105864873598986) (lf 117657945423896) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 134702322458773) (lf 1135012667535753280) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510338079) (lf 8781713105571002810380) (lf 6510338079) (lf 6510338079)) (lf 3277113)) (node (node (lf 6715326495144419672198) (lf 95668786692142) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 2056371) (lf 1144052852273938510) (lf 2056371) (lf 2056371)) (node (lf 16040911015) (lf 9003074048749571244070) (lf 16040911015) (lf 16040911015)) (lf 3195253)) (node (node (lf 158336117375000) (lf 9298122878036193493036) (lf 158336117375000) (lf 158336117375000)) (node (lf 14295801989) (lf 1130538755796418572) (lf 14295801989) (lf 14295801989)) (lf 16443662515) (lf 864786796906020910))) (node (node (node (lf 13355835527) (lf 95667712540696) (lf 13355835527) (lf 13355835527)) (node (lf 61026184060967) (lf 12080234548) (lf 61026184060967) (lf 61026184060967)) (node (lf 8191327264458147414166) (lf 1130537662458789992) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3219847)) (node (node (lf 10134659219) (lf 7084324430306089467934) (lf 10134659219) (lf 10134659219)) (node (lf 105015777091751) (lf 117660629778496) (lf 105015777091751) (lf 105015777091751)) (node (lf 1876163) (lf 8707754996888236507156) (lf 1876163) (lf 1876163)) (lf 3293509)) (node (node (lf 1677893641) (lf 116559507750996) (lf 1677893641) (lf 1677893641)) (node (lf 1548461) (lf 1135024762163822678) (lf 1548461) (lf 1548461)) (node (lf 15906726091) (lf 1108015258624950320) (lf 15906726091) (lf 15906726091)) (lf 3441023)) (node (node (lf 125906229502117) (lf 7822239238048180518958) (lf 125906229502117) (lf 125906229502117)) (node (lf 1777861) (lf 1130538756333289492) (lf 1777861) (lf 1777861)) (lf 2023543) (lf 13087801408)))) (node (node (node (node (lf 1597573) (lf 138551552344176) (lf 1597573) (lf 1597573)) (node (lf 8486322024707362447522) (lf 1135002771931103278) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12322920488879339945998) (lf 1130537658029604902) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 2089211)) (node (node (lf 92919001325701) (lf 864774696573861912) (lf 92919001325701) (lf 92919001325701)) (node (lf 1369129474381430828) (lf 7896071254737473241142) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 778323) (lf 6124994647185017716744) (lf 778323) (lf 778323)) (lf 3178785)) (node (node (lf 14295408773) (lf 864777995108745246) (lf 14295408773) (lf 14295408773)) (node (lf 1405154423445291032) (lf 1135023662652096588) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 7852564517) (lf 8781713111068560949270) (lf 7852564517) (lf 7852564517)) (lf 3211609)) (node (node (lf 7969822186296669536392) (lf 98967589650476) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12819226783) (lf 138003205521435) (lf 12819226783) (lf 12819226783)) (node (lf 69826572574799) (lf 9445804941206451241048) (lf 69826572574799) (lf 69826572574799)) (lf 878296495940796446))) (node (node (node (lf 4630618117) (lf 783718704340123672) (lf 4630618117) (lf 4630618117)) (node (lf 1400875) (lf 11677728814) (lf 1400875) (lf 1400875)) (node (lf 134704470319301) (lf 1130522266074546232) (lf 134704470319301) (lf 134704470319301)) (lf 115457138711704186097745982)) (node (node (lf 1155211) (lf 963853888912998424) (lf 1155211) (lf 1155211)) (node (lf 93091568025198314593337380) (lf 9371909859828724056118) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6510321741) (lf 8781532959386884407304) (lf 6510321741) (lf 6510321741)) (lf 3408175)) (node (node (lf 87421443301511) (lf 117658348077086) (lf 87421443301511) (lf 87421443301511)) (node (lf 499739) (lf 117655261069390) (lf 499739) (lf 499739)) (node (lf 7047274535) (lf 8707836070477622345764) (lf 7047274535) (lf 7047274535)) (lf 3195235)) (node (node (lf 105014031999119) (lf 11543347244) (lf 105014031999119) (lf 105014031999119)) (node (lf 140750441922744) (lf 1130538755527983112) (lf 140750441922744) (lf 140750441922744)) (lf 70926084202601) (lf 1376419))) (node (node (node (lf 2617319431) (lf 774702706307989528) (lf 2617319431) (lf 2617319431)) (node (lf 130303739125925) (lf 864790092018352180) (lf 130303739125925) (lf 130303739125925)) (node (lf 52232641372183) (lf 1130533262130511942) (lf 52232641372183) (lf 52232641372183)) (lf 70926889525313)) (node (node (lf 10671480967) (lf 1134990677303361560) (lf 10671480967) (lf 10671480967)) (node (lf 9002857884217955877012) (lf 105559559356480) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6375989279) (lf 972855590743572494) (lf 6375989279) (lf 6375989279)) (lf 3506491)) (node (node (lf 7896026205551489900678) (lf 12080971828) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 4362575917) (lf 9371909876321398472788) (lf 4362575917) (lf 4362575917)) (node (lf 9076870068535266164902) (lf 1062950674377408560) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3187075)) (node (node (lf 1368227) (lf 1135001672419639340) (lf 1368227) (lf 1368227)) (node (lf 12027736550504854511682) (lf 1130531059349127182) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 9224480056519836713138) (lf 1144021519413788718))) (node (node (node (lf 7305658333200028598407) (lf 7084360455804573614104) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 61026049777679) (lf 116560312827956) (lf 61026049777679) (lf 61026049777679)) (node (lf 9076798001593970114710) (lf 1130537662727225452) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3547567)) (node (node (lf 14161207443) (lf 94568603549726) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669463) (lf 12885688384) (lf 135802102669463) (lf 135802102669463)) (node (lf 1892547) (lf 9076861015148939018260) (lf 1892547) (lf 1892547)) (lf 3260743)) (node (node (lf 48929945329673) (lf 11275206752) (lf 48929945329673) (lf 48929945329673)) (node (lf 4362592311) (lf 138552827412566) (lf 4362592311) (lf 4362592311)) (node (lf 1941613) (lf 1153055653616320560) (lf 1941613) (lf 1941613)) (lf 13087146019)) (node (node (lf 8412526037914533249156) (lf 100067235512366) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1908953) (lf 1130504671606538262) (lf 1908953) (lf 1908953)) (lf 13798700558169410289718) (lf 1144019869408149568)))) (node (node (node (node (lf 1597575) (lf 16913031292) (lf 1597575) (lf 1597575)) (node (lf 101716168335525) (lf 11677581358) (lf 101716168335525) (lf 101716168335525)) (node (lf 14295916691) (lf 138001863180336) (lf 14295916691) (lf 14295916691)) (lf 114852675792889672658419804)) (node (node (lf 1384585) (lf 864774698855563288) (lf 1384585) (lf 1384585)) (node (lf 12148170899) (lf 9371810780636921724982) (lf 12148170899) (lf 12148170899)) (node (lf 1810643) (lf 9445408580458776805384) (lf 1810643) (lf 1810643)) (lf 3227941)) (node (node (lf 30238650343447) (lf 105563719991326) (lf 30238650343447) (lf 30238650343447)) (node (lf 101717107974313) (lf 1135024762163740748) (lf 101717107974313) (lf 101717107974313)) (node (lf 15638241477) (lf 9445804904922567524374) (lf 15638241477) (lf 15638241477)) (lf 3391835)) (node (node (lf 221203) (lf 819749696624312364) (lf 221203) (lf 221203)) (node (lf 4362575929) (lf 1130484879457419272) (lf 4362575929) (lf 4362575929)) (node (lf 69826438094895) (lf 9076861061328427384936) (lf 69826438094895) (lf 69826438094895)) (lf 107212987547678))) (node (node (node (lf 9463472261) (lf 92369178066968) (lf 9463472261) (lf 9463472261)) (node (lf 15772000427) (lf 1135002771931398190) (lf 15772000427) (lf 15772000427)) (node (lf 134705007206597) (lf 1130538758749208632) (lf 134705007206597) (lf 134705007206597)) (lf 9445881521099734106302)) (node (node (lf 11610988677) (lf 1134990677303214104) (lf 11610988677) (lf 11610988677)) (node (lf 134702322573477) (lf 1144014369366736950) (lf 134702322573477) (lf 134702322573477)) (node (lf 8389369933) (lf 8707908112678497615880) (lf 8389369933) (lf 8389369933)) (lf 3244337)) (node (node (lf 118207768879239) (lf 1134993975838244894) (lf 118207768879239) (lf 118207768879239)) (node (lf 1564861) (lf 7516979278) (lf 1564861) (lf 1564861)) (node (lf 7986798631) (lf 9445795905419894161444) (lf 7986798631) (lf 7986798631)) (lf 3309929)) (node (node (lf 122058542669966) (lf 94564443078700) (lf 122058542669966) (lf 122058542669966)) (node (lf 1614019) (lf 1130494775330652172) (lf 1614019) (lf 1614019)) (lf 70926084186161) (lf 783720904101576748))) (node (node (node (lf 4764852231) (lf 6715398552731947221016) (lf 4764852231) (lf 4764852231)) (node (lf 130303739076749) (lf 98962489573428) (lf 130303739076749) (lf 130303739076749)) (node (lf 119311441748119) (lf 1153059506604736582) (lf 119311441748119) (lf 119311441748119)) (lf 17249059068)) (node (node (lf 783713206178758790) (lf 1143997876692451352) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 65424767508503) (lf 1144019866924728384) (lf 65424767508503) (lf 65424767508503)) (node (lf 17114587295) (lf 9003074035555431710734) (lf 17114587295) (lf 17114587295)) (lf 3408193)) (node (node (lf 13745439023113) (lf 1135012670488936512) (lf 13745439023113) (lf 13745439023113)) (node (lf 8389107757) (lf 14227996756) (lf 8389107757) (lf 8389107757)) (node (lf 197919140266084) (lf 1153029265336860720) (lf 197919140266084) (lf 197919140266084)) (lf 3416479)) (node (node (lf 10773348923200854310916) (lf 139649520484396) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14430036103) (lf 137998641790996) (lf 14430036103) (lf 14430036103)) (lf 13724904574675183108148) (lf 963877534855512118))) (node (node (node (lf 145136138895364) (lf 810731502253277208) (lf 145136138895364) (lf 145136138895364)) (node (lf 131403384971407) (lf 98963563479092) (lf 131403384971407) (lf 131403384971407)) (node (lf 53332287348761) (lf 1153059509154873452) (lf 53332287348761) (lf 53332287348761)) (lf 3227913)) (node (node (lf 10182836929063844724740) (lf 783713204097630238) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 7010591510958326464662) (lf 1135012667536048192) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1925283) (lf 8707610882799672016918) (lf 1925283) (lf 1925283)) (lf 3457357)) (node (node (lf 5973155865) (lf 138549740404848) (lf 5973155865) (lf 5973155865)) (node (lf 4228309039) (lf 138546787516512) (lf 4228309039) (lf 4228309039)) (node (lf 68727060930605) (lf 9445795916415010439224) (lf 68727060930605) (lf 68727060930605)) (lf 92369177829400)) (node (node (lf 10847144912193109418018) (lf 864786791201767470) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 5302231115) (lf 1130531059885998102) (lf 5302231115) (lf 5302231115)) (lf 140204310192311) (lf 139651063988302))))))
set_option maxRecDepth 524288 in
private def p24001 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xcf276ac1d31da93bee2278efa9e0b14e420983d89e0713ec2d44efb877a150477d8f0185b63b5a77fc38f1b791c5637987570e2a120a77ec1d71c153bb60328eec8d231a4436d871a9df73b241ed4ef9898606a277bc5691deb13ac2d44ef38a8a15a2255c4ab094e11b2347c7570d1d3bc616d82029ddf10f42f44eed9da63b24745c1d31d1516162b585849dd7112c3034ee9877a0b8475e8ed71d933b2437c46e98eb21ba423a4ee780b23b4a39bc17d0105139e3ac873709cd086e0eb821a9dcb074c02b8e8b8a7e3a2a042c56d0b19020e041800101093b8e1dd803307993b862b685a89c6f061c71b4edf87420c6276ec24306a539ee73d86e89db700cc23a4ed983a614fc17082029daf074c2a082029c9715247254ed584da0802769c3bd0a7a11341ed4ed187363b3e26f81bc9d9b1cfc2af4ecb9c1a1bd2764c7270d4d1186284855e88bf118422f84b09d8f157c73087389d8b09bc10044758776145421683cc88e711cc25284749d87106c2384ec1885e0f3275fc2e11d553af629e845907b53aee75480591d731cfc75bc081060b1c9c341430386060d1c182412d80b606cc0964e5d83a23972755c1d31d553ad61c78de29d670054008814e9d6300440a84eaf83a60804756ce7f01013aae29b80610405382e03a8e0a8bdb0444261844682af128c24e83950c81054e0ab801b02a5179e0ea804703e1164e2f684ed0bcd163e2c984eb0b1d1b963b186af8e9a1aba359c6e50d653aa629a855e9d4f08e413d45cd8a5a07e2178c5cd0bc90bb617882ed06a508761c9839704393a961c882fe9d2b03bc0a84dc584f6184c6e247418db61d02356ce950d593a8e1c68dbd037a3a86077811a9d3f03bc05380288c17185c30a86628c0f181c27a860a9d3b0a6c734c33d1cd21d6a74ac75f0ed903de07b84b08217042c74a4e9b8aa6087274cc38b1c3d1b663ba86cb867a1b9436c42e585ca1dbc3aa86ca9d2f0efc29483d3098611040d54e95898606aa749c6050c060bf42374e9185ee11ba20ec41d0bad3a3e37a874f8eb21d3a746c1d9047a00a2739c0591ce53a2e16e82029d130e2c1d74e878a820f661de83d89d0b0ef403283da9d070a741a94e8183ae153c2824e7f8b5a19ea73ec07f0d3b1a7473dc7590cf91afe3a886be9cf3157473bc2011ceb16b439c4e73877a0f64738c07f1cdf1bcc3ab867a9cdb08ec142470d8eaa1c326dfc6111b7d174628286190ba212c2735c5430ad139a63b586d29ccf0de41d44e6586b2188230fc4b90c3d0f2e1dd83ca9cc70ef41eb4e618eae1bca0efc1d103bd188630886208c3f184430f4e5f8b5208ec1a94e5d855e143c01c81e08d9b14342af4317862e1a8c3ab86cc9cb717843144e5989be0e6c321473587261cd272bc61709b617fc3204e5586be160c31246e18e5e1cc43704e53897e15f46df4e51871e190a337c649170918ae3158afb15ea192457c462b8c562e043268b7e8c57194432b8b8687731854314862b0b9a148c28243b787720cfc1db466d801e19bc3364e4f8ae6100a1f0c07307c1393633c87288d271d5434943e1878211ac2a883e09c97075c1798225043539262dc8e478a621582722c50f03bd211641b859f1089390e1ca863e9c8310f42474dc78a3a15a2005c00b0002371a71fc2a506a538f6026811a9c770134220811a9c731d5c39c4e3781de0552322c6170c891c5e3a286ce859b0efc0ea804f00510afe15f82cd06a5040611d82608013002400081008d1b1d6434646ef8e4e1bba080c1010e2e120a71ac7590d3938ce2e686089c6303c41a94e2f81de38b602582cf0235371e286855f1bfa0f3238cc7450e311c266e387089c571c143ad4e298c2e08742a785530c89389e2a9821a9c4b075c10e4e2381de053a710c36f1b6d045e08b810b0051387e11d828a9b6f130c6db4e1d87820f8270dc32f1bcd38661e0855507c1385e0eb8555043938561b283b48d131d443444e1386ce0ed2382c76b0e0938462e685e28e2f1c5c3464e0f8c2a18aa706c7590dd1382e2aa821a8e1f1dac38746758cea1c22704c75f0d591c4e39887129c0f19745c446738ce61c42702c3650359380e37787270d4138061b18dde8e2f1d6438b4dfb898a37ea31fc6170c7d37fe00580010a1a0f2c2af8dfd8dd21d6439d4dfb86e606b26fcc56d0b1537de3b485c49beb1b0c3aa87609be708ec1434df189ea13ec2d24def89d213ac2d24ded8a9618123b4c7690ed61d1a3a5c6750e9537ae33c875a9bd3184c26a85970c65379e1b183ae9bcb0cbc1d74de3865636ea6f0c1d903b60d4a6efc23b04cd37766e783a89bb7078c1b4826081ef03dc0de46c18ebe1b026ecc3c3078a12c26ebc41908b937562bf82549ba70a746e8c23b06d20d4a6e7c75d0dbd37361b5810f0355372e0d681a906d6046a6e4c11303351cd609c81bc8b5b1d5c35145ab8b5613cc2d646e38eea0ea433bc6770dc51af633b86bc8cd719ac39a84e69b8b371431b4dc78e9a1dc26e2c7710d731d3435c4dc387320e2c33046b58ed61ad26e0c0ef005136fe2e286250e921d763af875c8cf31dac3b444938ed21dc433c86750eb61c243128493082d36f61948dbb86c20eba36ec7690ed61b726dcc4fb09d60dcc26281ab1b6e18b408785e89b6f04440d54db589f613cc0de813b027218226d9c0a10335) (q (ReplayFast.packedGroup 6 0x361c28585cd059e36aa7c0cf791b16029466280331eff0f8c6c34f799b4e103c6cf8531014a331402c8f7f07b239cc37c802b0e7e3de27bfc4131efb038c6704f7b8b7235ba7b9c50d1ee53de62078d9f014a33140188033005e34f46c38cf70a5a0f4c7bbc4411e1636aa207c40f1eeb0fc46c34f55809e3d52207cda707d2362c29c80a5198a01646b78c7918f600cc739807f0816103c33e867b1c1a38d42d68e611d8a0f6c6a88f711a7a146401a8f73879a0f2c25d841908121bfc38e4f718a92088429085689eab08847aa4ec58a763b127b7c0a5198a00ac018802f1a7a33dc7b6c2290a423dae16281f69ecf0ac47b34f69814a01fc6624f678a2e07827b2c3e91b153d8e03f8f619cfe08027afc0a5198a05dc1f68d929e3f3c7c6d54f5d814a33140b4815f1afa0b1467b4f5b8aaa08627acc0a502c63312783c5490ad100d601a824b03bd3a2e03082db1e3502961fc80a489371c3424d46eb8a5607da052c3eb01491a7e24e8470819b04d407c40b5871636f2052cd8b019a34f40218d93013e02741f98d8701ca039c1fd8ce119a2367c01b80a50a1a02d40fa852b1b563a2c23a40b59b0e334401b80cd1a7a010c6c982470d3e07dc2958dab08ea02d4375469f819a34f46c9836904ce0d2434f82c5034d1a7e6b78d7d075e05fc1d088388d131cfc2b040cd87e61a7a02dc05b0b0a1a3c78380cc816b1a2405a469f9b0e1a7c0738cd08d3f35bc01e85190496077c34f868901ca02d40528ce086371c5c18d4f5780ca1504762442f885e0f320b6c3a102d9380e28c81df1c060f327aac5490a42374e10d821903ee374c0fa4f538a5a07da7a8c363075e0d241334f4f887a046a793c03d079a07842128f269e2f015c78c471f8506153c712426981de09a474a44398506394a0b6c16d063110d621c843482c303b40b0812a8ddb018c78b45f78b9611d42fb871f0dd937f619283ae84b309642b880a881a3090c28240cf9bfa1582003c0d1000e033a7a6c73b0ab53d2e22083d29e9313cc2c44f478aea02a605482449e8b37f42ad4f43871e0ed27a0c38d0769396e2a58e5a9e7f236c23f8b709e7b37bc7354f3b8a3615a279cc39506a51bde38c86f69e233b4c2268f108de70bdc3794f37868606b279ac2eb02a93bc60308ef09e67153470e4125824a19b2763c53507b214347634f318736137c0df4f2f8a2a0f32764cf1b1d920f6a228cd2908a234c2796c36503553c561c681b89e231bdc38c84849d970a7c07c45639d960f6a2b0c56309ca1582780c7390ab5070626f81c09df73abc286803b0e7638341e64ee98a6a0f6202ec05d1e213af629b82009d5f14342ae4e939d923a1a72ace551c9d39e628585629cef02dc0144e5b9be2180a72ac6fb0d520802729c54f0431124e30884929c8b154c7494e2980ae3aba6eac6111ca536e629b8e788eaf14243ab476b8a6e39da3afc5371e290c5e02b83168eb3019477d475583ae38a23a9c61b1b711d461af8dd48e9b014c788424f8b6a093a3a2c0571da91cc60328ee88e5f0ef475e472780ca3c020e8c1d11c891c8e3088e548e43185472d41e183a207821e4c3bb079106d60ce81b4840b074c10241fd83a607f21edc3bd07b508060e9820083ff074c0ff46358c2618d2319c6130c65188e30886228c4b184431246378c2618da380c7310e5d1b6e39887008d0b1b6c342400f8e4e003a37cc7270df11bfe3a686fe8d871d5436146718ebe19c219ec75f06791bf63af86fc8dab1dac36a46c78ed61b1a38fc7450ea51a6e3a8869a8d0f1d64343449b8e42126a38ec72309351b5638e849a8ce31c7c24d433d8daa0cf2007c671001d3c1627d858a9daf017c7824e8780ca3b5a2e6c1d50b99107630c841c9c9f019474343c38786393a790c38b1bcd394630b8e508baf18642eb424583b20912320c6170c81190e30b86428433075c10c421783ae085a201c3c3080507e60ea81f883ef07540fb41f383aa07ca0fac1d503e908560eb821487a70efc1e946298c2a18a2153c1db054d07c60ea81f08c5b18543164e2780e2389a725c0711c95395e1ca8e569cb3185c72c4e1780ea385a1ebc535077a3b1c1eb4725826200a2134c0d30051080e29b81d31e42080a132c265068609a236bc49b067a1b5c3924f2b80763b0271cc56d0b111a8e29a86a31c723aa26e9c3911ba51b5e39886d69e53091c05a4f278552046a792c1b3104d1aa636d86a88de718e430346a383a60ef435186f304060f6c16c844b02a939de0e98e4904de39da73cc1d304de16e473c4e759cea1572791c03b0d9a37f4760471189361c4422e4f219cea157a713c1d705fa389a367c7450d9e0c6210ec1d7043a06e2348c50d1d5104be348812e9d830eec2868ec09e2f0ef478b4e338aa60bd47194e1980ea386278fc431079b0eec1e64f1d8a16157a78dc1d304053bc60e985371de13a6e03881d705fa3a6a341c6830e4e1b4476f4f1383ae3c4a78cc02f02ee020278bc44f07b53c562e085609d8b074c7624e0b83ae0bd470547118e221d543904f1385e6382a788c5371da93c3e05584b09e1b143429885b90ab93c2e2858ea89d1737f475447418d0a1d042ae47578b7a1572345ce7b010110d621a84b0862f0b7418b8e8a8b0b1d5c345424f849e144420285849e13008406f4f07801a04aa369c76b0da6) (ReplayFast.packedGroup 6 0xabc67b80ef087e33440968034887f10fc0228d870a323c9a208c4dd037d10360158d9f081a0a6202dc02b1b3e3dd40ad802b1b3e02946628ce100a60a64019805b1b5614542088d7d107234f403d867d1c1a38d40f082b319ee063c23a8d9290730894413c5211cd510460528cc500660a647b4867d1c6a3d9c208405b814a33140198ce100a635bc0ad82990056367c03e805b0b9e35f433f869b1a361dfe0d9877d8742072a2e7c51d044a39aa0d1c3f71b3d016e0ad802b1b3e02946628ce11ade0a642a7805318fa01c47258d7d00b6086c712822104d60a0413e8d3d006201ec33e867f1c6a1afc7b38dab05f20aa41578cf701de0e8414b824b19a2068c1a9851f8b9e0a9a21fc0451e95016e0158d9f02b6338414c805b05f2104669e840d8a42103217cc0a5198a014c018807b0cfa38d40f0812d8a323dd202dc0a5198a00ac6cf815b19c2014c02d812d1b0e00cc03d867d1c1a0be2206c2211cd50be60528cc500660a641e685070a3239ac1108d3c825b00ac6cf8e4b1afa01c463e851f1eaa34f415882af1b5633dc076c04d1e95016e0158d9f1c9635f403880a5198a33846b7805318fa109402d8d870a3e3d5469e82af19ee01341e9405b85b202946628e4b1afa056c019868300f500ae0528cc519c235bc14c854f025a00ac0ad80830cf61a0438b80ed0432086c13582d900b6346c165825b9dbe35f202dc1b300b503b60528cc50056056c041867b1cc201d40388d8b1a3614d43768d9301da08760198f8881db338403a8d8b0a6a029466280530056056c041867b1cc20f6420683db09a201c468d86ed1b2619f47068c7918f60fbc21f8d86819338340528cc5005a031c3438f2903e5031e283852d0a563c7c6c3402b825a029466282990a9e31f40158cf7043a34f406380710596086410d8d7d050209f417c817506a602946b780e90742011c12d883906c207c2063c0a5198a3384029802b19ee00bc03f867d025a0a6468d815f01da1df43bf866d107a031c0648827106e0a040dc421d814a331467080531ade00ac67b802f00fe19f471a812d0532153c2878e5d03c207446be82a90596346c0af8841052220dc199821304390b2e03882f3043500ae09680a5198a35bc67082990a9e014c63e802b00e203bc10c821b050209f417982f906a635f41658d3d0062143c6d7807f0cfa383471a8f271ece07846c38dab055238ea165c04b05960dbc0f8402b825a02946628ce100a6346c75b8f5d082200ac01880331a7a3d4c6c34411814a331467080531ade04b468d807f0cfa19fc71a869b082234f40e881630366210414a81ca882302946628ce100a601fc33e8e0d025a346c75b8f5d1b56142c02581f70a5a361c1e684250822046a7aecdab0a160aa47b9867d1c6a3e640f08f5c9f33029466280311ebb34f47ae88429ee70294662807f010600c47ae8d3c9d6f346c09680a5198a338402985cd1a7a00c42878f7305520b240f08d7d0d4205a475b4f7399c235bc09685cd1a7a36bc2088559014a046c10e8441087a01d41fe4daf814a33140228cd11f2e1a841828da68b9b012c29582cf03ed104600d821d9a3604b40528cc50532153c670821d02c63c92096c0a5198a35bc67082990a9e014c2088d8b00ea17346c3803300fe19f433d8e0d1c6a1a3c70e844b07ce364c760847519ee36ac6d78f7301d603bc68d816b02593dce28680a5198a00cc1e684251c5a34f47cb8f27008a33426d7cce1014a33142088d8b00ea0a642a780530b9a361c019807f0cfa383470e83e71b263b0467b84751b560f042ac81d71b5e346c09a8187046a03a4025852b059e00a405c81f89b5f10446c580a507ce04740cc811d0b9a361c14c854f0822362c03a80a5198a00cc67080531ade01fc33e83050e7e158471a821f065e34f410e81d103660a5448f45cd882210de1f18d8a882310dc6c98f890a6a02946628ce100a631e463d803300fe39cc33e867b081a10447068e6107b610fe7b980b301d110de29a80a5198a338402985cd060a1cfc21b86cd1b0d10de0528cc519c2014c2e683050e7e10dc6be821f1a7a143c7544437814a33146b78ce100a61734182873f1e1636ac29485350cf639841ed844b0ab20a6463e8309046a158402785c11b5e3e5421f84371f323e4c258863b09c216ac33383971e4236f40fc4f99814a03a22e6c0a5198a01fc04180310302173469e4f978a1e00d27cac52d009e0f4a7c9c0ab07851a2604183050d113e4629a80310a1e1d027c7c24506a53e362ba82449ddf00cc0404483853202946628e1d0b52112c27d84eb1dde364c0c08483084a17a27c1c3050e7e3aa27bdc4fb09d617a2723c5310abd369e016805300fd103e07782c502350a662078d9f1b4e3dec14c83050e7e369c2078e471b3d3c4e10f8f1285330294662829900b23e0c0414299814a331414c8cd11f1700b403f4f8987de361a7c3c73f1ef30c1403f47418e8201fa14ccda7081e367c29880a5198a0a6469e850f1ef235bc2dc855d1f0b1cfc18280829d9b0c147664f799ef23e0e6c580a5198a05f47c0c3e71b253df6052816f19890a6614c8cf71b4e103c6cf80a5198a35bc0b78083060a1cfc72445cd843e35f214ccf7d008e3e046b780a5198a014c6d3840f1b3e14c42dc827100fe19fc18286bf0e7e0a64757855d048e))) (q (ReplayFast.packedGroup 6 0x3544036871f043e0b6412d8d6e8627367c29a8f690cf639841ed82f30b5a0bbc182873f0cfe1a6c743812906250bce0158d9f0a6a3da433d8e6107b6112c68d85ad05e6354474382d91d7a09ac20081b10cfe1a6c182873f05de0c4e1898d6e8347068c668440180d63c240ac43139b3e072c149856085e700ac03582bf1a7a367c7b4867b0b5a14d473083db05de0c1439f86810e2e19fc34d867d0d0e003414c871f0506087c6b78d7d057e34f46cf85351e3a36ac29582d9005601ac1d0831305520bcc0718cd085e70e840e581b101be004c0518f2903f10bbe22582bf1a7a00340528cc505de0bcc68d8401043e19b2200c0a5001a35441198e8705b238dc2e742f3801a02946628169024635f4743821f1aa10bbe015806d00d6354468d81231d0d0afe6cf82bf1b16068c66880a5198a01646b780311cfa3e5a15fc1dd001a00ac14c80a50a9a01bc70e82bf19a2029c11a822f0e3e0a0c17982ef01be13740de42f38e3e0a0c0a580de859b02946628055010205ac7c042bf9b3e0a64015806f014a331401881dd001a35bc7cb8235045e1a8438f830505e601fc02a8d1a843b00ac03782990a9a38740528cc5030205a46c984651a3503fe0c08082801b35bc0528cc5053200ac21c8d5100ae003469e803100fe19f471a80ff0346334401a8f970a32367c1f28d868347038c01540ff843a362c07f8299005610e46a88541014a33140068d3d0062015c062859518f231ec03f867d0cf638d42d681df03c23a1c100835b05360dfc11c833d0d6e09ec1488f91034508766c98d8b01fe0a6401584391aa20294662800d1a7a00c402b821d1b3e3e0c03f421d853200ac07f80a5198a003469e84391aa231e463d83f11b0e150401880571ce601fc33e867b1c1a38d42d68e6107960f340ef81e11d0e08041ed83ff083210ac1ad829b06fe08e426886d681ff003469e85190a1e14546c3400d801a362c1f380ff19ee17346d580a5198a0a6401584391aa2015c0068d8b043a367c28585371b26157c39d8e0d1db63dfa10ec04b014a33141f283ed1eda361c6c98d7d006606040dbc68b08e903fe0068d8b01fe361c20680a5198a0a6401584391aa2015c093cf81005e3c6473d8ec081ff10dc006c00d087e367a064c4311e5d031e22582d91d9100360528cc508ae03fc0068cf7009617341628dab03ee142c22a400d81fe115c14c802b087235442a083bd014a331402b802f010219f433d8e611c9e0f6c00682c71b56142c75d400d89a20294662802f1c1a031c14c802b08723544062859518f231ec0fb804f008e361c668850d079a032420c800d080103fe22b8299005610e46a88541024e0294662805718fa08743518cf7005e020433e867b060a383434685ad1cc21cfc0638e8707b60b642258f1d1b561aac2868d87009e07dc15480ff00420afc0db815881ff0294662802f059a03ac07f46ab814a331422b821d0d4633dc0178eba857f004c05682bf03ed1a8e093802b014a33142e680ef1b56142c75d8033005a361c66880a70599115e0528cc508ae19b60bd8d7c88af02946628457058a05bc67b445782b63d6468d84570b9f3df467b4457824e02946628299005610e46a88057009603bc0fb85070d45049e0528cc5005601ac68d8163024d11562968d8700663aea093c0a5198a00ac0378d8b087e367c14c84391aa215041de806b1a36015c062859518f231ec2e786a71d0e020c33e867b1cc2393c37683db1b26115c22a81271f121006706805703a600cc286866d079a0f2c20084bb082e19d438e45cf814a331418286f901021bb40198f891b25087614c802b0872354468d80a5198a015c6be872702d21d643538d93060a0874040443f8a4239ac14c443980da10e217cc3050e7e016e29b855e805700ac6a880a5198a3384029805b1b0e00cc03f867b0b5a0be40158d510a8214dc6c5840d87d2367a13ac5370d9909ce27d85e883a30d941d7405b805635440528cc519c2014c63c8c7b081a10fc6c983f51b3e016c69e803100fe143c018853700a619f433d8e350b5a07440f0874d1d7a3c6c14d835b04e609d421dc6d30d56095202dc05b087e364c21d8f948a2b0fc46cf443f887e029439b8cc4887f00ac6a880a5198a338433d85ad07e2367c3a68d6e885f13d4781440d805635440528cc519c20fc46cf85371b4e19ec2d687451add0be676a8d6e80b733dc02d8d9f1ade00ac6a880a5198a00bc6708053025a017202dcd6f014a3314017802b1aa23384029805b1ebe362c2a0815f8e8a04b67bc86a680b733840158d51014a3314017805300f619f433d8e0d0b5a3b5427285411b160fb46c983e5085e361a015c0a5198a338402982990056367c0968d7d1ede392c11285cf1a3636ac02d8cf702be0be44138d3c85f3145c159807b0d3a078202dc02b1b3e04b46be828100b634f2140c04b1ed9016e0158d9f025a35f47b780a5198a33840298e7d053200ac6cf812d1afa173c6d585171c96346c7b780a5198a077c0b1802b1b3e04b46be822500b635bc14c8841052220dc140802b1b3e04b46be8e4b1a36089402d8ce103723c92096c0a5198a33846b78053081a34f40188f690cfe1a6c0968d1b02d21dfa096c0a5198a05ec0158d9f014a33146b7840d1a7a00c467080531ed219f471a8f671b561474706805b05f2) (q (ReplayFast.packedGroup 6 0xf3423e8f5c85cf0ba419c82e68a3f03c428f4ebd80ae3af27c0c50d1e8a3b6a0c2c06701de06140aa446388c6181a7bfc54d0b49189e313865e85670acc0f04e759cea08027bec32f045939560328e548a3300f428c81de9cab150472a4f798a1a0f2a55bc047156d3dde2db8b5e956f149c12f81f4955727c4555859f156d3dd62a585a89ee7039c13340df8022037a7b7c5090ab93d6e03a8f5a81d705ac22780ea9edb13f4277858c9ed305ec0414ead80ae3ab47624f6580ae04b60968ec49cf7020c73d8eda9e13012c7844e719ce23d727afc0651b713d7602c83da9eb315b47404f55877e0f041fe4f4f89e616327a5c5330abd07b60f682609e5f06040404f2989e6164234ec69d00f53c9e39d85609d9b1bc43a1c68501051d0602c85bd0a1214d43a046ef80ae3b12127c24f0e861bbc1e547218a1a3b3403f44c189820db43904715889a1c5476941f3858e07ca792c207064e08ca0cbc113065a065a78fc4c3015e029c258834503593c666fd80451b8105260a2814900513c261678e8a9e0712dc41e414b872613740a581bc9dbf13242668af289eb13d427485e882730e4c09c81b89dab137409d81ba9d93137409d81bc9d830e142cf8dc49d6f0e4c0a381b89cd71224735477b838e1dea314c3730c5131ee2628c7a9b8313146e04e7386ae0a3c7394e8b8a5607e26fac4c51be90a36193820d04590a261468349051139f60888ef89a7b0dac69e4723896e1a1c3914e7384720952737c5931aed39ae08884449cbb109c36a4e3b8afe0a5441b4e2d827e06626fec52103f137de1cc86429beb043c6e0c373035536ee071828a9b5f0e2c1434dab871e0eba6d3c38b1bc91e161b287849b3f0d9c7074d9380da0852386c70d0ec1362e2cc8d87870e136431b4d7d85561b4a6b7c38f0cba0eca6a8cd570c4e356a249c59709261c2269ec10f034d346e06582cd84f60b3420b4cfd8716378a139c52304e6163267bc4bf0c4910ee11c843a99c3082410983328d1b0a4434645d38ba604aa668c29b0db11266204849909c533161a1833f0682081c14386390601329e3b186af18f9326629585270c59325e0598c7d84720a4412a4c7b86e6383a63cc4bf0e4521061b98db6907b0ffc20448378ca220da41cc523010920de1be859709aa173a386c70d0865209e1be86348e1313543844785871237f23bfc35d0bb6188a3bec2bf08b91d9619183ae8eb30dbc06081a702060434043809b1d1a1b5a393c0bf0e4d1d3626b83870e111cde2cc86368e4f02e4014471f83c608b238ec3a91b9e1892389c5970b9d1c2e1ff840688830d742208622883f107c07c47098b2e18da36bc0c1034e099c130810d0da3149c0fb46bf871e0d8c32e83b48d7b0d8c21546b7883611ba355c0c11bf51a8e06081a68d430ffc20b468f80da00a2346c5990b9d1a1e3b2870109c51a0e16485928cdb01cc71145cf9bee18da28ac6e504a5143e1b3842a8907135422bc3ff087d11562cf8636888337d415c443f8c6e1c2420b4439823206aa21bc6db0ee510ae1c583b4880317d431a431385361b4a179c32f076d0bbe1c78e14842f152410b42cd8d7a1c2a15fc7130ee50a6636d8764852f100c2584283818206b212dc261043b08fc2c441f187120c746dd41a3809607c20b0c2070509049e29081f2824b0e2419283b280c30494030806500c6325a030c125194e018464c412580aa015c02c8cfc81d7015c2a080811cde0f6a052c521008607d2051c0ef031201147a7403580d63702006c0a307e20032015c541040100366b780a5198a03ac6c38033001a34f428c81a31cfa00d2006cd87024a362c0528cc50066028c00680eb005608841148f691aa235f433d867f0a8216b4730869b1d16080478d83db1a3609ac16c844b080206c40bd877c824b0fa405140eb8146029466280591ec9028e0158299014a331415f8d3d0146015402b80591a3635446c58f130506385c6be8d6f05b2087434180828147028c6c58d9f014a33140758cf707c6049c6c340eb8146362c0528cc501d633440168125060a3da2092cd9f02c2361c28680a31b16049414c802b057e34f4006873f0da215842af85371aa20a0c10f8e171ade35f416c821d06320a4c4374161814610da075cf7f057e34f402581d5078200ac03780a7005203bc68d8d9f014a3314019850d059a19f434083051c1a1c6439f80eb1b563b6c7c0412b81e20a9a092cd9f0146362c14c854d005601bc70e80a5198a056c2458d9307c6361c019850d010219f434083051c1a1c6439f84751b5603ae15f8d3d059e367c14c854d005601bc006855f0a6e3544141821f090635f2051c2bf1a7a367c0528cc5014600cc0178d8719ee04946cf8535014a331405180331b0e00bc67b80eb07b61ce439f85ad060a0bbc04140eb9b3e14d437c873f01d504967bb8f9481d70afc69e8d9f1e3a36ac2208f94814702946cf8535077a0afc69e800d00560a647b4867d0cf619fc18285ad1cc21a3c35f873f07b60bbc179811d0dda364c12d8ebd1aa201b4141821f081a35bc6be82d91e3a36ac29580a30322012c16783a103f2091c14b40a38056028c0d88161025633dc075831281471e1406f882b01460492206c06d0e3d0c4e21e8e2c84b70afc69e8d9f1ed219ec73085350b5a0f6c17786810e2e003401582990626) (ReplayFast.packedGroup 6 0x41de2fa8aee95c341dc44c847f15c141de240847b11352d5683b88c708fe2d5283bc48108f6234283ac93308f624da3fcc4b7096a1fe2839cb7908f62d9a7e1c2dd12b136ce1b58fd705aa0b4c0ea8fc68bf70cb40898db2853f07542fd40cd853e0332794c4e91e513ece0228fc28bf7075c11642c38a4a3eca152c3950bf60a9215dc2c305753ce630b829d1e71405e83688cf08f623127dfd01715dd359e25c84b7159d35361b58de11f7e0d4a138c27104da353213bc2771acd3ede0ea81db1f6d3fd6419848112653ede28184f11fe91e1e0e287869f5f0dac27d8faf1f6d41c6450848115cd1e5e3ce879718f21e9a837c4b9096e12d458b501788f62b9a7e4d0171f9141b623f848116a53ec600c8fb0a0d7130c14150698a0213bc2f446ad98fa1ab439b4839845620e463d46d184ce012c36850678e6e37ac67b50659bd61892831c29b06790c0e09e82130605179e2f381a3034d24466db85e8905f20bc4884df98a3637e2830c3f50891417e29585e49c07130c7014935898606b22f5c52b0bd520be49a882e9fcf07947f34fdd8736185c1b98de11fb94176061810d034d416e26d8642814302841164df789b637da752c1331d491b8e371840088af13542cb84569b9f0d64185877f0c43373c73342b182520b92124c35b04920ac41558620a0b302cc6fd42b986aa0ae282bc3590c4917462a885d0867b08e41ad833ca0ab16ac2ab42ad9b823c6408d42539c120cf415682529f830d947a04b2196422c944eb858116fd2c86590857d1f812c8659089d29b6712346d9505386e20d4a6acc2610ada355629385889aa335446aa8d5886270dfc189504395ee410c55d42a5854a0c0215bc29b056d414610383911be5413e27c84ff0b4941362ed84bd01fa110235ec65f0d791d961c48764a0770d7467b4feb9fd640ec51d4feb9fd628d4825c59714393fae2cc8feaa09313a42d34de5871a3792823c12305c941161c683630769410e1858a80a0830ddc1be8abea07f369c4bc4fe5872a3f9281ec5470a0940ee7f48b80a0730c2c55f4ea585463a9213fc353015b09fc0564db586460eda365ce591f0636d47ba42e5870217d417284008c431b2c3b38620a06f0a8c1a950358a4207da036c54900d940ce1c087089ea7013c7a946eb808e1baa7c6c36d1f1a0eca818c52507f940be1be87089f4f16847d34147828e0702816c54f0b4940ae1ab82549b0b0b5402582d283eb181c6c2404383ea010c1684fc59f8a2bda814c3611d112c862c18b20926b048c08f8934a04f13ec2798608a04b37dc31f84db0aa61822811c071051140860ec81d7050d407e26d864483eb0b4480b81f49dbb186c76e501d828e050c014501ba03601c41424fb78c323eda80dc28b050a153c10d50079f5a2bda7c6d007045502b60568f8c9fbb131463d8fdd0ada396280cc487088d405e168852b05a93e9614e8fa484f70e142cc827aa02b18247d55013871a06fa808c5510c09403e1bf8385157d40361c68de2888b12b42518444a017135456b500989be37627f9c5431fe5401e1648dc0a00b13146e082c90c5910fe26a843e9fbb18547c18e5909be152c7ee4d558b623552801c4f709fa1692800c65f076d3ffe2cb8ad69ffb06f403581be9ff70da408a80c3034d3fe63ad8ff78cf210027fac5e305a53fce2a286449fe30d341304fef8a8a18127f6c5450c1213b42b44feb8b3e2cfa7f4c59b168901a6034821a9f7b0e647de4fe7818609826ebc47d1bad3ea62618fa89e0319ac7804fad9f5a2e0a7f2c5ff0c893f8e3288b7c9fc3078c1324fbd8b4616847de4fdf8aee09527eecdd907713f6e2ca85ef1f55115626a84549fb304fc1ef84729faf076c7df4fd58c3608fc1a94725826e1c927e9c131083d17b6244841b0bd93f463ae86249f9f0a7c6e84fcd89be1cd27e5cb6d08fa2d6a7e4c5e305a93f1e084811500513f1655d830f11a90dee1bc837b11f93bd62b68262919713a477a40d1869a0d0c068482f919604a44174fc3820a00a2559c1bd01ee0552488c88d156604844884fc18afe26ca7dfc29f00513ef61b48dd11bc20a8428240dd841203741444fbb850e01b414540d19bc203441a949f386f227ca036c06d04353ee60f1822e93e70ddc4f94fb785420d4a7dac0710ea93ece02483d29f6300840aa4faf815a091215dc2bb06a53eb632b8b7c9f57137c1cd86449f5304640d74fa78b4614127cec4c31f393e961c983529f471abc739443986d610e267bc57d19ed3e8620486db0d613e6e1b581aa9f1308ec131468d870a1a323accf990eb11c4e32787129edf14dc7b74f2f80ae3cba39bc3850e6d39ae2648f888a2f142c7a542b38a2e0aca146c05907b10236046828c9c07106c735403d807a380a79ac0f51e6935be26c8f9a88030e04200402b80ca00aa0f9c52b03e51dfe25e877e8e5f0d9c6b740c980760322141c36f050510e626184388c53018c397451f86ca36da19cc52706710b06160851e81db14a4076422b898a18a2052c22b01493e7e1c68ec88e2713343894f9d835606b405381169f370e1c31a4ea5840e3a92200c4d308013e660608d3c9f2319a472c4f8988f6375a0b0c39102c13e0e26f839b0c811a3e143828b014e1a3a0e0c39b03810ce6023825f03f10ba6019850d1d7614d42868ea900661cec39c8e0d1cc2)))) (q (q (ReplayFast.packedGroup 6 0x6842d6873902be03ac02d87450fad104e2868ee280b7186430a805b08b2104a12fc52704be1642209c50b07c6316a0d0c0eb0c32185422c815f03421f5c39f83050826015c075815f0342157c39f83050e723984762805d0a6e3c6c16c8ebd04d6312c5e98aab1d7e2fe40358b9518863a142258e3700fe00bc5f14b958c36185c8574aab9896186c30b90ab189d1f5e84f805a8abf14dc02b8c1f0a1a1d14616855f0a1a1cec39f8e0d060a3b8c0648eef084a2f7c0ad804b058a046c077816317e91d1630c861508b106860af80eb0c3612bc30c84a9094618540ea83bf0a5a068439887d70ba230bc28b87448faf1cc430c861518423c2c3a2c45918591cc639f830501060fbc0be8c228aaf19ec7308eeb1d091506296861b0c2a0b1c0f1859118ed1166163905e8343057c02e80571d8a068439f83051f160bfc75e826b21490bfe5ed80e31795068602b8ec51cf214b41df815f01d608a404f861b095e186425484a30c2a07540fe81a10a96174463a8c590b223c2c7dc905f1901068673c82ff0a9a068217fce7907c6155a0fec5bd1edd068673c8ebd04d6185c82a415f81d608a404f81d5184a2ebc608845902be0efc0278e790a5e15342a58c5518e21cc45ff82ff0d4e1d145eb81a103f90bfe37c8ee707de31820afc45901d608a404f8baf1822015c612861b06a20d2c30b8c4700660bfc1428bd70b5e14bc0af42ff81d608a404f8baf188e00cc22c8c110a8207f43538305212107f602b861b0c2e07f4638853f04023c6c13585af0a9a315417f86fb0a8f1a1484842ff9d0a3b9c630818b05fd150622c80eb0452027c5d78c1100ae2ffc0718bc91f1619ec2d681fd1db231c20fec61b0c32185c2a58ded0b5e0b6413581fc88b303ac114809f175e304402b8c2518da3b143538305025a311c209c033212104b66088057184a31b476286a7060a3e2c5e480470df214ec0ea83bf07de0f8c6308c551c9e104c3768bd717fe068409642ff889601ac30b82d90bea38dc471816f17d10686035802d005e2f2474f8be8825b304402b8c25025a31b2075c0eb013e08ca075c56503aa14840cf81a108b203ac30d86191cf2141417f8c430066186430b85470c06181423381410a82314a2a3cc0d18ba3b9435383051e5e0fdc62942ff85fe151c1a7834b06022fec30b88230c2a207c40986490fbe306a2a3c3510696185c6178c190fae0a1c2a38c8285ff186430b86030c0a112c233814105b20bfc607854183021e4217fce931d09068617f8459013e07545d7852103422e8c5d2835106960d3c2a2854306022edc14390b3176506860cf8bab1746186c30c850503422edc063c54100ca186430b8603018e18120d0cba306960d3c2f782dd06021f8a0cfc61b0c320f0481e400f833e06845ca81d3001d27de0c0817517cd27c62848eba88b3027c1198459186a07542908565183a302430d83510c320d2c30b85050fae0a1c61d854784de151c72a47d78c2e400a2a3c7d70b2e204a22cc61b0c3207541e082ff1872148481e42ff813e156411942df8c36185c7bf40eb869e0d2c17f809f06a212a425682331fde03ac2a18547050e11dc16f8c3f183230bc6028c8305b642c216fc34b069e0bfc4f882df06a20d2c1438c21181a42cc62c42df86a20d2c143861713ee2fcc60a82df08b22aaa4fbc2dd1dda300c4fb826f17e93bb616e8459156927c61a8834b050e0d3c17f8c1d18122fdc61a8c3b05c211644f840eb83aa0d3c1a582ff013e08cc2908fef0c36186473c850504660fdc0754bfb85ba1f8a3efc3450696185430b83af0cc103ae1e0834f06960bfc3ef8ba718122fdc61b8c3501d630ca3efc4a9095a0f0423b8bfb17e630346078c19089a0b7c3ef4bfb878242dc6028bfd1dda2fea85bc2db0fc503ae01980ea9fdf186430b8fee93e309bc4f850b58b6e30c2859c2dd216309bc4fb50af8a9a16ba856c3eb184142ae2a585ae9cf3186c30c81d5077e14b428246cd8782186c30c81d51cf21414297854d0d9a392462550a998ea3c346244e798a4e14ac85385371826305c2de8e78a14f1d5c78e8c76a14b185c2d54e5584de3952851d0a117aa2f447af8bdaa14339842d6805d182a3b5c606509f8a1a142c6264e7580ca39d284ec24d03bd209e3298826a1370d940d350998a86153c1174e758a6e39d27dec6171f79425e019851107991bae16386ea9d7300cc29a8eb91d5d425616c85ad1d0d424e018807ea123015c03f4e858a823a12127c405006e093a847c39b037942361b28934a08f0a6c82350218656378c7f1c3b7071e197a7e9c74b0e593a9614a83a89a870c2c1d44cdb8cba395a36cc61304721b6439b470d8efe176c3864cd78ca63f8a22ac3271d49041e0838fd285670e1422a403980720aca249c64909251a3e810868e8daf0dbc36b426980d609a266ac38113d91e6e0e2879a84ef216423f89cc84e309c466a8cdb04de335a138c27104ee350a845c35f0c451de60e487788f0f071c3c34fd18eba1e5a082c3591fa1033608280cc9273133426784c9127142262aa8504a10b13146e082cf2109421e36f83a8a10b0db43165083898a18b27d4c36b1f5142067e381aaa0ff0f1428084f70c0a11da83ec4b7096a2b1283dcc21174a309483d8c1e900b12e425a8804a0f7016476340cd8846033283cc36d2009) (q (ReplayFast.packedGroup 6 0x2eac1e085551cf2141428385270a562ec41f38ba7176a2e942de85610e7a1c5c39d8e0d17520eec03a8555175a11d40028037173603ac5d98531005903ae30d86170b4900b65d285950ad6139c2e58bb7005a389474d82d902da2e82016c351069636ea005c05b043e088404f861b0c320d14254834b0c2e12b41ea802d175e2e9c5d2853500162eb407587391cc2057c5d483bf0a5a39e4740820b0aa62ecc5db846d089a398c1d783a1059d057e02d809f001608841ea83c707f903ae75485610a0e07f2005c05b0442027c0168baf0a6a2e9430b83ef1752143400586f90e7e1d5c78e855d17622ed42e086271771002e02d821f068a0d2c1d781d50c32186c075809f00b6087c0168221175e11e41f78ba902be2e841ee8bb70a1a09d40058505174a06245d3400b97521a4439e87170e72143429a8ba5174e0ef41a2834b0c2a185c105820f0a9e2ecc1d783a105d23ba4731800b1bfe114c25d8adf0c6217d454e8319062a05c438642e9859e0ba43fa8a9f141a17cc2ce866a85d317d42cf89ec859f2bcc2cf8a0284eb2e945d3861b0c320d141a5861708960f5c13a850504160ebc1d08e81176628242cf8b0484eb2e945d3834506960ebc0c4c3a10fdd057e02d8221013e00b45d7853500c618a41ed8bb70896057a075c05b0442027c0168baf07de2ea42868535174a0ef4293852b03d607a45d88bb5214e1cec70680c9173e03ac1ed844b03122e84314815f176d062670680c9173e1d3c13a818901de2edc08d85cb084a17741e483cd04bf15e400284e681d714d4031800b174210940c48ea0805b016c110802d043e30e402c80eb1cf2154c63883ef18c20604108c715084a3e52075c05b044200b410f8059188e00cc03f867b1cc203ac638821118da1f7c6128c39068a0d2c30b83b118e60e8c3188b048423186c30b902c81d7186c30c86170aa6057c302844b040e3d7429c85af18d900b602d861b0c3214d401683bf0a5a3a0407581a18c36185423081a11c92162463a41a18c3618542c48c2881d703ac02d802d1cf2154c108820f0a6a1ce47308f5d08961cfc18280ff0342020c0ad815501de0fbc4fb41a1834218a41f78c6883430fbc5fe40eb80b600b473c85530c36186429683bf1d02087c60e8c3b187e16e42b087391cc23b9c1f78c36805b14d402c805b043e00b460e8c3300ba3abc2e080ea80bb00cc7c3402d834214d402c805b043e183c016803305d201745cc82cf02ea097a1eec46702bd0b3e61680591d7217043ef8c8a80bb016430c86150a56017416783dd1dde19f470685e3084a104a1eec2e9006614d402c860f02ea2e4412fc6911d8e1cec39c8e0d1cc2104c7bc8f5d0976106421983ff09a2126a02ec6190c2a417a016c1a1189a00b40ad818102ea05a46228be317f210f4717402d8a6a01740168f5c80bb1d0c37d402d88960684626852b00b6307c29a805900ba2fe413a8c4f1dce31140168bc304be1cfc1828081005e2f8c16780a284bf186c30a875704be3122016c6190c2e00b40418741060a312439f8e491896400c7ac42758c32185c2a982fd0c19017622586190c2e18a402e8c4e834314d402d821f03423c7439f8305010605ec61941a180b200cc7c38f0a82bf186430b805c81d71f7c620405d8aa6180a02dc09f01d6057c02d8c071746017460581a1181a1a4439d8e0d00b6057c04f8ba300ba302c0758c07034230341748c0f0e8a305c0648bdd0096104c212818f058a046c0778bf300b21cfc18281631ddd07fe025840e834306841f38c0e83430f0430d84af0952128c0ea81a118321744293852b1826305c2de80cf1db5068628680330c3218542998f4b1e461cec5ee8e0d058a104c23a84250bd6305a02ec05b00ba0f8c606405d80b603ac0af8c07013e2e8c1f78c0f07aa39e4297804f077e075402e802f17ba03b460b850b1e161ce47308f5d1dce1bb42258c1917e6152c0c382692145017602d80eb02be301c04f8ba300b239e411486190c2a01fc3a0830518261cfc7858f29182e3ee482f405b813e057c29b805b01d62e940d087390b5a07fc16c8e610e761d145da850b00ba2eb413a8bab176a0b642318bb70b960f045d68e0d03a6186c30c84a30c2a12b40ea83dd1cf214145d484430a4e0eec2168bb109ce2d942bc83c887bb0b642318bb70a9a0f7422c44638c32185c80842758c2e01947698e851dd62eda02ec15f013e016c0758537174a068439c85ad00ba2e740ff8275176e3afc5d08463175601940158ec504d642945d9446380d611947998459974a0d441a58617050e2ecc1378a450bea28ba0ffc1ff1d0e09ac1378bab172a2eca13ac27505b20bdc7558ba084eb186430b84631bda2eac7ab8bb283fb186c30a85bd03f9068602d809f03422ea4296815f0a6e186c30a846103fb16245d841a184ea057a02dc0eb0e8a057c0d085ad0e72016c22c854103fa1a9c18280571f16186c30a909f0b22145c5e6825f18ed16460af81a10b5a1ce402d805701d611642a08db903fa1a9c1828f8b0df23a1422586170b221f5c303854b063e42a419c8bca8faf186c30a800d04be2f3a2c8c61b0c2e16940638c828a831a4460f445982be016c0d085ad0e7203ac3a284591e1630b222cc0eb02be068435383050b5a1ce402d874500ae3e2c0fe8f0b179a150419c8c7680b7) (ReplayFast.packedGroup 6 0x189c1d88c5107462572030c05b04ea183c754873b0e721cfc7068e61060a06240308c3d1732313416780638a6a00cc77181691eba0a341e5841909a20ffc25d871080c3016c00285cd00c230cc5f183f91752016401781750101018600285cd0a56186430a85e3084a0f34209803b006e2e7c0738bba80b709d40cf874500b631bc6438535213e018460b80630e72031c2ae854b190203ac2db8c8a80c7018460b80650a6a186430b8e6107b6112c301854b19023d7c616405b880a1d1413a819f00b631c46278535213e0fe45db80eb191a08142ad873b1c1a03247718bef084a063c0ff8062840b17046174063989e0fe45db80330e8a067c638909f180a058c1fc8ebb176d018630c86170aa60bd4302405b880a1d140cf861b0c32128c30b84ad01d6018422482050a6a0c5430186050896119c16c82f500c601942078e850b4e1bec135805a80c7302c5ee8bf30192018c2b14315833e10140758061094612b43a28449040a154c2a5831518162f7460d8c1508623dda18ac54b080a1d140cf80eb00c2128c2568449040a427c29a8617081e0b64303844b1d0a1bd437c8e0d0e7e0c52207c74501d63a1c84f85350d4a16b47068739062b0c542ad875f0b6e30aa102c617188e2fa406484310dce16b4730840f0a5e154c2a58c1118da01947428e4f08960814303440f8c32185c301860508960bd47428c1080c3067c00282e9058a063c0d1850709d2149c19982f705ea07a403080c71821018629a86170c32180c22583d500c20f6c37c873f0ab6031c60985bb1835101613a819f07aa001430c84a90946185c2568c61188a31a429a87450886319c2028be705d213a43018e910c0910161ea8619095a185c2548e45181e019406484310dce16b47308e4f1d0a112c72d860718ca081616c82050b3e166c5b143c99c8a303a12fc50d0b96156c39d8e0d0e9e104c1e683c90bba097c5d8418998ce14ac0c44317984a30e41a2834b0c2a185c63983b1074625844ad864b12bd09d6075819f080a09d4612819f07ae31ac2df831684eb101413a861b0c2a10cc6328c4b081e355463a440f8a1a14f400286150c2e16ec2ad873b0e7239841fc840f176510ce29e861b0c2e16ac2d2826b0a9e10cc39c8459181614342ad85c1180d11663af8540888b143460f44338b5a00ac0028c070b8225f2207ce0d0a7a0ef47ae8033130225fc3d883cb0be215e4273440584ea067c30d861718e63214628850d07ae31fc61885bd0b561694135854f1cea306a1ebc61b0c2a355213ac27501d60c5c2dc90b4862f00144be4315991631440648bf085d3012c7b54275833e09d427480eb0c36185463983d70c6216cc18a427584ea0ba400281d50c32186c282819f07aa0c5c1fc86170f6a1ef42dc859720f50c5e30d8615062e0f5e2c48c6a862f0f5c40942e9833e149c17483170b620f5e2d9831981d631ca18bc19f18d616dc0758c7e85d3067c295852709de141c29e8345094607541748c6b189231dc2ad873b0e72383473080c90c523b5c5f58c0117b2012c077806b0052029c0d642e98a56141c13a819f000a185430b82e9062a18c432f8c72862b185c5c542e98ad614f41de86170ab61ce4730880f0cd6172c17485f113010ba67ae82cf87f22ed213ac53d0bde067c1ea83bd095212b46308c4508da143413a85270a56318c63385b10ad6172c2ad873b101e139a13ac50d0c36186430a861703aa141413a858918c509d62d8856b0eee206c40385f11e01067e1fb852107aa001430d861909520d2c2518617069e12b40ea819f0bde11b40c4844304ea311463382cf17ce0a044c289750f7217d428289590a920c02167c43112e109d6002819f09520f541fb84ad0bde11b42268974833f0fdc0cf8521000a062413a80331de631a46438edb1e0e1bc42a38c1884eb0f5430c84a90c2e12b462785451c8a031c6054189800a186430a85cd0311083e64085cd17d9082e5f585cd18ed07ae627800d080a2f3a0cfc3fb033d07a61a883451ee5067e29083d5000a12a425184ad1752067c5da856907ee15142218bad08da2edc216844d16a5067e29080050c3218542e683f7031311142f140eb8c2a185c32f405d82ee0c5a02dc6a90409002e0ea8521033d0016005805b043e0884002805d186a3154075800b00ba016c610822118aa186c30b85b9205a31620b4c05502d23bba0afcc2d07ce158461186e90e7501760ea805b005a149c2aa8005043e088402e8c25183a30a407580cf8c36185c2d885a5185501760ea805b005a07a40f5852b0a4e15540c4815f000a087c110861b0c2e033c107820b00b9083e02d8221043e00140ea802d0a4e14ac0af81890aaa07ac0f480cf006631bc5ff805500fe19f40fece0d1db60f9c630405d81d62fdc02a805d0ac103ae0758560819f186c2518617095a0f9c22181fd019e082e2de85b90b4a31d20fec033187231bc63081fd1d9a11d2067c033041630f461b80cf08e9082e34481fd82b63a844fb418982be0014005805b043e08840ea8c431866311c60f802d0a4e31242de85610e7e0c140b6c08303020f9c622415f800a002c02d821f0442186c30c81d5077e14b4740802d18b230d462a8c210b720fbc629856103023e12075c73f060a3da2016c61b0c320f0484440058016016c10f8221013e186c30c81d5175e))) (q (ReplayFast.packedGroup 6 0x1734154852d077e186c25784a90946075400480a5001600b42e88be9175e304402e8c70814b0fc462a400980023e540078063000a00047a9805b0b9a39e4154842507e22fa45d7800918e2152c2a9812c801f003c03fc3f30001003e00280011ea6016c163800f07c630d2007c00500b617340008f53058e2f845d3806302ee01640078211187d003e002805b0b9a00047a982c717c2018c73c8617001d01d66e48842801f154c604800f1e2d018e02d800500023d4c2e6806117ce0b1c61b83f307e20f8c5d68c6118a60f5c4fb802f13e2318a02dc0050002018402d852d05d2128c25684471f29016e0008f9500c2000473c80051ea60aa421283f307e20f8c0318ba7187230dc61e8c350a16016402d8c3f0a96154c61d8c090ed63072031c0011cf2018c2a9854b07e20fcc03a812d175d01d600083f31cf2018c2a9854b07c600147a98345069e0b54089852f0a5a01d40d087390b5a01fc6068c590dde308203fc35106960a1c0008731000239e429787391cc201641ec873f060a16b40308005214201fc7c582fe80ff185c7628c0f0302211203acbab174a2ecc5d180650ed5018e00083e307e600147a98345069e0b540898061095212b4236884312ea05ec5db8bad089a2eaa030c3ef0001016e2e58ed31d1e177a007c67b212a155a000c00f00b615dc000806100c6031c62a406380162eac0f480a480c3000402d800f000a01846218c5507761444290806305021d145f28c5b01921b9c2b4852f0a8615142a48c5918ba30342b585cb03a619aa031c00f000a0d2c1a78c3500c615142a48c5d181a0c047e14063801e148402d80050c36186430b81d50a0a30843da85b50b4a3162030c00b00020b7c6368c470066016c288800506a20d2c612824f179201840318dbb1eb5018e61c8c2518da304429d826f1c520f9c0c08c6080c300040058c2505be31b4623874500ea31bc60880571d8a07f43524001801e00040308c4305be312a030c00100b6018c06785bd00c2016c03f80cf801e001425184ad019e2eac1fc8c530ac21cec7068f2b17ca173462d8443085a25ba067c61b0c2e0fac7bf8bb280c7018c067800f000a185430b898112fe03ac1028c5e819f016c03fc00f0b7a3082031c00100b60014031874505be320403f85bd185501fe0678c150a6e01fa067cefd05ea320c299807f9f020f9c632406387ce0f04000805b000a186c30c81d500c614bc29b85330a0a14ac06785bd1e4e38342b0873f060a01fc61b8c0f18d205a47138bfc819f00cc067815e80c7016c0318e0d0e761182031c05b0a12186c30b80630b7a157439f830500fe3dfc632407f9db603fc0d140638782186c30c81d51856308c2a68edb0a0a14ac616400180b614242d885310002018c03f816d183e2e9460e8033033e1574706873f060a0f9c6118f811e563cbc616800503aa14ac2e68174834700146198c37187a3cac2e68be0833f14c42d885091e9905b603f8063174a01d42af8c0680ff003c6104063801e42b2000c06307d6018c298805b0b6214240008ba90aba1ce439f85ad060a01fc605807502da30ca03fc26f1d7901d600284a9095a155477e80751e260bd470e83e708e10006031853100b616c42848577000a093c0cf807f17361bac5da8f45077614c400281a3085a11d412f8001176e36e47058ba283470f9c5d6407f8a12093c2ca8577000a00cc786873b0e7e3834182807f000a0d441a2826703e62f340648bbb058a068a0cfc05b0a12093c03180051e1a1cec39c873f1c1a16b41828203033e2e6c5e0803302d23de45de81eb04d609bc7ad8bbe83d701cc019853100b615dc00281d51d7a2efc2aa8efd005a389c1f38e1d05b214ac0f58bc7089617dc5e642039e1a1cec70680630a62016c2d88005094612b484b8efb173e17344b783e70885067e786873b1c1a018c002819f07ce2eb4795842d173e17345da419f800a3c34019859500c61cfc182807e82eb00b45ee407f86a20d2c071909100fe0a2c0298f5b17a1018e02d8509001e310c1278bc51e1a1cfc18280e7175600cc071807f00a62f5202dc00f00b60f5c62b405b800a186c30c81d50782002c02d8c4718d62adc2938bc9005a14146128037182214bc2a68c6d04de018c063c3eb175d018e02b8f6280b7186c30b8f7f00b501861f58ba480b7016c0ea8c491896307c293802d18161dac02b83eb1751016e0ea805b00c242a4293802d0d9901862868e471855016e02d83d71851016e39d8e0d000a016c63a8ab7179600dc1f38c651e5611d4107405b8e76383429885b907ce0fac1eb800518c62ec47958f810415003e0078479033e0f5402d83fc801305e422680090e29016e1a284a301ce06b2007c27500b60184063800f188a30dc6348b970a1614d41ea86190c1e12a430b84ad1e3a1cec39c873f1c1a16b473083050192018c5f38bad0792019477882031d0a2ff416c844b0309003e063806100b609d400286150c2e0fe40ba82cf001e0a34620400f8a1614d430a86171e3a26144c1873b0e721cfc7068e61040a32340078c50859f185430b8bb9051b26144c182058c9225f20c4c40b0da9003e02c8305077a183c0b4806300662e4c1ee800e82eb016c3ef406180c2031e0cf805b000a0c64323831680c3016c00283450696185c030850d0a12427c2228c331892) (q (ReplayFast.packedGroup 6 0xb0c1e985290c5900d62b780ab080500260048034888700248404425801236ca205c0091fad10160048d4c879b00247d943c980123f1a1e2c00920390f060048724877f00247d343b980123ef2068c00901a10ec60048f9c869f0024347434380123d620a4c0090291045e0048116862f002439342e980121d62134c00904d10b7e0048e8c85ab00241dc42cf80121412014c0090051089e25e870c80d3152411380688593016478842c780ae424a15ec0571ec2424a07bc0f7057a28b42cb8a32857b167c2cd8b7481ef2cf450d8599166d03ce07980f7067e06aa152c38f203d09fe1a6834305a1097e00480bd1ced018e5708062841700242938f588407005475841e980120a947d3406395c62bac23e889c8013203400482df0405002600483b10ffa07a4105806304be0d3c1018823104e0acc1e681fd0fa907a6105806304be0d3c0f487f90ee61c0422384e283fb036c09c41e98872082c27785011b6e07f40f4418989a6184c20c84b509c61ca433c870f0c6a18cc22d833b031109d60b48736849f1374030420b80120c5c40642038fde0026101800882f3166c3504009801213f427780c104161aac84d85891fc23d44174826480ff1624132402789be005a011c4cd0e6d007e0608260802f197472840098406203427e84f709de007c1b28009002e13142c6862d20d2370478482c91bf63a2407381f103a238941c6822d0f2a07143c04017901a0f240048365002e197c215807f076e0ca421240178046080c0bc838f002e3cb424e8645004e11e413f4027901a008c163800907922014101824e802f008c40683c9001220141018027003e005c08d81f1029e0b3c163824f89c60f0439581c51fa1008e1b2840502f213f4013850100460e347e081d10cbe0c6c26f8fab1e62091484780e306a60bdc84d82bd054d01fe27785010bc613f42c58179002e07e42058db11aee350403f8dac8013203400483c9098600241df83c5049e09d4221424f880a130c6ec8009101a0b54263820308f2138c1e0872b0eba07143cb824f089b197c7e043c18f161e0c3918792801310142618dd906ca13f4277858d0c5a367c32e820309ee370421e8e0501c6039c7aa85690012137422684f70a0218141e04009804e007c270838d1e2a0024191815488b33cd41a9444d87120c8c00443c18782009c00f814f08e61382224c47b02d1111e401847b101111161c286d888670e2c0e8420384061ee419782f30cbe10c61c781d0884b1ed43d587bb0f7a1eb42bf84cd0d19104e1c7863e882312e4207c6870015102e40f87dd0bb6200a1a7c4cd069d10161a2834b0c2a0fce30b83dd8cbe0ed21ecc65f02490f363f188230bea20221ddcdeb18f103f625e841901fa1c321d9c47b09c50d3e26587fe86330d847a043178fde07243c841e9877e0f1408881e8862b0d8c6f2406181b60182180d0651b0d05e68018617076611e41e6817907b20eec1a7880d076231ec18b8dd9098e0c0425c84e30e561d7418a87970e46071c3e1431798f60c0418c83b109860c5418b87a4877705e41dd900287b30f347b643d786ce3d0a108c32f03a105e6801880d06ca185c1d984fd09ee0f04013801f078a16a41ec8dd902f2130c1a7842b1d120b1c31c83d7065e0c8c108848e87af0d942158647101a0f341d984790f561ebc39187ba87930f241eb881687b3400c31d82ee87af195440943cda006185c27e84f70b520e64141836f09fa13bc262858907990d3e1a79002879b08ec1a984f709de009c00f80170a02099c13180e3050a374c10381e3054d0f2632a881e877b10a433843bb8c7605e433443b389fa13dc2d2834f101a1e941d981c70fdd0ece406834f0f4a07141b2879109fa13dc277809d1eaa15a46d385a8869f13f427b834e87631fbc32d881284ff20341e08027003e0f1413f846f0bfe053a1d1c38f0cba384a1a7c5a90637036c798431986321dec3c4431983921e6a18bc4b7099e071c27187230fce1cac3e1875d1f321dfc3ec43158fca071c3ce43018f4e071c3f942ff8dfe1cb217ac6fd1e050b7e0e387a485ab12e425b87fa859f0f041e28479202e136c23742c78996133c3cf42c5872a137c0de8f8305ee0eda146c31d076509fe3c8847f1011080e28f8365098a37d483482030c5909d627785010bca10e42f141eb8d5607aa031c4fd09ee137c1cd8f310e6a06f406d85a900c5097e1e084dd0276052c83f424f8c2e4022108c14f08ed082e013801706de082a107c2a704fd082e0608205a0d6046c0d3420389fa13bc355858c83fb0dcc2f241f386520eda0f5c58d18f506be1b981ae83d3130c22441d387363b220d1c32b076d06861ae8ddd0efd067e04e819a82f318542628dd882eb1334413416d8c6a05a672684e282bf0e34208412d871639b207fc5132139033e1268518818f0e5c76440a5893a06aa03fc24d0b6a1f2203ac4db0961018e27b850102764052030c397037d01763a585c280b715b42b8828a805b13a47a7400f86ca10aa005c35f0afe12e43124009876e0ebc1b3865e800b15b4824858880030f5c03f8009001e018c00280011ea6016c16385cd00c239e430c83450c2a0d3c7e4852f0552185430b8979130a260c325800b13ee01d2005cb9f17622ee40bc84610c161cf41ce831a801300041f9800f00c600140008f5300b6) (ReplayFast.packedGroup 6 0x14440dd852908b504ee17f84e2807304ec7648ed5068e0cfc2978039035602f424f80f90a2114be08681030a2114b626e815f071a37ec6e080a7037914ae262841b0bc2046480c4529816e0522290c4cb0e45145e63c828f0c4104f6211814502123b2a099c133027a097a083c1070a22075c0dc4447888e144606b85108a2704e427e851181a600a2281c1d71da113fe27e8393098606e40df8143094e097c1df829e89fb035c75b44f981ae06d21e9c6471f810a7e08b8ef881db0d941c6829e81570dcc26280ab035e013407683d30a4a1402278ced11bf637040538f3089cf08e41664105820a1db2257c29306b2195c2cd8dd4895b0d8474144618c56118432c8653171d11863158461160512962ec908a88c3192c58243cd86de03046ef43c98b8e0f163b48d8687830f04186830f14b10f06441830b11410efe12f8f3701610ec6081825e86a32a045ad85db17050d161ab8ea481e703cc25843178aee191c63d42039f560e5480f82028483090405842e38052046c05d893485c30dbc0d642dd873237ca16ac6ab005a31ea105c0db0511017602e8762803b00741054017803a005a167c01d05a90af600e8460814f0074053408f803a023a12bc01d04ad0a7e00e82ce84bf007412f41e9803a07a2004c01d001109b600e835084d300741e641eb803a0f220edc01d0789075e00e83c083ab00741df41b5803a0ec20a4c01d0291045e00e81168227007418b40a1803a09a2014c01d005100e60d381a9067e12740de401d803a00e40da82e3014212b201cc29f036a19a4278829f0a061edc40581db0226179404d815b036a0b840eb81d51a6635246578d770062015c03d84e70cfa044471a803883b706d43c781c90fd907661c28dc481431fb414787d2804b19a46b8401d803a06d4136401d8f6e076c00e81b5053e19a200ec1eb03b236dc19f84f10a06044c2f285ed0222130c27c81d7003a00940ea80a1064e05643048641013612941179061032507662788503022617940da84ff03aa139c0ec858b05c236b46a084af1aed076e0da829f0cc21edc0da81d703aa076c117809b04db144c28841db87f613c427f81d9053e162c0da834503b613f46b841db89e213fc0ec829f0b1606d41a284f903ae140c0ea84ad04da0b740ed83910c0a13f40068d3f1aa6331c29f82bc895f0934256429f853e12ba0dac1d90369144e28987a10a221e1c0e1878c8a2b15fc25c8dbe84f708e413d45138f0e1de2288c7990f0e1fa2285c35f18f2160c28a450989721a1c3bf411386d6044a052c0a50379141e27d858c858f0b1c73f86ee8a030dcc8414447837606e424e8446836f00cc0db4015802a00440aa420b872208ec14282130c2a0dc41059037062d082e1b88615072208ec71f820a89ef3e6436b409980020262277c30d208d008e327802284bb005412e44e18ca240ba0ffc18703fd134e28e82f081a30d24068400b8caa002a129c35b04a50926128824889a33ff4559449389aa124a221c39920490d461b584428577000415d40d186a2034216ac4db04ae190200bc4db06ce0e3c32e82d5002d118676784611e6112b63e581d983b2075400f44458c2a414a1f9c39906a5044e1968112803f0dbc00f434589a21382170c2e10fd90a7e1a287ed067e0d1427f84f1088a1aac16e83f30b1a0e4414f42b185360ac2222c44509a50a7e256829e888b07ac19f834509fe13e427883950c7a111426286ab0b1a18b42ec84ad053e1ecc2b48d50895b131431684f10a0612b2269c3450cce07aa256d00512220cc2222c7b706120a7a1f9c7b3052a1ea21a2c6ab036907ae27f84f103d50ae6185829b0571076e0eb81d905ba413c143411383b6075416881131f6d0cf614d904c85c7075c0ec839709ed0b86256880a807300e467441af898a06ba16ec2dd0f7e1f3c14a87d085bb09b43e082930f8d09b614782910fd506d63db85010f6e0d141c487e1068a0e2c3e984ef05c2136422282dd0c220d141ba87db0f960a6c0ce833d09a61a54364878f023e0c34171826d03690b861a2838f10410b76222861d07e60d141c4838f071a13e427885030c0a17946ba81d71a8e007401282e105ba340c6ad832f029d1416324873689df13bc1a24445868a1114277c38d0f45134e04d84d2888b0d1419f84ef09e2140c40e84c50a3e17a4222862c89df1e3c0e2880a87e717641f98345067e420c222c4ff09e216321f9c3450f960e3c1c4838b071a204440e835f0f461f840ce87db10421f4c14d864909b211121a2c4ef0c2a0d141f944fd89fa1f343e3857d0f891406194829f813e0a7a27ec81d0afe2042273c81d09ce1f6a27bc0db050913be1b28de089cf176c40044d383ae07547be417182e205cc0be817f192105c62698cb102e2324a269c17b02de33aa268c4d109a62092270c7f10fd619243fb44d38ca22052268c64d0cae2062257c61506e63782256c6591039025e04b81e50459126e1458343050911d630884bd0ce111ce1cb80db037111961478e6688c7147470842d585aa1902230c0d300110b3e0df8ffd07610976010801b0849095e2fe85f9059d082e11d8e1f050a377c10582608133095c12e8352811f0264047802885f3143402b82f91ddd029e05380450011116e0df8447867e06b216ac54b1c1e15b416a42c3870e192438440ab8092))))) (q (q (q (ReplayFast.packedGroup 6 0x104025869f0b361a8433a87050e5a1d1c27182ff00791a7e5c6869f16c6169c545471187a6057c0628515099a0e3426e81bd028a03b40a58ffd0a5a12dc09e825f0a2216ac354909b0082012c02680230b321dc43b986b90e0209ec271803d82fa120465b803d19451b6e3888724893312dc38086db09311c960e289468e23071438887178c9e250a38acdc10c2a0d941c4847d1c620ab2388c4cd038a12dc38880230b321dc43b9874b0e020bfc27188f720d63fd2388c1c512851c361ae862c8df7224414d88828df3171c45e4633899a05a431946f19216169c498464b8c96193c51f46ef971619545c746ed8c9e192c5c446d186ca030400f86d12135005e26280168dd7137429680ed20dd1ba642c8481138d1b9e75081a68dcb291c63c898e8dbb3bfc32f46d98afa160442d446f88de11b234fc8df09022d8a324c6a10b2e166c439462d8c92419a2a0c2df0c5914561c28540895b195428a4495897e125219cc6570d3d011e023833884f70a4413d447d871212b207ec47d01f91b5e315900682c308ec0b046cd8652164a347cf2104760e2c1b1868e84931844124418988f606220ecc0c503b11b2632d8b288d532b045a48a6d067a2cc234fc57d20ad0ef638583bd0c3d190e0608fa88c3712dc25a88a88bd70a3c42b45178b360bfe2c082fe88cb010407442a79c561dfa061c35708c900d606181c7039220cc06181c9038e145c0a58035027a0a9c1e083310cc6182c2f588e08c17137420d82cd1e3e035c071829e8bd7164c6c185bd11050a9e06181c9006a052c0e38517027a0f0447082a7115e216422d886e854f3b440a284dd073604f40a5836f0cd20a9a01ac4f10c1600d228bc6530cb2238c41984f111c1116e1ac851686970d7c1488dd4859b130c26e834b017a116a126c4810a1105261ad823907fe0b3430c87070d821bf415a824b049a3c0a09ec4dd027a17ac05e80b70a2205240dd45eb89ba04f408a8447029214440fc45c582d20aca061c0c302962284234c1c5123d030e0618669018622840e2891f09e2182a061c8a1018617140e2891f160a137430b839b1cb23e0c7988ed11ffa17dc23380d3028a11a40a484b104be130c83881150be6164c30d411586d604540d345c59142071401a891e85ff0a442e240f384720a4416640c39142071456684cd0c5e12dc48f860b006a1184061876d0ee61d7438084e320e22c0c8358c791359030e26680c30bd500d626e861518f613146fd8f19006a03cc17f460b89ba198c30584c506e637ec6e08f1905fe042408580f3052e00d430645e59596193c56841f9837e0d242f2845a835f07e40258047035d16a634f85a88c83238c32788da854f190415386428d4f0b7c13042d78a460b5a352c8db0caa2382351c48116291a7e11f8ef48d2b290c32a8a3c8d23136c31c84768d1f0aec13040758c2e01d2310cee10c411a2626d8fe48cdb0e347cf814b0cd70ccc1d740b1847a02c2310c6210b5111be74d846e8cc30f7c03b464d928a071447041e783ce08ba31ec5bd11c118de3258b2a87a30f4412d463589d23d2202dc38b04760d8c700852700b6162212dc25b04c918c625c84b7116117c624f85f10cda11b2293c2670a4e09820d5c41b035518b60148113016118ae315865b0cb22e22315cafd0caa2c0a314cb050c9e2bf2313c41b08da01cc7614621847e099a1f9c61704760fca30dc3c1066235ea153c5f90c2e13ac1538fd504ad186626586a089db099c132804b05bd13ae27484ed09d60a9c72f460f80d6388a306cf7b0a0117de2b980af08050f062fb83c1153518262408a268c0b3dd432145f7878222441888a4a8be7296458185db15cd17c624f869e8bdb40d47a983fc866f0cdc23a45eb8c6e2b6c2cf8a0881870e1466a40bb8176030a2f4ce3d00820ff22f0c5e114e5030e06181488bcb128405844238476179214bc02108460a5a2f2c36f1fcd173609f85cc8bc72ccc24088bc83570dbc24f842305c206ac061811a8bc32abc59a833d169d177e25a84b7124517762458fd8880f0ffc72e84068ba3176c48545cd826a00a22e5c9450caa250a2e3c38301961502047c48b0052023c71645c1845e087613082650a3608722dfc5bf11be195447245bf8c96193c46e45bd8bb623122ddc59b1181141e01182b311750cf6186833c827704ec78142c1858204ac28084ed0a0d16de466848116a116d601080f11f1d0ce674583390a0116ce80b8b6c8a7714ec14245b1846e40aa2d7c48f1ad5169e2658508814b04c408180a48b3b13b4782459185662ce22aac37d0aa915e61b7905c8adf1b943a8456d8cbe38522b5c38d03a1158e2be857f1361158608680c32135157e30c8e3e8abb03e4014455b8dba0aca24ac57d0811094e3ae861120ae399424a82528aaf132c59c455586f228ca2a9c4cb116d14561af85148aa3192c5bc454b89962cf21eec36507160f722a3c64b16ed08566c9821500e23c52053cdc1014e37ea2a0c59f090514f61c4832303a114ee07a807102a914e61ac8657052637520e0c5511c3a0f8403781c08a6f151419fc33f0ad114c612f8dfa867f147428d8500857b0e6c15e404980923a5a083cdb71cfa0d0419f80bd016e041a297c10f019a34f412f813f010e064a1a5c4dd0836130c0dd81bf08b605241a58f0e8a530dbc35142ff89ba) (q (ReplayFast.packedGroup 6 0xf600b855f002e00d4023805b099e236c36c803d10b205342f183ff099e067425b88e1118a1844005875b0ec61b5437f84270e150536391864c808f071c00b83bd008e229444f86ab1bf621340598581086e225a023c3bd002e238c6fd80b3006a005c02388db0b0210dc45e4047870e1aac26784b710ae213c1ff874d0b2e1dc43b9843f0cea1c04062841509c60f543748093008e084c0a6808b00ed0ef60e380170b82229444f88a30c02228c44f906b11320ef444b4601909a002c3ad86790e9a225a2e0c3dd0069157e0e388a08a4f3c0c45e44ad8e2e251a22bc6ed0ddd0dfe39586fd06fd08c6103823088831c8c4a243cd86de03046ef858906de08ec0608526872308ec00f42b58b020d6c14d8381096e0ffc81987130eda1b0437e82b50496102200bc1c9002d0dfe7818916802f005c23442e384860a1a14bc0d501b200a20f2c39106de08ec06083cd0abe149c24d4149951a31e44cb413b8c52335c32d8b8a81e3248439188ee802f00d41c58e150c8e07441bf81c5002e05246fd80b3008e3fd407890790aee12dc49884cb027503c60e2803506fe005c0a480471fea37ec0598dc11e320e2c70a864706ca046c0788edd052d011e6fd838b03a214ac1998047088105260e280350716385432f803d1fea0e2c70a837f0c8e0524326403d8872079200bc03506fe0e2c70a864703e200f46fd80b3002e3fd438a82ad04860a5e2628615096e0a5c263894309c61cac37e88f7126216047814017806a0e2c70a81f1007a005c0498213029a03641448285069a090c1718306807b191c32f862f0d12115c7fa89330de200f2220c017071607440498ce101120364144828521320f0e12185a486ff0e2c70a86ab00b6197a171c6010b4907961c581d10836130c846809300ea02dc67080d907860a2202dc3650476030402683f3003e1b4402d909b01e2079406c82e2854f07c429e823b0da1052647b810b8a4224c2049c365211a042c12f404d81821a3a01ec94519b6251a01ac04d115e00d401e838f09b605247fe81bd028a097c0a58755002e0d9409e815f0a22024c7e08647018a1bac076804d0d46110450b82a715522c444dc837f0996166c1488ea709c61c0435d446b8b360a44256444194c60d2e553833d1629052602688af049a013601a803d071e136c2208ffd037a052c0af8755028a14441d1804d06ca04f4076886f04be024c52186090d2a19b42908a1e809b00d401e84410296057c1d1838f09b606f40a285111ffa1d541b28fc1027a097c3238093009a23842e088da809b00d401e84410296057c1d184db071e3ff43aa81bd028a14441b2813d04be024c84d80fb018a01345c4814913b90c367e984e282932a345618b4b05360c341bf84cb0b360522026c035007a11040a5815f0746136c1c78ffd0eaa06f40a2851106ca04f412f8093213601340208fc10c8e03b4324857d0cda0a44005834b0ec616543a586450b92119c235855907f919b64d08997067a271a324c6a909961924290848116bd192637489c50a122652049c0930cd9170642c88bd0b360d2a079c37f09960ffc2cd80f28127024c0f285c0888311042e3c86f038a2402220c03d006a005c22045bf8b02171a220c5bf106600d401e85bf071e110430fcdbd1085110601a803d0b7e187c1c1819d071e238435288db08821922325c0b3194d192630888590df608e41af8e690015110625b80c120d6074484d830901f6220c37d85bd0881187e29e88428b7f00f401a8017038a16fc4a245c789321ac463e45bf806a00f40e285cb071e16fc2e386199b7a23aa2e3c9430afa244c485835d067a33dc499876320d642343578c9711ed16fe0e2842c88af106c261908d1f2601d2216c53d11d50a9e2968b2a807b00d401e852d007a113401a403d854e00f445742a7807a09360e2892a807b00d401e824d10e629040e289030a5a04f426e814b148e27ac07689fb0caa0cf4515424d807a00d4153864f085a052c0af80c5049a217c22b8864849b057c062814b09ba193c26680ed027a16fc296824c8b7f193c26684b70b2e1a8433a87710e5a40cc271848113dd09365108a19049a278a22bc38108ad10b601a803d054e10b441585bf1bf61aac05988470b02219421bc64f0e9a10dc78145bf807a10b44158035054e193c43885bf108e002c3ad86790e9a21922dfc42d007a21c401a882b054e41ac4338865077b15f40ce864f099a184c25b83ff05861db437e875d077910a638584290c3d10b60e2803d12010a9e43681c511fe1374296814b01da04f43258a3f13ea289419e89e6807b00d401e842d0a5a057c2df80c50b8e237c26e80ed119214b4472813d1182221c2cd82a70c31171e26685150a5a04f445d88bf0e1a21e2216c03d0c8200f42e388df106a133c21686ab10ba23042f0c29104720e0c1ff859b1a3510b601e85c711be239421685bb90ba16ec1a5442d807a171c47288df106a41ac46488c10afa133c25b80cb0c921c1c33a86fd0eba1cb4385861f085a138a2e3c03d0c8200f42f080230b321dc43a582ff0d3e20a42e3884e8d3f178483584b7099a008c3b9870109c63fd42e385e28bc300f441885c7117500f601a86db0a5a1c4437780350db61c440af80c5071a13740de814501da052c7fe852d096e04f412f85110b56178484d84cb1c7a) (ReplayFast.packedGroup 6 0x1240e284ac83f30dac6c2825d084a097c28881ad093a07e20dac4fd09fe034c0da829f022e0d0405e825f03b6107a078c55101e103de1b780c104ee0b82078c54716f5018e1b780c1066d01260e4804901e213c402480f1002e080c153806308fe132407b406389be0e6c7fe8f31096e269c57880d30b0631e456a876307fe148437f840900c602cc14f42a78092005c01382a70b1e137c076848f004e0e6c7fe8f310c2e0c6c069833b03d6426c05e82f5080a0bb4054433b89be03b47688f3107363f0423f84c906761c8c703858101c607446b2909b1996092c0ff8d368677189c4ee42a7802e012426f82a701da41b2153c0490636005c01384b7054e155c27142a78e561cb43ae874b0a5617dc0f289cf0a2e2dca078c203054e03c46fd80b3002e071448c847f099223bc25b891d0b020dfc27140f1802e071410182a7123211fc26480f0854f07140248017071e18a423f82a70676132422088f6854f012416a80170c52132423f81c5054e11fc26481c508810a9e25b88f911da0a9c47a433b8cba3e32176c0ad06190b561b2838f0c2e197463d8dc11bf6143c39782d51dc20964209835305da174a013c4df07363ff47688f310c2e0d9c013872f015a1162101c203067601240e28ffb06d203040d382bd123d0cee101801720d61aac57085f30b26123c3348d98840707140248017071e080c19d865b0c310cee0e286bf0cb60cea101c1f1038a080a153c6872075080e02486bf06c60e3c00b82a701820744835909b06763b4415e82f703fe080c2d484e904b50cee49b906b0c110cde7688f31002a02840d3430da04e3eaa17fc0c106de3b4483580150dcd0bd60ed8ed085c33fec14181a7093a0424288864c856b036c03084fd08e612742538143077e09b213bc0c106de3fec17081a709fa128c08482df1f490836060831f03c6376c13f823d03d60224106871e8093072402441e58b66262207bc9ad0e462c0a02dc5f50ef9012600b81e500923b7c5798b0108fe2b7c25b84e30e561bf41ff805b135e16043918f0320b22c1a02dc75d0d5641ac5838ae919ee106419b4049802e1c9413b865b0092132423f84b71716138c39586fd089a37ec05989df0b02016a024c65b071a0d945ba8b3d13a2160407b80db00c211cc744849d1e5a381471b8185016601c40398f0304160a1437f85751bde1d8c2d2858d18f2150c0248b7a81ef2dd44e88581167a28cc07b8517211a1d2405982f484ef0d0c29e84fd0712024c07b84c908fe2e2c22984b709c61cb43a5872b0eba1b944a585170e462d3a07bc4b716ea2cf407b89d114662d5c26582ff09020c320f2c4b7002e133413b81e5056a1054213847f09c61ca439586790e0a0cec2008a94884f2a5c2138a0300c22b5424e903305061db44d386fd0eba160463c8f0320b22bc2213c4cd096e008c2cc87710ee61d2c38082ff09c6269c8358062882b2b0457684010bea13bc091876f14ae19cc21c8dd715c90ad626684b7056a11fc0e284e3121a3fdc39442b5838a24620f2c277099a12dc00b82b509fa1054213847f09c61ca439586790e0a1d74011833b13fe036c23981e5028614c42a54427899a14541c48a02882b13f42668aed15b211fc3248a0701b611cc0f281431356097c3918dfb15fd0ad626684b7056a2bbc23f81c509c61ca439586790e0a0cec48b42b5838a247213bc4cd096e005c20a843704ee11fc27187290e5619e4382833b08022ab213bc017082a0714216865b071a0d9413b80db00c211cc2158e89093a3cb470281851c6e01c4039820b050a15d46f780850b4a150c051c65f0093140483c804901460ff213bc65b086e133425b84270c0215b43b98dc108721c0407d84e302fe09dc55a8b39056a29ea32dc38d01820a0c84d85b7893a07447fe8e37037910de26684b715822dc423f8169080110b626684b7085a11fc21b442d802e24da20ac1c5099a12dc00b842d09fa0e2404984150b6e11fc27187290e5619e438280230676287a2dbc017038a10b41c484fd012615b22d9cc79146115b626684b70b66138c3948679084d105620a8a3d08fe13343248b4688a737ec6e08715016e091412c81eb0c1910562668b370b6e1924516438981b606fa1a1c3890d5615b219dc61307fe165c6f48709082a114c19d8670825b036c1c6836304763c8474c812d0bc637c46f78343043e3e22326c1bb030a03a22e0d077153506fe1c981bf037212742e0451595aa192428a8063018a13fa324c4b70b8919162fa8d128c53071449b462788fe189c29089c70b4e265a313ca6f01fa2cca21bc169086d18264a2893301fa242a300c4b7099a109c3b687730eba1c04271827718f22dda2fbc9bd18f22cea2f1c0db203611ca2e0c4fd09fe050c12f8dcb01d201040d4454b95ba31e44d2452b98f2273221bc4011225109e2c88a2e877b13242a542e38cd2395a109c6c9159900d63278b28802f005c4578035049e071400b892a829b228432d88da80b73c0c5a640479e062b6a01ec5f705c6100a00bc01709ba018401a4017802e20cc00b81c7007a228401a86a500b6190201ec1c7099e005c01a804709b60e6401e805b0d560dcc2628dc11bf602dc0a6847920e2106c295811700ea189c2ff85d31dba100a0a6c89f109a160405984b709c61cac37e8f03112d016e1b3865d0855))) (q (ReplayFast.packedGroup 6 0xd7c52a8f991351041604b862f056e199423088d502f209e40f78b7f127612fc06381fd03ba2dac55c8b21020a10020f7c32d03ba24fc25f833903de1d6a0eec23b03b90cb62c78b21065a12fc19c875b0cf213846b88295137d0cb64eb8295106e2d0a13ccb7d012e18bc15b866508c209e425f857d06721d6c33c84e1143a18bc1498189000a35c213cc62f04f228e2155c0c10a22111c09b854082f3025c15b88d502f22df415582ff847613dc1b785790182069c1f98103052d0aae317866508c2163c5908408835304340d44179812e18bc15b846111aa05e45bf8a35055641ac7cc8b5914fe1dfc1a7875a85572dfc59082ab13a505e6317846102f2030417484d906fa03a406282ff06b215f4316849314390bfe1be8a39051a2d0a0bcc62f0cca1184309858f164205e417f819d06590bfe26c809b033a0df430983271afe10541cf83d705fe0f2431689e487af34f4087813303210f2651c89d715060f5c35643b9906e2d021b8c37d0dc50ade04b88d50d560ada13cc5ab031107ee6c587710d72166413c81fb046615641e4434f8cf20acc59f42b78c5e21046fa82638cce08aa0f7c67909c224ba0c4c599052635ca04bc09715ed03561b8823b04c6377c1cc86171f9e07bc1dc834e812f235406a841303122e1c5c08461012e107a0eec47303fa0e5c06d8131026e178c08983f2812f08ec1ac8cf70ec21b0c27b8097157e0d648358f9907222d7454281dd0bb60c2c15b4097840e11540b08327012d107e5c38b81147612bc5a2418983122df20f4c66907a506264bc841f013607a41b78f99079a062406084fb0256069a0f4c327040e3c94828856703d1107e36b841f052628da20fc66920d63e6420cc3511cdd0e9e1d3841887430e846b8441388262df2155c19d04720a3c1bc84bf0c220d5c22d90570a161d6c3b186d30d5e0aac73983d714fd104e06a841288330e946ab4415852a275c32b83a1874235fa209cb210b1e3eb4334840993aa0a546b843d7816634f21e9c4df07361b2a196c9f3065a410c1e983d6865b0cb46bf839f146e2e0c4ea84bf20ae192c69e43d79506264c821845b13c90f4e51b83550526399c36f875d19ee275c8318abc85ff2e0c4ea8a37097e0ce411c82fe82f30e046b840d58d560f4a04bc0d901aa025c01440cb819605e21e9cb7d11aa2d044ea83d307ae2e121f9c09b01d10f5e1cc8dfb1b8221041d883ff01b202cc2c0829516b612ec20489790e06082435985b105090f4e1ff83d3147627641ab85811bf621040598b5d18fa12ec7d043d389e2275451b827b127909ce2628dcd108208ae63d827304550e4e81c8a8487030a4c4a7437f8bea224219dc239051e3b02186c583061a31e219bcff918f10c367d1876285ff142c6be875a85db0d6424a829919ed0b862cc830085af0b5c2f5889e85af0a4c148884c851b16641ff828c854f18546e0843d055a3dec2da428d819610fa13dc4d70bc109b642f85f510d109761b58f9b0212097c0d640f7827a03da101c53b088907e612d834d05ad06261b783f282ab12fc19c411594ca196452740358092072456681c5023200d40118049002e0e3c49584df00c63b440308ffd1f62005420581eb0229048e1768244823300d4011801704060e6c26f82ff1da201847fe8fb1002a055415e80f50392008c0248017159a04561cd861706ca426c1a982451e8e0c3201ac023006a016c01a8023002e012427881b5163a2cb412e8a6280b73b4427e8f310286097c08a8510806b01240e481c5122a14f44734023851a012400b84cd004600d4091818903922b1c549847f09de016c6e08a4f083204645624189809200d40918023099a005c0e481c5158e2b2c48a847f1bf63c641c986ab036a02dc4d1907d03b6138c0dc84730e5203144fe86b504f5048e32985e4806b008c02480170406062458e838d08fe0d9c2668049006a07e43b7867304da124425a812308ba17d45534123823a048c0dc84f9154109b602481f90ee61c0423f84cd09c507e62008aa68313080c01180fd898a37ec35581b509fa0e2405b871504b202a4136860c804713340248017054e07240e28189158e359c48a8acf00462a4c20084ef024617d43b78a4f0ce610e46eb8ac4804711fc56584cd036a2b1407e84e3149e1ca415a8679004627f20c4c049054e133400b82e103f20cdc1bf847f06762c4455484ef0bea06245328439162d0cee25c84cd0cb60cec200840f13390dfe58f8aa30cb60e0458489b10e1237ac005433796362a9420084ef024617d43b78a610ce610e46eb8b1283f30b8402482a7099a005c0fc8b1f08fe06d41c48b1120de171450b41f983f2012417082a7066e11fc266853d07120cec011894c867712e40b44337854e133400b8343071226c42b1868d141d07e600b804905c20a9c58d8b2b097206d41a184fd07122c3458989b5142603f41598a610eda0c7414e81f90eba1292170c1c500920a9c2668017124a0b84487840109de048c2fa876f120e19cc21c8dd712450b864968929068623c4005875b0cf2008c1ee88fa854f193c31b405b8802048c02d428d80922cba12ec0fd162909361b0828c84070934024c1c90092191c101825d054e3f7409d42a7809218ac12ec20307a60122013d045004d080e101825d08d2012432383d684bb01240e285ca8407) (q (ReplayFast.packedGroup 6 0x11ba0cfc0351199062e2bf835f05c104ce013818b038e04cc49b418b95de04ce00b848b0a5d048e01a889a823337d400b4115812227a2079c6550e45010e14e836b021e34f409980428123024401380f3022a0cac48084cf021e3e6408c8a15131a1c8c23c819e8233191c0d14115804e24040e38a0881e702446fa8a428123009c2e3404f8252344a013c115009e009c4f4900d1411009e027811501e6005c04880270d2a03de01a886e81e7218402489fc8123008c437404f822a03dc10a839b09be04640e98fcd1e623b447fe80fd01a604c40eb809114b20f4c32e80f306c60c5408983af0246062c1fe804f07a103ce79880c51f9a2a1c537827114ca2934079899884e311ac4cb4119842a03dc13c801702320afc013c65d004d04661388655023109c6440804914c1085607b8a8f04f20a3407b8271042a0c544ab421585662a1c4cb8385042a11ac53282a712a90ace1c28a6d1322085452e42a786ce3792150c3bb05650a3607b82a084f303dc08a8a5884e32a3c3278a8683830d7c4cb40f781ba03da07ec1c11e663eaa07bc0f701f9048e26f839b1fda09c47d540f781ee005c2788f3101a60e6c26f8ffd024509c67f98ef681fb037407e421585220a320b6c5c102d903f608a82b701fa0a9c13c40fd856e008c4718023027a10e41c68dbd063203f4262848f202e085412e85ab01ae09c218cc13d03de10e4318901702d305a42834317909a0e1444f82d705190bae2908896856f008c45042a786da191c7a042798c8e0c6423041498802222209dc0230c81045608a813b13d1045609d82a702923cc40628379073a09e432386591cb2165408a84f1055629c44cc84cb07fe0ada08ac4f1022909e676881310736137c7fe81d314c629bc53d84f10556097c54689971cfa148423d8a76829304ec13c82a7027629bc265803902922a3c5318a7b10820acc25b844914ed052653782eb05661db4531875d05560522175c0390996299c53e8a910556266c391845b08f211ec1848a790222067a155c529050615e408184a105550afe53280491109046608c8882856f0a3c27342a78276072444142a18046220a146c4cd0b3216042e742798ca62a3a0a3c0d7028d04ee09d80dd10de012450a412380b607ac26f839b1ffa3b4400a840b1e620dac21c8faf02463f2209dc13b09e20e740f4839d0cd21b5c72c80350b2a236c4708539115d07be2648552827709e43558df5073a04ec0f7803511c507be1ce8667098204f40f78035119e405c24788910c0e17d46cd427981ee072413c86530cb20374472427981ba072413c885d11ca04f421c88d3119222cc23d8521118109e60e484cd04f212e4146813d0872214c428847b0b8a213a146c4b9099a072400b8439051a0acc3b687730eba1c0463c88ab076622a2146c017099a229c45b88b508f61c8a13cc4cd027a10e48378b550b8a22fa06ecdcd1a7a02f405b80dc84d317d420082bf1cd50116022846484a704dc78a41238c2e3cd40918352815b185c1c682eb05ee0eb41a980ad1f5508de2c78d2c8433341c67d82291a2907ee068828683e70d942f3418d812206342ae41bb84a61b7a06fc01301bd025604a808b005106164ad838112ed05ee1c3828c81f3152471283f700e2066206ec1d7093e12740de81bb068e035c288826901f1025e35580968087064404d8042814f08dc142409796fa025c06e8367207e029a06ec0dd12f1059604e848d0335037604b8367014e0cbc1d7837505e6191c6f2872f01362e144ea8a3703f624f2054cf3d1c96082a053c0970152029c1c68dbd12f100b60168f3a814f025c05380a9016a25e2053c9790152025c1948dbd03e61cbc1ba8647014e262c4ec88f3062e26ca053c097015207cc32383290e5e131412e88d5011216ac0fe80dd02ca029c0388233045a15641fb9085065a15dc47e83c50b8505960c2817b02ca32720c2ccb302c6342206ec2a1128102a64ea809701520e2c1d183671d120864127847304f20ccc6e081af058238dc0c28edd054e037210cc21915010a9e84c85a48433185404b836701520e2c6e0827905820d4c11b83a3170a08641ad80970a1e191c1d18b850c2624f455d819d1b0e0e1c6684279812e0d9c3b289788153025c15b80fd0152025c15b838d06ce19aa054c279012e0adc0fe838d11aa0d9c3b283b50c8e02a44c989b3131627644df899f09de403c4e58483018a057a054c09706ce0adc1c6876504f207f42d588d50c2a37046fd82c1016e0d4c12c80a90a020a9c7bd811701ae022478a8071146e0cb6148827102fa32aa15bc93d056e275218bc28d137d0ade51b8b2304f62d02150ca3b168a09ec59342798746025a12ac291087501d620d807483fb07f47f48a3a83f70a4411c81fa8457091412c87528433165c5a041fd8b32412a04bcaf71646275404b8b7c83df13140da84fd04ba08aa04bc0970b020a541dc8b84812f025c278893c812f0e740e18096835f0dcc2628c99035d077610c830683b30d1c1a682a1093505e611c828f0d8a1b0435786df04aa0c5c061410586b20c2c1299086818f1cd409c84c703b1025e59188d5012e18bc15b8461020a2bd457c817919ee1d6c33c81dd1236402c3168a05018e07f457584011531077604b862f056e11840828af915ea23540bc857d097e3ffc180417986ba) (ReplayFast.packedGroup 6 0x4fc2c18047010e164c2f9818c808f00e40838135027e04c463c87630dfe160c0b68fbf02223be4059804682db03cc57e4135820e2c0c0478134827f041c5664135820e2b345818039020e21046fd80b31f7e04c425b84e30e561bf425b8afd0b0220f456d41318992133c48c4107838e04c408340878222380c0438ef9079e02dc2e64131838e05b401c8135010e24cc0bc804302da04d40438593007206a40988583032504d6021803902da06a40bc81310b0604d409f825f1cfa164c4998193808617440c6c58f0cd236b2098c1790261021e0888489083636dc77c819503260d0405b8087031905e60b6808f9b8237ec1d880871e3202dc2e68103108202ac24585dd011e0f7c1fe80e30a6e0894330416d838e00e40d4819f02da044477c80b302f225120d4c039038e24aa0cfc84102db071c0b6408d91d60234489416d807224ac83a893702da00e4264844082db00e42ef8043035e37040818531010e37ec059890b0992138c39986770e5a1d2c1ab8943052a16042e485bf033e156448088eb02da244a0cfc3771a8505e663c85830ec61bfc781893082db0c9c118413180722512085c09b1e49041e01c88f6818f0e5418340a585360c2c1724039820e00e2027c355033d00e602780391da204c41cd84df1ffa3cc4278851104be043484d81e8809f0c6c01cc039054e00a402780c7021605b451380a5162a271c5b282a1166502961c68365014a3c64298851104a505b67df907d14021714569410b96ce031e01480270072031c0b68179021605e402780c702da12d401c82a708f6171456d83651bca25b20bcc0c7007241cc5a6802904ba009a0b6c029007228bc0148227004d031e25a804f00720a9c6e08f191bf6040c05b85130a22075c0dc8f1506ea3efc0b68b04809f00a40138039054e013c513820f20de031c0bc83150b8a26ea0bccb5304720a3c0fd8b3304f22ac2063cb6913922cd458c90730a41013e014802700720a9c126804f062a083c0d489c0809f0934014802700720a9c021828f0472083c2c9804f02f2092459c859f018e2ad2124d07304e9013e1ce866304720a3c1bc84b508f6013c13a828b0b8a2d2c2ed845b061a142c644824885172a9c58782798b3e031a13acb4d04bb169c5c7424d8052009c01c820f145e089e23d8a1f0b4e290a107c39d0086098a0fdc28f06aa0c2c0cf8b6908b62c620d4c4b50b8a169c4f04179851e0c2c6e780c316f6156c59d404f88f612d4027413784720a3c1aa830b02f2030c15c86df0bb238247ef85008053018423980db093a129c09b813104be0efc0d4802883e3010c4cb41c588f60ffc27187290e0a1c3c20b8fdb1cd5067e1858370809f0c2c02780c28233089c24b850882172ddc3bf875b0cf21642078c42f041d02a623d8508809f1b842714043808612d425b804f006a10e44544043809e00d40218833009e0aa4011831b056a0244333804f002e00d421c828b119d013e06e80430872013c23c852f20e9013e0278df50086251449580430215024615483610122008c05a80f10636093c744847303e210e480b848f006a02a430388e3119e0a2446d8d691b1e16e431940f18122010c066c0351065024680680431286010c04888f706560aa467e80cd01e213242074091a01a010c048832112890246021832b055233f4066809101e3112c23c9075013a3722048c2a919fa033426480910086251c13a8942809f23dc021c1c5038e046402180f1109a228c21c8017009e2252078c1c7008610e407881fb033e2b342908ada83f711e418b419f838e010c4d640f1808604640e38b02808704640e284cf03620aa40218023016a10e40f8858f002e405c247815311c22164078888f115a067c2c181291a1d03c6079883a80873ad4021404f95c20baa021c04f038e07144508119009e03c421c81c716062b9c02181c7135a2a6c18c8acd15de2b6c29784790a4103c602781c71609013e08c8439038a06c41548279004607ec00b9017091e013c07841fb87160c740fd824c8233071c0e2811904ba0c86154872f0cba0cac2878022863304a413441198232071c0e2825d9bea228208cc1c503620aa46fa8023098a10e40f8811904ba054c3039017091e036446782891a2606cc66e41978136065a18bc52f1f7d010e1908042862b273423d89c683f740a4331406b80d6408a0eac1d503f5013e30381530512013c44842e19156234463c8852857f0a2446742b78b4617f415242b38afa20f2153c4cd077905d66f581748417036c1cb820b050a150c1e1414982922292145c44b0c0e0a2424790171b350a261bf88e28487090c14540d19c320344144429d81b60e5c70c820b01a30a146f88def0a9a03420f6c23b06d207b2146c07301f9008e0668027004507260f581a68047008c0e4828d089610e424790171066238c0f881530c0e22440948644851b157c41941c9804607241c7861e839307240e38023114107264198023804607241c781c5006a191c7c685ca839307240e28049122904ce44a8317114903c60788035119d03360668133022a009c49b81c5051a3e64467428d926e07141469021126e07146fa828d90a62334455827b116d033609980170656033213cc32b20010336066810f1a7a02dc05e825f0b9a021c0c8427184720a442b7800a842b00d445541a39c2e)))) (q (q (ReplayFast.packedGroup 6 0x540218ea11b82002c00b803510f621f4443826910e9011e00e8039002e00d401380471e623b4427880c501ae0474052804f10a621a446888cd08d622da027c035002e07bc04680a3009e01ac23d88c310ce22d42358850814b13c429480ef010a3e42051c035115202a4458408584be14a41b786210c6a13b2027c8bf038a231a023c039004600d40138047009d01ae284872310a1013e00b8035202e123c33185930c7a3662023c03900461aac131401d8072013c00e80cd0072005c18d806108e6127414e906b211a024c1b28433001e3cb4035807100ce37bc042820b01450076027813f006a00e418d8473023a00748358439036a002c4408849110a221c43c8e3b10ed002e2c78665002e00d409a8119008e002c2bf875b1ae219e414a8122808f233444f88df014a2b0200ec061094e127423980db072e0c6c01c8017003a011c6e0811700d6199c41c404f8072033401c8035004e013c1ce838d20d6130c84680931f82074407681cb1e5a035c26f86990d363c5471a867f00e2197c07380ed09be12a40da8365071a00e40118017006a06bc16083330c0e0d4c117825901060fc415f800d194a32b40678cb8822300e401a88da820700d400b88df1e7e040a027c039002e013c30b8f3109be0e6c06980d7098613c40da829f09a23e4c7c8404f807241ac0da81370222199409980350b56013c45988df10e616ec472404f806a045416b8131009d045601a811510c504de01c906b026606d400b80351bf6370405980fb029221a442981371115052601c81b50046005c01a8148826700d40998860809f013c44741498cce0cc41e0828903e904fe01c80cc8247052409141359126239445180a511a1046642e8853109a0294425401d847600741014115802e00d44308871108e09b40ba8c788223005c01a88691136214c46881110aaa222c11c8583051e0412081c017006a07bc0b440278046009c41640cb9bee1684167406f8c7211c201cc03901960d8c08a82e901823e640d3856101d2040c08c865f071e074470d818f09ee0b7c03785ed04b60874818826482330bcc70a834909ed04563558038819704d409f816d15fa133c0ce80390d5603047cc82ff1c420a0c259836f034e045407d8acd02322c0c81d875b0e0a032c56d411994162804308857d207604643ad87630dfe101c4ff416d826a04fc48f4115949e241452d8a5714a60454528857d099e06741ff80cb0e0e1bf43ae842908e904fe09a81c7128600e435582ff038e24ac4808945095e24c206ac6170732023c7e780d5052e161c0ec8dd0826b0aac01c4123802e048a098c6510311049632b82ec80c70aac03140478032011a088c0170429034632a866e815741b47e5402980520e22047c0bf03d9023630d88d4810f18c446a40238552008a01ac15b006901de2f4811a80e712742f8404780420efa01cc0470a3e01dc4e3807713b601cc0438039099e067403b808d096a27744db86110efe15f43ad87630dfe101c4e0408d8a122772039c07713b6010c023808d08f201ca046c08d008e37041b28039099e12d403b804309c61ca40398679031e1cdc744898c811b011c02182d500ee277a043c07703e100e601c88f700ef011c03b832f12fa010c0238077065e021c23c80730b2625c4023832f0086011c0f9858f011a260c2bf800b0bb61d8c69d8d6d12ca25b437f824b1e050236021895680ef011c021808708f201cc04e836500723a240cc807712862d7c0ce847b150e2e2451e8b7106b618443bf8239070605040464077808e0d946d5808708f2011c1b28e89008601cc83780390cbe0bcc4758951130a062c4c14073813a0d9430a82d51b823c646fd80ab04e6023c08180b704be01cc192832f030e0eac160835304560a5c06883fd00ee152419f40739b82040c6fd825f015606bc04e819900e201cc1fe822d067e00b427a8500811b3a745604087811a011c043838f0072084447584cf12fa03cc4b2408d808e0234043838f0422260a083c6870c45021e0468087008e00e402183dd0b1e197c17981f311d6133c0838125022225f2092c35b0cbe122c6ca8d3904a2259c4bf85bf12a5041e021810708222a1a083ca89020e2992088c00b01e61d6c4b4894d0cf21412046c08f010f02340438111099e04943918b88824b02340238125071e08440888087099e03cc4c141258222133c0438723024a011c046811106ca2e345b98b6106320f645604125808e02341ee8111099e0d9404384b70b0203cc271872b0eba197c1798125026a28a409881e4826b1a344c3413193f20c645234111811a021c01c8441099224da083c0f3151902360218039008e021c0d7808d05aa24e4083811116e2011c02182d517162d7c18c8785158104461ad8dfb01660d9c25b85810b7e126427187730e561bf47818785022225d46d38a2e82230444558840116cd04461b381111b4e287a088c98506322562083ca871b8237ec1d880b305aa12dc2c0849909c61dcc39586fd1e0629a45478a77063235bc3468a4b0bde04541928302811b250c49b8dc11bf60ec405982d50b0212643b9894708020232043c087020e010c5318b15099e14245964107810e00e40218907124624b449284c90a11021e01c804712561e1458e8b15008e010c16a8b2f06322a9a023c107135a041c02181350c3a) (q (ReplayFast.packedGroup 6 0xac42d58d9680c3002404b861707360184768806306de030405d8145027a096c2758f9080c301840a38ed10a520dbc060814309d902ee0af852880c3002404b8f91012e18d47708007800e018403540078012025c18d846101b604c412780070246083c06e80bb0712092a05dc131001202ea06ec139049602ee19b81f0800f0c6c098857f06be091c004809708c2036c14a8007017618943b38677021a04e406e828f056a0ea2086c009012e0c6c23081310712043205dc4bf0231001e14a831b02620d7c004809708c20df400380bb026e05543b38677004e0ea20aac15504b102ee1be80ba800f0a540988009012e0c6c230866501b609ac0d8815b039a1a5c2c28e3b000e33620d6c4d90c59062e1d383a081eb03d40c6829304e5057e02582bc8263025c01a41218c8e025c16286d6821b071400d8123015a08c207ecd7301ea09cc00d8131031903d614882950275033e2308665019d03c602c807a81db3cc4069810d0a05033e0c28d7280c3018424e82828177016c06740ad8afe0d7c1bb8295061e1c7203bc097035100fe29182d2801301dc004838d09ba06f40a280ed1ffa057c296814b06ca0a742c7824f027a144412f803f034e06b402584a301ea03c47da82ad0b2634ec6b68da519860b1c6a7407780ee0e340048f9f029604f419981d080ef01dc1b2838d001213740de80bb034e03b4296814b1f3e15ac7e08ea303fe108c32f821d1f6a08ba03bc38d001213740de814502be00fc288404199ce05bc654403f808200fc84d4029815606ca004c38d06ca025c01481b509fa00240d381ad093a1cd480981bd01a602840a181eb0ad63f04025848f018a03f4056821d00ed00a60148f3101eb03147e0402981c60e341b281a70b6e06b2004c4fd00520d943b2838d017a097c06080b703b60bd400482a3048a13ec279860303b9031604b865e80130e341b280c5202606f407a800906a6128c79640c5871a0d9424e84a91c623cb202dc1b3004f010c188804f02b60a240e183a500ce09dc014805b037e01ac0968049018a009a051c18b0242028a0bcc0970cd1040e1cc823b01820dbc0818fba82c305d40bc829502c107de36b86690516029209fc13f0afa052203fc1f700fd0ae61a08ff08017002c1ac871c818b031426a833a8017002c1bd42b580160e4a158c00b1fd507f600581fc830b002c0c242ad80160d42153c00b05910a86005882e853b002c590428f80164102145c00b20850a260058fc484f3002c4f9427580162152139c00b131509c600588fc84db002c4354269801628e2131c00b16fd09760058b2484b3002c585425380162c8a128c00b090909360058a488497002c54c424980162af2118c00b157d08ae0058ae2844f002c511421580162d72109c00b1395083e0058aea8417002c5b741cd80160732102c00b124d080e005890883f7002c48d41f5801622720f9c00b15f107c60058ac883df002c4c941ed8016297a0f4c00b10fd07960058a7483b3002c52a41d780162a0a0e7c00b1509072e00581ce838f002c44641c5801623620dcc00b11ad06ce00588d4835f002c4cf41a98016275a0cfc00b11e5065600589be8327002c4d9418d801626a20c5c00b107d0626005897282f3002c4a441758016256a0b6c00b12f505a6005896282c3002c4bb415180162d0a0a6c00b12d505260058a10827f002c51a413b8016281209bc00b117104d6005892e8267002c535412d80162d02092c00b127d048e0058afa823b002c4a0411980162c9a08ac00b170d04460058a3a8037002c4ec40118022006c1024107820e41441b78102820f038c0b04103847635646ef40f78a3638e2079c00b16f9025e0058096819f1c243ba8677068903360d980a28153002c4c989d70342270a052c00b0b260d446c140a3801623a2037c4db00dd02460058418811b002c55d408787fe0492042c00b12f101ae00589d480cf002c49e404f80162a02024c00b146d011e0058b5a8087002c57b403980162b5a01ac00b1705009e0058b84802f0c8c66287648017005c005402386261d6a00ec06702a1005e00e80170746008c09d4017802e008e00e86ab0c8e09ca00ec4570c8e0bbc3154017842601240a6400b806a00e4011800b110600e401a8027010e010c00e400b806a00e4457801d007200d400584cf002e011c027806b0afa40ec3b188590dfe03cc80b908d0166149a035c8571e7e148445d4023807200d40118883006a00e44578039006a007400584cf002e011c027811101ee216413880f30166423480b404f808e0d7401c8035004e021c00584cf002e41ac80b85bd020d011e01c8035004e2382021c04d0121009e00e83a30072005c01a88cf006a00e44718039006a0074013800b008e14f4355804306ce3a24184888305622242023c039006a210a013c039006a22bc01c800b0d5612dc01a80f702061be4460827b10b9007601c80350abe002e00e800b0072033401c8017004e0c6c03084730052127409680151e5a010c7504027807200d400b81ef071a02340118027008e01ac7988ed1018a035c08e901709c61cac3ae8085009e0b82042c56b0a52196c07782f7010a3eaa035c039071a008c226804786ca18546e086ab055a38c42da85710c19002e01c80351066007401c8017008e0c6c03080db08e6127408e81bf0506) (ReplayFast.packedGroup 6 0x3dc098805b05160664721839505f60262098c0611b0235741378d4a817f02fc0134127804e025c087858e820f025c80040db81b6009a05fc0970b1d007e04b8589047e007a025c09702da03cc2be8168804f009c11680848073025c36e83b6804f025c0838027076e197c1c783af06c2049c02583f7017d009e0838559012e0a7403081790272354c6b88cc70316009c58181f1031a12fc63c87630dfe1d2c01c806101e61c2c0198ead0b85041e03080f3012e043c0bc8253020e05d40b6857d0741041e0878179012e1c7c00d8107022341ac0fb4107812e0e54083836f01820a0c133849d02ae08fc302410f812e3f8c6f340db812e18d479d40c3a04e18fa00dc13100860d64069809701e60184332801b01b607f4149811104e2030c09f83008037025c33281310086043c069813d00ce0184079809705fe006c2bf858f1ae1006e00d8141032904f60798043021e0a5409e80d300ce010c079829500c2043c098814105fe06520a0c35905861db43ae8cf705fe064a09ec2ff003504d604b8665026904e604b858f053a35fa087c0d3021d012e1168233009637f209bcf9504ca149471c4135830a036e2d580da825f0504750412b8836068a090c0e7034d046e11182ca8233119c3794117812e0a7207fc0310d3a3d9a072c0310d3a03fa06dc061056235ca052c3c106620292032c06502de057464d40b182de32d2054c06101e60a742c780f51ae102960a98d0a800f001c05480668103049408f824880f3030410e402f89f604ac7ea401da136423408d4003803a328406d8d2900f233e40b580a51a46039411a800305b20b6c6908efd005d000e00e8ca1014a348c0728d2b01b634a403c8cf900aa05ac00180810cf61a042d687191de20944690844b089e38646934003803a328406d8d2900f233e402a816b000600cc6928117089e02c208bc12f04a100be693802f108502960528d27003a328403c8cf900aa036c694816b07c63494019811708a2094409a871a822f039469580db1a520074650807919f205ac0528d2707c6349417c8d211cf634bc02a8e331dde112c09c868081cb02941f48d2680f3007465080db1a5203940bb818119ca01e469140e5803a32840728d27005e06ca072c0e507d234aa072c01d1942036c694855901ca34941fe81171e46339408c8d2102fa0be208cc01d1942036c694855900f2348c11a81811dfa06cc0a08e1880f3007465080db00f234a208bc559003a036c1fe853307c234c2072c0a501630f8c6934079830e01e2052c01d1942036c694802f00f305f40d9401d803a348c06d8d29013a05fc0d9401d813a0fac06d8d290116025c07280e7036603cc003816702e633e467280ef003a388c04a82f7095602c4052402f823234941f88079022e016469580db1a5204dc2278cf90896048403c815b030e33940178085045e020471983051a5e1cfc78541378232349402c815b01b634a41f8813682731c6412841379a5614d412886f707b504860ad80db024234a208cc03300b2056c3458118826b1a140404121854e34c208cc0db1a523b6c69783d500f20f1c1fe803300b2056c040867b1cc23b9c69885450a3a15a404b84630bf6134a06dc3f71a560fe465083ef1a4a0f9c69380590a6a036a08bc2350109044e03080970cd234ca076c25d01da0492087c04300ce070c0d9410d852e0902008c36f0021042604b83cc820b18e432f4101897e0aca057c4bb080d00f6057803c801300240dc40fd89aa04d2076c27b02a102fe0cd81710365011602580bf0089037e08986a6817f02fc08080de80c3025c03086d681bb054c1508d1481b700cc39040d782a60a8468040d58252083a030c64705de025c030803481a7001c07940d1880615cc12140c3897e052205dc0c31bce0e3c04b865f0175030e197808481770bcc042408f811e185c1cc8fcf052e035470f85a1079902b6094820a8153047c04640a5853a08da050c10f06d634f4168827f032202dc05e834700e2101203ec39903a9019667181631929018606880f2802f02146da8017018900961ae81c0802b02ac2478d10801307cc13181c3024a001e0048061000e025c00a8f310141005606b80d3002a0dac07181c8802b0024003806101ea025c00a86d700ca009413a8273031a07bc1bc831101520b3406980d7053a163c050811700fa339a012c009004a07640528097002a1b5c098814b04960cf4305822a804b0294098857f0012025c00a86d7000e018407a814b004a093405684bd0c160792012c14b04f20c4401281a10c16089a052c1310afe01940048097002a1b5c003806101ea07d413681e902960de411c8105038d019600a8061000e002404b81d3014100961bc82390376030a00ac009000e018407a8097053a163c00a866508c235c200ac0610012025c00380f5053a163c032815b012e3b4403e8ce7057a0054090802480fb3cc4069839b09be3ff404b80fb0082038414f86690dae0242032c09700c2163c14e8009000e03d40d881b3013a32a40e6869b0cfe02841cd84df1f9a03b4768828d1ffa1d546738d611a8a00bc032807c8143199423082b10b5603f2031c36904ca07e41304061855614a414180c1093a018413b813d1ff6042432680a1088d0186004800700c20aac83581b3012e1184332805b014a0cc40a5848f0156))) (q (q (ReplayFast.packedGroup 6 0x32f46608c8f02320fbc1f3800d016232ec299850d0076017c1ed86f51c1a03241e58cc302021b340a6402b803a039c032402989b6007c013800f012e163c1c581d1002e045c00180f32136423470284a1096600c40168ccd199216e46678639005200aa016c309005900de1568d9c805b04b42598117005a00da018c11700c200c431240378ec61bfc3858252805b12cc08b8061006e00c43128299005900c61af806a805b018425981170c4a1d84349875b0d8e128407d84db012e163c01380170c2200740698029005617bc31c806704a60234023819d09ae047c1738d011a2e3d9405781828057127c00e815b01a601cc1f38476805300740ad80d31d66183c077810d012a03a200fc01f0085009e035802701e60a440244027809201ac07980d3012e03b4035812d06be0184079859b1baa094a00fc0d300ce070c00ec1b3003a000c03080f3012e007c013829d0b1e05e46b88da90b723682013c01f003a3e64835800300c203cc04b8179055a164c0488da30b7236c200fc003012e007c17f8f9906de0304835862105d215e446581a7026e13cc2a7854d00fe0ff40c78232803f025c2c7829d003a018401e80970b1e0a7400e800300c203cc0b080f5013609ac00f81791b42331c041867d0cf619fc71a85ad0d363af40e58d53052a087c0d48193032a34fc7cb8086803f0074001810b00360e6430b809b012e08cc104827d081a0fcc1d880bd016e059420281f6803b06cc04b9021012e06cc05d858f053a147c1ce8593055a072c34d867f013a020c66140038006007404282250862000c00e8085044a041a001c027003e007404282250ace025c00d81f7000600ac26d84870255000e0bc8027003e000c03080d305420292013c0270052007404282250006018404b829d0b1e016c0bc8d7e8053007404282250071007e042801d040e007c0278027810a00741108026803f14f40424003803a1524001801f002e081c79d82ff02f2018404b816100ad007e001801f013a025c192802901760e7416c815b053a163c6ab8ca901061b3c3404029809202ec02e401f803a3dc4079801f004e03d200fc01d003e08940bc8f71013a056c0308113195e357401880830cfa38d47b38d770052357c1fa8d6b005a0f946bc82a71ac500b62b38003003a025c17e8463032e0bc2014c0970a32091c054401f82f200742a480611e7606140258d708007007c00180970cbe0e3c1088003003e025c32f838f1bc6007405d854901a601b410d802d1b8e01c414e851f055a34640668cde803f000c00e82f3001e085a001c01d00d2018400d861700ee08941108179000634d4050828a800700a4028800300f6006c03c8399003a01dc2b3806902b6018404b8e19003e327c686805901ca015468e407b81e6034c03d829503f60354125407b81a6067c0d781290425007e069801d00ee01e4104805102b203bc00f40559bf2030c2c5401f803a01dc112806907ee066a001c01d00ee01e4104801b00a2088411280290c2e01a40ad806101a6025c001801f02b203bc0bc8d5d19d238641578d63195e015405081d680ab018400e8221000603cc01880f10cfa015471a807d1ae1015600e80970101007e00e80770442000c00d807900a200a4034815b00c203cc04b8179195e341402a803100f6007c33e8e3500fa35c4040cdf90b3a110a03ec57b0afe077a03cc029009f03cc07a804e80a3007403b8221044a159c014801b00d2056c2a4806101e6025c26d802b02f2385c71280f5091617746578d5d00a201c400186b708c603fc6bb40778052018404b8161005a05e402bc29d1ae1013e0308097053a163c01ec1791ae100a600d801d0a92025c01482250206085a014c2ff005100ae0bc803c8053007403480f8803b0fec00e4027812e0dbc03c402580c205e402d83351ab9008e0bc8061041a190c0c280290b5d007e0698097024a02b4124401d81e6034c04b80270056007c0248365010a08a41918329065e01e40d9829d0b1e008c092807700ae09240eb8081033a0e0c0208c2705360d6c68080ef04aa3acc059801c80470ca4191861100c2034c033806b009e02340128253033a08e40118c7880bb03cc148806a80af03cc04b8077052209a200fc02b012e05e4054802700ba146c1b780c100ae007a02ec36f0182099402bc281034d00ae013808504520e4404b8035005601aa01ec399019500ae01380850452159c04c806101e615fc01e8d3f00c2331c6a9826b0062015c0308097212619f433d8e350b5a00ac1008d8d09ca14fc1f283ed03c200346c48d9505520bc40be81b71b5900f6079857f06be02142b380270ab2018404b8dc3018a05e407583ad0aca01f405a8287050a0d4c2ca863b0baa00f425884b300ba189205ac0850ace03140bc856500fa02d404b834d017e108426d85f90bae164c24383e908d902fe0428567004e02640628179065e159403e801706121564069809701ae0a840a981b3193633fc10c806502fa00c46878f65091e390468b81050839026628d80970132036c04b8f290b3a01f204cc51b012e02646fc858b0ae236bc00d4099812e1af400d4027804e146c0938099017e03dc00d40bf812e3ca405f40f78132009c28d809701b738e416e40bf812e167403e801a8133049c00d812701b608b40138097017e1c7c0bc804907ee) (ReplayFast.packedGroup 5 0x8c419e8214800f0074030834a8003000c000800500c203cc0f681cf02f604ca002c00301a60004079811d040608141ae80fd0c59000e00183950002003400e815b01a6025c1b780c1000a005c29e81d121361b44008906b0d060d3400385ff0d12394c0638045025d001e04b8001055a00740ad80d31d2a123c0558d1101460622002c003000200740ad8061012e05e417180050b260ab424780ab1b310016835800c80070004006801d02b6025c00183310221000e006838f1bce000400e815b06660e3c00284db001a0d8c06980c12136385400881ab1c4600bc0848755001a000c00382a504ae027c0f340078d220f9c03740058002003400e815b01a6025c15081530182074484d906b0d060ab400a4001803a056c00780130002061401280050026003c006801d02b6025c1718022800b004c00781350003000400681e30182001a000c0130002003c0068369003a056c00180970182190c00c800503c60c7c6ed8fe100c6096c00d83490c6a07ac292808903ce385c1fe85a920b6123a002c0190612004c007800d003a056c03080f301a6025c00481850042094c011857d097e0b8c6b8800b000a048c09d8599019d0086009800f030a00740ad8024803305e4009c02b004d001e0068369012e099415c803f04b50006007800d06d200740ad80d300260064010823d01be0004014847d029e00b42d582b1003a018407980970cbe001c68f402d80520064010800d06d2004c06f823d071e0aec6f34029801a08f41b480b91bb6003c00e815b030a04d479c8024804f043c006400f801a023c00d804d001b025c01a8117004e00740ad800301e6034c04b801f002e003c2c7800d0542054c06b80dd180216e468b865f0c7600a404984c3211a022c7968f93193610d40be8d0e805300740ad80ab091e343a006c097003e009c007865f003e009c1c58029016e003404984c300ea0364068400d805202cc013801f056e025c2c7838b03a2045c00e80f300d6003401684b3034a00c467380410ec6057407086af1a021d4408d80a6805b045c04b801f0b1e009c1c581d11e5a1a0c01b8d6c801b007c01380290c2e112c04b858f0716074408b80f3001a3cb401685b90d0600cc01bc02b055900ce04b858f022e00746d280e71f26330c0be81631b22117c68c402d8006025c0158593006d00ae1948084801b025c2c78117003a000c0d2800d19e605bc0738cbe801b007c013800f096600c43b186ff034a03cc05980970b1e0e2c0e88365022e00742dc802b01c604840168c9519ea334c029817d0c7233c400683ef07ce14cc6768cef006639c2016c117003a03cc04b817302de)) (q (ReplayFast.packedGroup 1 0x4001800d012e1af2000c0490006018407980d3012e0004092811504ba05ec0a84001803e000c006801d00c203cc002834320d600041ae8007035a) (ReplayFast.packedGroup 0 0x3e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24001 : (runProg 6 (evenMask 217) (s24001,get4 s24001 0) p24001).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6475 := (m.poolC false [23, 53] [60] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 63] [12] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h20 h60 h72 h78 h80 h88 h100 h103 h104 h120 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u14 := (R u78 Z671 78)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u102 := (R u104 (R u100 (R u72 Z2069 72) 100) 104)
  have u112 := (R u104 (R u100 (R u72 Z2074 72) 100) 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s24001 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4662 u60 60) u124 124),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z959 u20 20),Z5535,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u45 Z1886 45),Z6276,(R u45 Z1886 45),(R u45 Z1886 45)⟩,Z3045⟩,⟨⟨(R (R Z165 u20 20) u36 36),(R Z4987 u120 120),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1192,(R (R (R Z5644 u60 60) u112 112) u124 124),Z1192,Z1192⟩,⟨Z2255,Z6692,Z2255,Z2255⟩,Z3355⟩,⟨⟨Z483,(R (R Z5232 u60 60) u124 124),Z483,Z483⟩,⟨Z1408,(R Z5749 u120 120),Z1408,Z1408⟩,⟨(R u113 Z2518 113),(R Z7338 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3677⟩,⟨⟨Z585,(R (R Z5414 u20 20) u120 120),Z585,Z585⟩,⟨(R u29 Z1566 29),(R (R Z5865 u112 112) u120 120),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2750,Z7729,Z2750,Z2750⟩,(R Z4060 u20 20)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4726 u60 60) u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1019,(R Z5564 u103 103),Z1019,Z1019⟩,⟨(R u109 Z2121 109),(R Z6460 u88 88),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3180⟩,⟨⟨(R u100 Z187 100),(R (R Z5009 u60 60) u124 124),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R u93 Z1287 93),(R Z5673 u102 102),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2315 109),(R Z6794 u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3495⟩,⟨⟨Z519,Z5266,Z519,Z519⟩,⟨Z1442,(R (R (R Z5807 u102 102) u112 112) u120 120),Z1442,Z1442⟩,⟨(R u113 Z2552 113),(R Z7489 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3737⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z5451 u60 60) u124 124),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u16 Z1623 16),Z5968,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨Z2828,Z7836,Z2828,Z2828⟩,(R Z4234 u112 112)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4948 u20 20) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1082 93),(R Z5583 u120 120),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2182,Z6532,Z2182,Z2182⟩,Z3260⟩,⟨⟨(R u78 (R u72 Z287 72) 78),(R Z5035 u103 103),(R u78 (R u72 Z287 72) 78),(R u78 (R u72 Z287 72) 78)⟩,⟨Z1343,(R (R (R Z5702 u60 60) u120 120) u124 124),Z1343,Z1343⟩,⟨(R u109 Z2361 109),Z6874,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3564⟩,⟨⟨Z548,(R Z5306 u112 112),Z548,Z548⟩,⟨(R u93 Z1485 93),(R (R (R (R Z5829 u60 60) u103 103) u112 112) u124 124),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2591 49),Z7565,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3800⟩,⟨⟨(R Z776 u77 77),(R (R (R Z5485 u60 60) u103 103) u124 124),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6060,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2858,Z4326⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4968,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1142 u88 88),(R (R Z5621 u102 102) u120 120),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2222,Z6632,Z2222,Z2222⟩,(R (R Z3312 u120 120) u124 124)⟩,⟨⟨(R u72 Z380 72),(R (R Z5054 u60 60) u124 124),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1380,Z5732,Z1380,Z1380⟩,⟨(R (R Z2433 u103 103) u112 112),Z7165,(R (R Z2433 u103 103) u112 112),(R (R Z2433 u103 103) u112 112)⟩,Z3618⟩,⟨⟨Z568,(R Z5372 u20 20),Z568,Z568⟩,⟨(R u93 Z1527 93),(R Z5848 u120 120),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R (R Z2653 u20 20) u36 36) u60 60),(R Z7655 u88 88),(R (R (R Z2653 u20 20) u36 36) u60 60),(R (R (R Z2653 u20 20) u36 36) u60 60)⟩,Z3876⟩,⟨⟨(R Z907 u20 20),Z5508,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R Z1817 u103 103),Z6192,(R Z1817 u103 103),(R Z1817 u103 103)⟩,Z2991,(R (R Z4502 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4684 u60 60) u124 124),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z968,(R (R Z5539 u60 60) u124 124),Z968,Z968⟩,⟨(R Z1948 u40 40),Z6408,(R Z1948 u40 40),(R Z1948 u40 40)⟩,(R Z3049 u124 124)⟩,⟨⟨(R u72 Z173 72),Z4991,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R Z1197 u88 88),(R Z5648 u120 120),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2272,Z6705,Z2272,Z2272⟩,Z3375⟩,⟨⟨(R u78 Z491 78),(R Z5242 u112 112),(R u78 Z491 78),(R u78 Z491 78)⟩,⟨Z1413,(R (R Z5790 u102 102) u103 103),Z1413,Z1413⟩,⟨(R u49 Z2523 49),Z7349,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3684⟩,⟨⟨Z595,Z5425,Z595,Z595⟩,⟨(R u93 Z1580 93),(R (R (R Z5869 u60 60) u120 120) u124 124),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2781 u102 102) u120 120),Z7762,(R (R Z2781 u102 102) u120 120),(R (R Z2781 u102 102) u120 120)⟩,Z4080⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4922,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1030,Z5570,Z1030,Z1030⟩,⟨Z2144,(R Z6476 u88 88),Z2144,Z2144⟩,Z3207⟩,⟨⟨(R u65 Z226 65),(R Z5022 u102 102),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1307,(R Z5678 u102 102),Z1307,Z1307⟩,⟨(R u109 Z2320 109),(R Z6824 u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3506⟩,⟨⟨Z531,(R (R Z5281 u102 102) u120 120),Z531,Z531⟩,⟨Z1450,(R (R (R (R Z5811 u60 60) u102 102) u120 120) u124 124),Z1450,Z1450⟩,⟨(R u113 Z2556 113),(R Z7505 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3758⟩,⟨⟨(R (R u78 (R Z719 u77 77) 78) u80 80),(R Z5459 u112 112),(R (R u78 (R Z719 u77 77) 78) u80 80),(R (R u78 (R Z719 u77 77) 78) u80 80)⟩,⟨Z1628,Z5992,Z1628,Z1628⟩,⟨(R (R Z2836 u103 103) u120 120),Z7845,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩,(R Z4254 u20 20)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4953,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1101,(R Z5593 u112 112),Z1101,Z1101⟩,⟨Z2187,Z6552,Z2187,Z2187⟩,Z3266⟩,⟨⟨Z316,Z5041,Z316,Z316⟩,⟨Z1349,(R (R Z5720 u102 102) u112 112),Z1349,Z1349⟩,⟨(R u45 Z2383 45),(R Z6977 u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3574⟩,⟨⟨Z556,(R (R Z5322 u20 20) u112 112),Z556,Z556⟩,⟨(R u93 Z1490 93),(R (R Z5833 u103 103) u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2605 113),(R Z7577 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3827⟩,⟨⟨(R u16 Z796 16),Z5493,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R Z1733 u36 36),Z6080,(R Z1733 u36 36),(R Z1733 u36 36)⟩,(R Z2866 u40 40),(R Z4356 u120 120)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4973,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1147 u88 88),(R Z5626 u103 103),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2231,Z6648,Z2231,Z2231⟩,(R (R (R Z3316 u112 112) u120 120) u124 124)⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),(R (R Z5203 u20 20) u112 112),(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨Z1385,Z5737,Z1385,Z1385⟩,⟨(R u113 Z2506 113),(R Z7237 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3633⟩,⟨⟨Z573,(R (R Z5389 u20 20) u102 102),Z573,Z573⟩,⟨(R u93 Z1531 93),Z5852,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2676 u120 120) u124 124),(R Z7671 u88 88),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩,Z3880⟩,⟨⟨Z924,(R (R Z5518 u60 60) u124 124),Z924,Z924⟩,⟨(R u104 (R u100 Z1850 100) 104),Z6212,(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,(R Z2996 u124 124),(R Z4534 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4710 u60 60) u120 120) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z972,(R (R Z5554 u102 102) u112 112),Z972,Z972⟩,⟨Z1995,Z6428,Z1995,Z1995⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u72 Z178 72),(R (R Z4999 u60 60) u124 124),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1205,Z5652,Z1205,Z1205⟩,⟨(R u45 Z2298 45),Z6753,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3430⟩,⟨⟨(R u78 Z498 78),(R Z5253 u112 112),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1425,(R (R Z5794 u102 102) u103 103),Z1425,Z1425⟩,⟨(R u49 Z2528 49),Z7380,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3719⟩,⟨⟨(R Z612 u80 80),(R Z5435 u103 103),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1590 93),Z5886,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2785 u102 102),Z7824,(R Z2785 u102 102),(R Z2785 u102 102)⟩,(R (R Z4112 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4933 u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1039,Z5575,Z1039,Z1039⟩,⟨Z2156,(R Z6492 u88 88),Z2156,Z2156⟩,Z3216⟩,⟨⟨(R Z244 u77 77),(R Z5027 u102 102),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1322,(R (R Z5690 u60 60) u124 124),Z1322,Z1322⟩,⟨(R u109 (R Z2328 u77 77) 109),Z6832,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,Z3533⟩,⟨⟨Z539,(R (R (R Z5289 u60 60) u103 103) u124 124),Z539,Z539⟩,⟨(R Z1462 u124 124),(R (R Z5819 u103 103) u120 120),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u49 Z2576 49),(R Z7510 u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3763⟩,⟨⟨Z724,(R Z5475 u102 102),Z724,Z724⟩,⟨(R Z1654 u88 88),Z6012,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2841,Z7850,Z2841,Z2841⟩,(R (R Z4297 u20 20) u120 120)⟩⟩,⟨⟨⟨Z88,Z4959,Z88,Z88⟩,⟨Z1114,(R Z5600 u103 103),Z1114,Z1114⟩,⟨Z2199,Z6568,Z2199,Z2199⟩,Z3273⟩,⟨⟨(R Z325 u8 8),Z5045,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1354,(R Z5724 u102 102),Z1354,Z1354⟩,⟨(R u45 Z2393 45),Z7029,(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3586⟩,⟨⟨Z560,(R (R (R Z5337 u20 20) u60 60) u124 124),Z560,Z560⟩,⟨(R u93 Z1497 93),(R Z5839 u120 120),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2615 113),Z7625,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3854⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5498,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u100 Z1754 100),Z6120,(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R u113 Z2933 113),(R Z4406 u120 120)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4977,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1158,(R Z5630 u103 103),Z1158,Z1158⟩,⟨Z2238,Z6668,Z2238,Z2238⟩,Z3325⟩,⟨⟨(R u65 Z440 65),(R Z5213 u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1393,Z5741,Z1393,Z1393⟩,⟨(R u113 Z2510 113),Z7273,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3641⟩,⟨⟨(R u16 Z577 16),(R (R (R Z5400 u20 20) u60 60) u124 124),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u93 Z1535 93),(R (R (R Z5857 u60 60) u120 120) u124 124),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2714 113),(R Z7681 u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3884⟩,⟨⟨Z930,Z5526,Z930,Z930⟩,⟨(R u104 (R u100 Z1856 100) 104),Z6232,(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,Z3011,Z4546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4718 u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z985,(R Z5559 u103 103),Z985,Z985⟩,⟨(R u45 Z2084 45),Z6444,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u100 Z182 100),Z5005,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R (R Z1224 u8 8) u20 20),(R Z5658 u112 112),(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨(R u45 Z2303 45),Z6770,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3470⟩,⟨⟨(R u78 Z504 78),Z5262,(R u78 Z504 78),(R u78 Z504 78)⟩,⟨(R (R Z1438 u20 20) u60 60),(R Z5801 u102 102),(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u49 Z2532 49),Z7389,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3729⟩,⟨⟨(R Z616 u80 80),Z5441,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1594 93),Z5942,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2796,Z7831,Z2796,Z2796⟩,Z4210⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4941 u20 20),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u29 Z1044 29),(R Z5579 u112 112),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2175,Z6512,Z2175,Z2175⟩,Z3242⟩,⟨⟨(R u72 Z276 72),(R (R Z5031 u103 103) u112 112),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1330,(R (R Z5698 u112 112) u120 120),Z1330,Z1330⟩,⟨(R u45 Z2332 45),Z6846,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3540⟩,⟨⟨Z544,Z5302,Z544,Z544⟩,⟨(R u29 Z1473 29),(R (R (R Z5825 u60 60) u103 103) u124 124),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2587 49),Z7551,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3793⟩,⟨⟨(R (R Z771 u77 77) u80 80),(R Z5479 u102 102),(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R (R Z1658 u80 80) u88 88),Z6028,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,Z2847,(R (R (R Z4304 u20 20) u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4963 u60 60) u124 124),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1131,(R (R Z5605 u60 60) u124 124),Z1131,Z1131⟩,⟨Z2209,Z6588,Z2209,Z2209⟩,Z3280⟩,⟨⟨(R u72 Z332 72),(R Z5050 u112 112),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1360,(R (R Z5728 u103 103) u120 120),Z1360,Z1360⟩,⟨(R u45 Z2398 45),(R Z7117 u88 88),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3596⟩,⟨⟨Z564,(R (R (R Z5360 u20 20) u60 60) u124 124),Z564,Z564⟩,⟨(R u29 Z1504 29),(R (R Z5843 u112 112) u120 120),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2628,(R Z7639 u88 88),Z2628,Z2628⟩,Z3868⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5502 u112 112),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1788 u36 36),Z6152,(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2946,Z4428⟩⟩,⟨⟨⟨Z141,(R Z4983 u103 103),Z141,Z141⟩,⟨Z1170,Z5637,Z1170,Z1170⟩,⟨Z2242,Z6681,Z2242,Z2242⟩,Z3341⟩,⟨⟨(R Z455 u77 77),Z5220,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1400,(R Z5745 u112 112),Z1400,Z1400⟩,⟨(R u113 Z2514 113),(R Z7308 u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3649⟩,⟨⟨Z581,(R (R (R (R Z5409 u20 20) u60 60) u112 112) u124 124),Z581,Z581⟩,⟨(R u29 Z1555 29),(R (R Z5861 u60 60) u124 124),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2742,(R Z7687 u88 88),Z2742,Z2742⟩,Z4054⟩,⟨⟨Z934,Z5530,Z934,Z934⟩,⟨(R u104 (R u100 Z1862 100) 104),Z6256,(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,Z3037,(R Z4596 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4664 u60 60) u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z960 u20 20),Z5536,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R (R Z1920 u102 102) u103 103),Z6280,(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,(R Z3046 u124 124)⟩,⟨⟨(R (R (R Z166 u8 8) u20 20) u36 36),(R (R Z4988 u60 60) u124 124),(R (R (R Z166 u8 8) u20 20) u36 36),(R (R (R Z166 u8 8) u20 20) u36 36)⟩,⟨Z1193,(R Z5645 u112 112),Z1193,Z1193⟩,⟨(R (R Z2266 u36 36) u60 60),Z6696,(R (R Z2266 u36 36) u60 60),(R (R Z2266 u36 36) u60 60)⟩,Z3357⟩,⟨⟨(R u78 Z486 78),Z5234,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1410,(R (R Z5750 u60 60) u124 124),Z1410,Z1410⟩,⟨(R u113 Z2519 113),(R Z7340 u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3679⟩,⟨⟨Z589,(R (R (R Z5415 u20 20) u60 60) u124 124),Z589,Z589⟩,⟨(R u29 Z1567 29),(R (R (R Z5866 u60 60) u112 112) u124 124),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2754,Z7731,Z2754,Z2754⟩,Z4064⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4728 u60 60) u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1023,(R Z5567 u112 112),Z1023,Z1023⟩,⟨(R u109 Z2122 109),(R Z6468 u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3181⟩,⟨⟨Z194,Z5010,Z194,Z194⟩,⟨(R u93 Z1292 93),(R Z5674 u102 102),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2316 109),Z6802,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3498⟩,⟨⟨Z522,(R Z5278 u102 102),Z522,Z522⟩,⟨Z1444,(R (R (R (R Z5808 u60 60) u102 102) u112 112) u124 124),Z1444,Z1444⟩,⟨(R u113 Z2553 113),(R Z7501 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3738⟩,⟨⟨(R u78 Z714 78),(R Z5455 u102 102),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨Z1624,Z5980,Z1624,Z1624⟩,⟨Z2831,Z7841,Z2831,Z2831⟩,(R (R Z4242 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4949 u20 20) u60 60) u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1083 93),(R (R Z5584 u60 60) u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2183,Z6536,Z2183,Z2183⟩,Z3261⟩,⟨⟨(R u78 Z290 78),(R Z5038 u120 120),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1344,(R (R Z5705 u60 60) u124 124),Z1344,Z1344⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6875,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3566⟩,⟨⟨Z550,(R (R (R Z5307 u60 60) u120 120) u124 124),Z550,Z550⟩,⟨(R u93 Z1486 93),(R (R Z5830 u103 103) u112 112),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2602 113),(R Z7571 u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3816⟩,⟨⟨(R u16 Z783 16),(R Z5489 u112 112),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6064,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R Z2861 u40 40),Z4328⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4970 u102 102),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1143 u88 88),(R (R (R Z5622 u60 60) u102 102) u124 124),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2223,Z6636,Z2223,Z2223⟩,(R (R Z3313 u112 112) u124 124)⟩,⟨⟨(R u104 (R u72 Z383 72) 104),(R (R Z5055 u60 60) u124 124),(R u104 (R u72 Z383 72) 104),(R u104 (R u72 Z383 72) 104)⟩,⟨Z1381,(R Z5733 u112 112),Z1381,Z1381⟩,⟨(R Z2456 u40 40),Z7183,(R Z2456 u40 40),(R Z2456 u40 40)⟩,Z3619⟩,⟨⟨(R u16 Z570 16),(R (R (R Z5385 u20 20) u102 102) u112 112),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u93 Z1528 93),(R Z5849 u120 120),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R (R Z2654 u20 20) u36 36) u60 60),(R Z7659 u88 88),(R (R (R Z2654 u20 20) u36 36) u60 60),(R (R (R Z2654 u20 20) u36 36) u60 60)⟩,Z3877⟩,⟨⟨Z920,(R Z5513 u103 103),Z920,Z920⟩,⟨(R u104 (R u100 Z1845 100) 104),Z6196,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,(R Z2993 u124 124),(R (R Z4504 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z4698 u60 60) u112 112) u124 124),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z969,Z5540,Z969,Z969⟩,⟨Z1989,Z6412,Z1989,Z1989⟩,(R Z3050 u124 124)⟩,⟨⟨(R u100 (R u72 Z174 72) 100),Z4996,(R u100 (R u72 Z174 72) 100),(R u100 (R u72 Z174 72) 100)⟩,⟨(R Z1198 u88 88),(R Z5649 u120 120),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u100 Z2277 100),Z6708,(R u100 Z2277 100),(R u100 Z2277 100)⟩,Z3382⟩,⟨⟨(R u78 Z492 78),(R (R Z5244 u60 60) u124 124),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1414,(R (R (R Z5791 u102 102) u103 103) u112 112),Z1414,Z1414⟩,⟨(R u49 Z2524 49),Z7352,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3688⟩,⟨⟨Z601,(R Z5426 u112 112),Z601,Z601⟩,⟨(R u93 Z1581 93),(R (R (R Z5870 u60 60) u120 120) u124 124),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2782 u120 120),Z7789,(R Z2782 u120 120),(R Z2782 u120 120)⟩,(R Z4088 u102 102)⟩⟩,⟨⟨⟨Z35,Z4923,Z35,Z35⟩,⟨Z1031,Z5571,Z1031,Z1031⟩,⟨Z2147,(R Z6480 u88 88),Z2147,Z2147⟩,Z3208⟩,⟨⟨(R u65 Z227 65),(R Z5023 u102 102),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1309,(R Z5681 u103 103),Z1309,Z1309⟩,⟨(R u109 Z2322 109),(R Z6825 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3527⟩,⟨⟨Z533,(R (R (R Z5282 u60 60) u102 102) u124 124),Z533,Z533⟩,⟨Z1451,(R (R Z5812 u102 102) u120 120),Z1451,Z1451⟩,⟨(R u113 Z2557 113),(R Z7506 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3759⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u80 80),(R Z5460 u120 120),(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R u78 (R Z720 u77 77) 78) u80 80)⟩,⟨Z1639,Z5996,Z1639,Z1639⟩,⟨(R (R Z2837 u103 103) u120 120),Z7846,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩,(R Z4256 u20 20)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4954,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1107,(R (R Z5595 u60 60) u124 124),Z1107,Z1107⟩,⟨Z2189,Z6556,Z2189,Z2189⟩,Z3267⟩,⟨⟨Z320,(R Z5042 u112 112),Z320,Z320⟩,⟨Z1350,(R (R Z5721 u102 102) u120 120),Z1350,Z1350⟩,⟨(R u45 Z2384 45),Z7017,(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3575⟩,⟨⟨Z557,(R Z5326 u20 20),Z557,Z557⟩,⟨(R u93 Z1492 93),(R (R (R Z5835 u60 60) u103 103) u124 124),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2612 113),Z7587,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3829⟩,⟨⟨(R u16 (R (R Z798 u8 8) u14 14) 16),(R Z5494 u112 112),(R u16 (R (R Z798 u8 8) u14 14) 16),(R u16 (R (R Z798 u8 8) u14 14) 16)⟩,⟨(R Z1735 u36 36),Z6088,(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R u49 Z2895 49),(R (R Z4358 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4974 u112 112),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1148,(R (R Z5627 u103 103) u112 112),Z1148,Z1148⟩,⟨Z2235,Z6656,Z2235,Z2235⟩,Z3318⟩,⟨⟨Z406,(R (R (R Z5205 u20 20) u60 60) u124 124),Z406,Z406⟩,⟨Z1389,(R Z5738 u112 112),Z1389,Z1389⟩,⟨(R u113 Z2507 113),Z7241,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3635⟩,⟨⟨Z574,(R (R (R Z5392 u20 20) u103 103) u112 112),Z574,Z574⟩,⟨(R u93 (R u78 Z1532 78) 93),(R (R Z5853 u112 112) u120 120),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u49 Z2682 49),(R Z7672 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3881⟩,⟨⟨Z925,Z5520,Z925,Z925⟩,⟨(R u104 (R u100 Z1851 100) 104),Z6216,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,Z2997,(R Z4538 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4712 u60 60) u120 120) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z979,(R (R Z5555 u102 102) u120 120),Z979,Z979⟩,⟨Z1996,Z6432,Z1996,Z1996⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u72 Z179 72),Z5000,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1210,(R Z5654 u102 102),Z1210,Z1210⟩,⟨(R u45 Z2299 45),Z6757,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3434⟩,⟨⟨Z501,(R (R Z5255 u60 60) u124 124),Z501,Z501⟩,⟨(R Z1434 u20 20),(R (R Z5798 u102 102) u120 120),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u49 Z2529 49),Z7381,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3722⟩,⟨⟨(R Z613 u80 80),(R Z5438 u112 112),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1591 93),Z5890,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2786 u102 102) u120 120),Z7825,(R (R Z2786 u102 102) u120 120),(R (R Z2786 u102 102) u120 120)⟩,Z4116⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4934 u60 60) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1040 u88 88),Z5576,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z2159,Z6496,Z2159,Z2159⟩,Z3232⟩,⟨⟨Z247,(R Z5028 u102 102),Z247,Z247⟩,⟨Z1327,(R Z5693 u112 112),Z1327,Z1327⟩,⟨Z2329,Z6835,Z2329,Z2329⟩,Z3534⟩,⟨⟨Z541,(R (R Z5295 u60 60) u124 124),Z541,Z541⟩,⟨(R Z1463 u124 124),(R (R (R Z5820 u60 60) u103 103) u124 124),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u49 Z2577 49),(R Z7511 u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3764⟩,⟨⟨(R u16 Z729 16),(R (R Z5476 u102 102) u112 112),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R Z1655 u80 80),Z6016,(R Z1655 u80 80),(R Z1655 u80 80)⟩,Z2842,(R (R Z4298 u20 20) u120 120)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4960,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1117,Z5601,Z1117,Z1117⟩,⟨Z2203,Z6576,Z2203,Z2203⟩,Z3274⟩,⟨⟨(R u72 Z328 72),Z5046,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1355,(R Z5725 u103 103),Z1355,Z1355⟩,⟨(R u45 Z2394 45),Z7048,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3589⟩,⟨⟨Z561,(R Z5338 u20 20),Z561,Z561⟩,⟨(R u93 (R Z1499 u77 77) 93),(R (R Z5840 u60 60) u124 124),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u113 Z2616 113),Z7626,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3855⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5499 u112 112) u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1763 u102 102),Z6132,(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R u113 Z2934 113),(R (R Z4410 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4978,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1160,(R Z5631 u103 103),Z1160,Z1160⟩,⟨Z2239,Z6672,Z2239,Z2239⟩,Z3333⟩,⟨⟨(R u65 Z441 65),(R Z5217 u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1394,Z5742,Z1394,Z1394⟩,⟨(R u113 Z2511 113),Z7278,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3642⟩,⟨⟨(R u16 Z578 16),(R (R Z5403 u20 20) u112 112),(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u93 (R u78 Z1536 78) 93),(R Z5858 u120 120),(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u113 Z2719 113),(R Z7684 u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3885⟩,⟨⟨Z931,(R Z5527 u112 112),Z931,Z931⟩,⟨(R u104 (R u100 Z1857 100) 104),Z6244,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,Z3015,Z4548⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4720 u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z986,(R Z5560 u103 103),Z986,Z986⟩,⟨(R u109 Z2110 109),Z6448,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u72 Z184 72),Z5006,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u29 Z1255 29),(R (R Z5660 u60 60) u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2312 45),Z6774,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3471⟩,⟨⟨Z509,(R Z5263 u112 112),Z509,Z509⟩,⟨(R (R Z1439 u20 20) u60 60),(R (R Z5803 u102 102) u120 120),(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u113 Z2549 113),Z7390,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3732⟩,⟨⟨(R Z617 u80 80),Z5442,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1595 93),Z5956,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2797,Z7832,Z2797,Z2797⟩,Z4212⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4943 u20 20) u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1070 93),(R Z5580 u112 112),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2177,Z6520,Z2177,Z2177⟩,Z3245⟩,⟨⟨(R u78 Z281 78),(R (R Z5032 u103 103) u120 120),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1335,(R (R (R Z5699 u60 60) u112 112) u124 124),Z1335,Z1335⟩,⟨(R u45 Z2334 45),Z6851,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3542⟩,⟨⟨Z545,(R (R Z5303 u112 112) u120 120),Z545,Z545⟩,⟨(R u29 Z1475 29),(R Z5826 u103 103),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u49 Z2588 49),Z7558,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3794⟩,⟨⟨(R (R Z772 u77 77) u80 80),(R Z5481 u103 103),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6036,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2851,(R Z4308 u20 20)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4964,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1138,Z5606,Z1138,Z1138⟩,⟨Z2210,Z6592,Z2210,Z2210⟩,Z3284⟩,⟨⟨(R u72 Z334 72),(R (R (R Z5051 u60 60) u120 120) u124 124),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1368,(R (R (R Z5729 u60 60) u103 103) u124 124),Z1368,Z1368⟩,⟨(R u109 Z2420 109),Z7154,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3613⟩,⟨⟨Z565,(R (R Z5368 u20 20) u112 112),Z565,Z565⟩,⟨(R u29 Z1505 29),(R (R (R Z5844 u60 60) u112 112) u124 124),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2649 u36 36) u60 60),(R Z7640 u88 88),(R (R Z2649 u36 36) u60 60),(R (R Z2649 u36 36) u60 60)⟩,Z3873⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z5503 u60 60) u120 120) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1789 u36 36),Z6156,(R Z1789 u36 36),(R Z1789 u36 36)⟩,Z2965,(R (R Z4458 u60 60) u124 124)⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z4984,(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨Z1172,(R (R Z5640 u60 60) u124 124),Z1172,Z1172⟩,⟨Z2243,Z6683,Z2243,Z2243⟩,Z3351⟩,⟨⟨Z459,(R Z5226 u102 102),Z459,Z459⟩,⟨Z1402,(R Z5746 u112 112),Z1402,Z1402⟩,⟨(R u113 Z2515 113),Z7315,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3651⟩,⟨⟨(R u16 Z582 16),(R (R Z5410 u20 20) u112 112),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u29 Z1556 29),Z5862,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2745,Z7715,Z2745,Z2745⟩,Z4056⟩,⟨⟨Z936,Z5531,Z936,Z936⟩,⟨(R u104 (R u100 Z1863 100) 104),Z6260,(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,Z3038,(R Z4616 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4668,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z962,(R Z5537 u112 112),Z962,Z962⟩,⟨Z1943,Z6288,Z1943,Z1943⟩,(R Z3047 u124 124)⟩,⟨⟨(R (R (R Z167 u8 8) u20 20) u36 36),Z4989,(R (R (R Z167 u8 8) u20 20) u36 36),(R (R (R Z167 u8 8) u20 20) u36 36)⟩,⟨(R Z1195 u88 88),(R Z5646 u112 112),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R (R Z2267 u36 36) u60 60),Z6700,(R (R Z2267 u36 36) u60 60),(R (R Z2267 u36 36) u60 60)⟩,Z3359⟩,⟨⟨Z488,Z5236,Z488,Z488⟩,⟨Z1411,(R (R Z5751 u60 60) u124 124),Z1411,Z1411⟩,⟨(R u113 Z2521 113),(R Z7342 u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3680⟩,⟨⟨Z593,(R (R (R Z5416 u20 20) u60 60) u124 124),Z593,Z593⟩,⟨(R u29 Z1568 29),(R (R (R Z5867 u60 60) u112 112) u124 124),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2757,Z7732,Z2757,Z2757⟩,Z4065⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4730,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1024,(R Z5568 u120 120),Z1024,Z1024⟩,⟨Z2136,(R Z6472 u88 88),Z2136,Z2136⟩,Z3182⟩,⟨⟨(R u1 Z195 1),Z5011,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1293 93),(R (R Z5676 u102 102) u120 120),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2318 109),Z6804,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3500⟩,⟨⟨Z525,(R Z5279 u102 102),Z525,Z525⟩,⟨Z1445,(R (R Z5809 u102 102) u112 112),Z1445,Z1445⟩,⟨(R u113 Z2554 113),(R Z7502 u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3739⟩,⟨⟨(R u78 Z715 78),(R Z5456 u103 103),(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R u16 Z1625 16),(R Z5984 u88 88),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R (R Z2834 u103 103) u120 120),Z7843,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩,(R (R Z4244 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4951 u20 20),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1091,(R (R Z5585 u60 60) u124 124),Z1091,Z1091⟩,⟨Z2184,Z6544,Z2184,Z2184⟩,Z3263⟩,⟨⟨Z300,(R (R Z5039 u60 60) u124 124),Z300,Z300⟩,⟨Z1347,(R Z5718 u102 102),Z1347,Z1347⟩,⟨(R u109 (R u78 Z2365 78) 109),Z6876,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,Z3568⟩,⟨⟨Z551,(R (R Z5310 u60 60) u124 124),Z551,Z551⟩,⟨(R u93 Z1488 93),(R (R Z5831 u103 103) u112 112),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2603 113),(R Z7573 u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3823⟩,⟨⟨(R u16 Z784 16),(R Z5490 u120 120),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6068,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R Z2864 u40 40),(R Z4334 u102 102)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4971 u103 103),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1144 u88 88),(R Z5623 u102 102),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2224,Z6640,Z2224,Z2224⟩,(R (R Z3314 u112 112) u120 120)⟩,⟨⟨(R u104 (R u72 Z386 72) 104),Z5056,(R u104 (R u72 Z386 72) 104),(R u104 (R u72 Z386 72) 104)⟩,⟨Z1383,(R Z5734 u120 120),Z1383,Z1383⟩,⟨(R u49 Z2490 49),(R Z7203 u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3620⟩,⟨⟨(R u16 Z571 16),(R (R (R (R Z5387 u20 20) u60 60) u102 102) u124 124),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u93 (R u78 Z1529 78) 93),(R (R Z5850 u60 60) u124 124),(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u100 Z2664 100),(R Z7668 u88 88),(R u100 Z2664 100),(R u100 Z2664 100)⟩,Z3878⟩,⟨⟨Z921,(R Z5516 u112 112),Z921,Z921⟩,⟨(R u100 Z1847 100),Z6200,(R u100 Z1847 100),(R u100 Z1847 100)⟩,(R Z2994 u124 124),(R Z4520 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4700 u60 60) u112 112) u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z970,Z5541,Z970,Z970⟩,⟨Z1990,Z6416,Z1990,Z1990⟩,Z3051⟩,⟨⟨Z175,(R Z4997 u112 112),Z175,Z175⟩,⟨(R Z1199 u88 88),(R (R Z5650 u60 60) u124 124),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u100 Z2283 100),Z6712,(R u100 Z2283 100),(R u100 Z2283 100)⟩,Z3413⟩,⟨⟨(R u78 Z496 78),Z5247,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1416,(R (R (R Z5792 u102 102) u103 103) u120 120),Z1416,Z1416⟩,⟨(R u49 Z2525 49),Z7369,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3710⟩,⟨⟨Z605,(R (R Z5428 u60 60) u124 124),Z605,Z605⟩,⟨(R u93 Z1582 93),(R Z5871 u120 120),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2783 u102 102) u120 120),Z7790,(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩,(R Z4102 u112 112)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4924,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1036 u88 88),(R Z5573 u120 120),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z2150,(R Z6484 u88 88),Z2150,Z2150⟩,Z3209⟩,⟨⟨(R u65 Z232 65),(R (R Z5025 u102 102) u120 120),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1316,(R (R (R Z5684 u60 60) u103 103) u124 124),Z1316,Z1316⟩,⟨(R u109 Z2323 109),(R Z6827 u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3528⟩,⟨⟨Z534,(R Z5283 u102 102),Z534,Z534⟩,⟨Z1453,(R (R (R Z5814 u60 60) u102 102) u124 124),Z1453,Z1453⟩,⟨(R u113 Z2558 113),(R Z7507 u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3761⟩,⟨⟨(R (R u78 (R Z721 u77 77) 78) u80 80),(R (R Z5461 u60 60) u124 124),(R (R u78 (R Z721 u77 77) 78) u80 80),(R (R u78 (R Z721 u77 77) 78) u80 80)⟩,⟨Z1645,Z6004,Z1645,Z1645⟩,⟨(R (R Z2838 u103 103) u120 120),Z7847,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩,(R Z4260 u20 20)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4955,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1108,Z5596,Z1108,Z1108⟩,⟨Z2197,Z6560,Z2197,Z2197⟩,Z3268⟩,⟨⟨(R Z321 u8 8),(R Z5043 u120 120),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1351,(R (R (R Z5722 u60 60) u102 102) u124 124),Z1351,Z1351⟩,⟨(R u45 Z2385 45),Z7022,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3581⟩,⟨⟨Z558,(R (R Z5331 u20 20) u102 102),Z558,Z558⟩,⟨(R u93 Z1493 93),(R (R (R Z5836 u60 60) u103 103) u124 124),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2613 113),Z7614,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3830⟩,⟨⟨(R u16 (R (R Z799 u8 8) u14 14) 16),(R (R Z5496 u60 60) u124 124),(R u16 (R (R Z799 u8 8) u14 14) 16),(R u16 (R (R Z799 u8 8) u14 14) 16)⟩,⟨(R Z1736 u36 36),Z6092,(R Z1736 u36 36),(R Z1736 u36 36)⟩,(R u113 Z2921 113),Z4362⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4975 u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1154,(R (R Z5628 u103 103) u120 120),Z1154,Z1154⟩,⟨Z2236,Z6660,Z2236,Z2236⟩,Z3319⟩,⟨⟨(R u1 Z408 1),Z5209,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1390,(R Z5739 u120 120),Z1390,Z1390⟩,⟨(R u113 Z2508 113),Z7252,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3637⟩,⟨⟨Z575,(R (R (R (R Z5394 u20 20) u60 60) u103 103) u124 124),Z575,Z575⟩,⟨(R u93 Z1533 93),(R (R (R Z5854 u60 60) u112 112) u124 124),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2708 113),(R Z7679 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3882⟩,⟨⟨Z926,Z5521,Z926,Z926⟩,⟨(R u100 Z1852 100),Z6220,(R u100 Z1852 100),(R u100 Z1852 100)⟩,(R Z2998 u124 124),(R (R Z4542 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4714 u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z983,(R (R (R Z5556 u60 60) u102 102) u124 124),Z983,Z983⟩,⟨(R Z1998 u40 40),Z6436,(R Z1998 u40 40),(R Z1998 u40 40)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u100 (R u72 Z180 72) 100),(R Z5003 u102 102),(R u100 (R u72 Z180 72) 100),(R u100 (R u72 Z180 72) 100)⟩,⟨Z1216,(R Z5655 u103 103),Z1216,Z1216⟩,⟨(R u45 Z2301 45),Z6759,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3462⟩,⟨⟨(R u78 Z502 78),(R Z5259 u102 102),(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R (R Z1435 u20 20) u60 60),(R (R (R Z5799 u60 60) u102 102) u124 124),(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R u49 Z2530 49),Z7383,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3725⟩,⟨⟨(R Z614 u80 80),(R Z5439 u120 120),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1592 93),Z5902,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2787,Z7826,Z2787,Z2787⟩,(R Z4192 u20 20)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4936,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1041 u88 88),(R (R Z5577 u112 112) u120 120),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z2166,Z6500,Z2166,Z2166⟩,Z3234⟩,⟨⟨(R (R Z268 u8 8) u14 14),(R Z5029 u103 103),(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨Z1328,(R (R Z5695 u60 60) u124 124),Z1328,Z1328⟩,⟨(R u45 Z2330 45),Z6843,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3536⟩,⟨⟨Z542,(R Z5298 u112 112),Z542,Z542⟩,⟨(R Z1464 u124 124),(R Z5822 u103 103),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u49 Z2578 49),Z7521,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3765⟩,⟨⟨Z750,(R (R Z5477 u102 102) u120 120),Z750,Z750⟩,⟨(R (R Z1656 u80 80) u88 88),Z6020,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,Z2844,(R (R Z4300 u20 20) u120 120)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4961 u112 112),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1119,(R Z5603 u112 112),Z1119,Z1119⟩,⟨Z2204,Z6580,Z2204,Z2204⟩,Z3278⟩,⟨⟨(R u72 Z329 72),(R (R (R Z5048 u60 60) u112 112) u124 124),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1356,(R Z5726 u103 103),Z1356,Z1356⟩,⟨(R u45 Z2396 45),Z7100,(R u45 Z2396 45),(R u45 Z2396 45)⟩,Z3591⟩,⟨⟨Z562,(R (R Z5343 u20 20) u102 102),Z562,Z562⟩,⟨(R u29 Z1501 29),Z5841,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2617 113),(R Z7637 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3861⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z5500 u60 60) u112 112) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1765,Z6136,Z1765,Z1765⟩,(R u113 Z2939 113),(R (R Z4412 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4979,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1165,(R Z5633 u112 112),Z1165,Z1165⟩,⟨Z2240,Z6676,Z2240,Z2240⟩,Z3335⟩,⟨⟨(R u65 Z446 65),(R Z5218 u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1395,(R (R Z5743 u112 112) u120 120),Z1395,Z1395⟩,⟨(R u113 Z2512 113),Z7283,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3644⟩,⟨⟨Z579,(R (R (R Z5405 u20 20) u60 60) u124 124),Z579,Z579⟩,⟨Z1553,(R Z5859 u120 120),Z1553,Z1553⟩,⟨(R u113 Z2720 113),(R Z7685 u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3886⟩,⟨⟨Z932,(R Z5528 u120 120),Z932,Z932⟩,⟨(R u100 Z1858 100),(R Z6248 u88 88),(R u100 Z1858 100),(R u100 Z1858 100)⟩,Z3018,Z4549⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4722 u60 60) u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z988,(R (R Z5561 u103 103) u112 112),Z988,Z988⟩,⟨(R u109 Z2115 109),(R Z6452 u88 88),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3158⟩,⟨⟨(R u100 (R u72 Z185 72) 100),(R Z5007 u112 112),(R u100 (R u72 Z185 72) 100),(R u100 (R u72 Z185 72) 100)⟩,⟨(R u93 Z1281 93),Z5661,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2313 109),Z6775,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3489⟩,⟨⟨Z512,(R Z5264 u120 120),Z512,Z512⟩,⟨Z1440,(R (R (R Z5804 u60 60) u102 102) u124 124),Z1440,Z1440⟩,⟨(R u113 Z2550 113),Z7391,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3733⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5445 u102 102),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1606,Z5960,Z1606,Z1606⟩,⟨Z2803,Z7834,Z2803,Z2803⟩,(R Z4220 u102 102)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4944 u20 20) u103 103),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1076 93),(R (R (R Z5581 u60 60) u120 120) u124 124),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2178,Z6524,Z2178,Z2178⟩,Z3246⟩,⟨⟨(R u78 (R u72 Z284 72) 78),(R (R (R Z5033 u60 60) u103 103) u124 124),(R u78 (R u72 Z284 72) 78),(R u78 (R u72 Z284 72) 78)⟩,⟨Z1336,(R Z5700 u112 112),Z1336,Z1336⟩,⟨(R u45 Z2335 45),Z6864,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3543⟩,⟨⟨Z546,(R (R (R Z5304 u60 60) u112 112) u124 124),Z546,Z546⟩,⟨(R u29 Z1483 29),(R Z5827 u103 103),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u49 Z2589 49),Z7559,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3797⟩,⟨⟨(R (R Z773 u77 77) u80 80),(R Z5482 u103 103),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6040,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2853,(R Z4312 u20 20)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4965,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1139,(R (R Z5617 u102 102) u103 103),Z1139,Z1139⟩,⟨Z2212,Z6596,Z2212,Z2212⟩,Z3294⟩,⟨⟨Z343,(R Z5052 u120 120),Z343,Z343⟩,⟨Z1369,(R Z5730 u103 103),Z1369,Z1369⟩,⟨(R u109 Z2421 109),Z7156,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3614⟩,⟨⟨(R u16 Z566 16),(R (R (R Z5370 u20 20) u60 60) u124 124),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u29 Z1507 29),(R Z5846 u112 112),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R Z2651 u20 20) u36 36),(R Z7642 u88 88),(R (R Z2651 u20 20) u36 36),(R (R Z2651 u20 20) u36 36)⟩,Z3874⟩,⟨⟨Z883,(R (R Z5506 u60 60) u124 124),Z883,Z883⟩,⟨(R u100 Z1799 100),Z6184,(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R Z2967 u60 60),(R (R Z4460 u60 60) u124 124)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z4985,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1187,Z5642,Z1187,Z1187⟩,⟨Z2246,Z6684,Z2246,Z2246⟩,Z3352⟩,⟨⟨Z475,(R Z5230 u112 112),Z475,Z475⟩,⟨Z1406,(R (R (R Z5747 u60 60) u120 120) u124 124),Z1406,Z1406⟩,⟨(R u113 Z2516 113),Z7323,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3672⟩,⟨⟨(R u16 Z583 16),(R (R (R (R Z5412 u20 20) u60 60) u120 120) u124 124),(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u29 Z1557 29),(R (R (R (R Z5863 u60 60) u112 112) u120 120) u124 124),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2748,Z7725,Z2748,Z2748⟩,(R Z4057 u20 20)⟩,⟨⟨(R Z957 u20 20),(R Z5533 u102 102),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u100 Z1868 100),Z6268,(R u100 Z1868 100),(R u100 Z1868 100)⟩,Z3042,(R (R (R Z4640 u60 60) u103 103) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4680 u120 120),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z967,(R Z5538 u120 120),Z967,Z967⟩,⟨(R Z1945 u40 40),(R Z6404 u88 88),(R Z1945 u40 40),(R Z1945 u40 40)⟩,(R Z3048 u124 124)⟩,⟨⟨(R u72 Z172 72),Z4990,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R Z1196 u88 88),(R (R (R Z5647 u60 60) u120 120) u124 124),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u100 Z2270 100),Z6704,(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3373⟩,⟨⟨Z489,(R Z5238 u102 102),Z489,Z489⟩,⟨Z1412,Z5752,Z1412,Z1412⟩,⟨Z2522,Z7348,Z2522,Z2522⟩,Z3682⟩,⟨⟨Z594,(R Z5417 u20 20),Z594,Z594⟩,⟨(R u29 Z1569 29),(R Z5868 u112 112),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2778,Z7761,Z2778,Z2778⟩,Z4078⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4921 u20 20),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1025,(R (R Z5569 u60 60) u124 124),Z1025,Z1025⟩,⟨Z2138,(R Z6475 u88 88),Z2138,Z2138⟩,Z3195⟩,⟨⟨(R u65 Z221 65),(R (R Z5021 u102 102) u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1304,(R (R (R Z5677 u60 60) u102 102) u124 124),Z1304,Z1304⟩,⟨(R u109 Z2319 109),Z6809,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3505⟩,⟨⟨Z528,(R (R Z5280 u102 102) u112 112),Z528,Z528⟩,⟨Z1447,(R (R Z5810 u102 102) u112 112),Z1447,Z1447⟩,⟨(R u113 Z2555 113),(R Z7503 u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3756⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),Z5458,(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨(R u16 Z1626 16),Z5988,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R Z2835 u120 120),Z7844,(R Z2835 u120 120),(R Z2835 u120 120)⟩,Z4248⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4952,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1095,Z5586,Z1095,Z1095⟩,⟨Z2185,Z6548,Z2185,Z2185⟩,Z3264⟩,⟨⟨Z315,Z5040,Z315,Z315⟩,⟨Z1348,(R Z5719 u102 102),Z1348,Z1348⟩,⟨Z2382,Z6877,Z2382,Z2382⟩,Z3572⟩,⟨⟨Z555,(R (R Z5311 u60 60) u124 124),Z555,Z555⟩,⟨(R u93 Z1489 93),(R (R (R (R Z5832 u60 60) u103 103) u120 120) u124 124),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2604 113),(R Z7575 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3826⟩,⟨⟨(R u16 Z787 16),(R (R Z5491 u60 60) u124 124),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1712,Z6076,Z1712,Z1712⟩,(R Z2865 u40 40),(R Z4354 u120 120)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4972,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1145 u88 88),(R Z5624 u102 102),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2225,Z6644,Z2225,Z2225⟩,(R (R (R Z3315 u112 112) u120 120) u124 124)⟩,⟨⟨(R u104 (R u72 Z392 72) 104),(R (R Z5199 u20 20) u102 102),(R u104 (R u72 Z392 72) 104),(R u104 (R u72 Z392 72) 104)⟩,⟨Z1384,(R (R Z5735 u60 60) u124 124),Z1384,Z1384⟩,⟨(R u49 Z2505 49),(R Z7233 u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3632⟩,⟨⟨(R u16 Z572 16),(R (R Z5388 u20 20) u102 102),(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R u93 Z1530 93),(R (R Z5851 u60 60) u124 124),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u100 Z2670 100),(R Z7669 u88 88),(R u100 Z2670 100),(R u100 Z2670 100)⟩,Z3879⟩,⟨⟨Z922,(R Z5517 u120 120),Z922,Z922⟩,⟨(R u104 (R u100 Z1849 100) 104),Z6208,(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,(R Z2995 u124 124),Z4528⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4709 u60 60) u120 120) u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z971,(R Z5553 u102 102),Z971,Z971⟩,⟨Z1994,Z6424,Z1994,Z1994⟩,Z3105⟩,⟨⟨(R u100 Z176 100),(R Z4998 u120 120),(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z1203,(R (R Z5651 u60 60) u124 124),Z1203,Z1203⟩,⟨(R (R Z2291 u112 112) u124 124),Z6743,(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,Z3422⟩,⟨⟨(R u78 Z497 78),(R Z5249 u102 102),(R u78 Z497 78),(R u78 Z497 78)⟩,⟨Z1419,(R (R (R (R Z5793 u60 60) u102 102) u103 103) u124 124),Z1419,Z1419⟩,⟨(R u49 Z2526 49),Z7378,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3716⟩,⟨⟨Z607,Z5430,Z607,Z607⟩,⟨(R u93 Z1583 93),(R (R Z5872 u60 60) u124 124),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R (R Z2784 u102 102) u120 120),Z7821,(R (R Z2784 u102 102) u120 120),(R (R Z2784 u102 102) u120 120)⟩,(R (R Z4110 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4932 u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1038 u88 88),(R (R Z5574 u60 60) u124 124),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2151,(R Z6488 u88 88),Z2151,Z2151⟩,Z3211⟩,⟨⟨(R u65 Z233 65),(R (R (R Z5026 u60 60) u102 102) u124 124),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1321,(R Z5686 u103 103),Z1321,Z1321⟩,⟨(R u109 Z2325 109),(R Z6828 u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3531⟩,⟨⟨Z536,(R (R Z5287 u103 103) u112 112),Z536,Z536⟩,⟨Z1456,(R (R (R Z5815 u60 60) u102 102) u124 124),Z1456,Z1456⟩,⟨Z2575,(R Z7509 u88 88),Z2575,Z2575⟩,Z3762⟩,⟨⟨(R u78 (R Z722 u77 77) 78),Z5463,(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R (R Z1653 u80 80) u88 88),Z6008,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R Z2839 u103 103),Z7848,(R Z2839 u103 103),(R Z2839 u103 103)⟩,(R (R Z4280 u20 20) u102 102)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4958 u103 103),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1111,(R Z5599 u102 102),Z1111,Z1111⟩,⟨Z2198,Z6564,Z2198,Z2198⟩,Z3272⟩,⟨⟨(R Z324 u8 8),(R (R Z5044 u60 60) u124 124),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1353,(R Z5723 u102 102),Z1353,Z1353⟩,⟨(R u45 Z2386 45),Z7027,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3585⟩,⟨⟨Z559,(R (R Z5335 u20 20) u112 112),Z559,Z559⟩,⟨(R u93 Z1495 93),(R Z5837 u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2614 113),Z7624,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3843⟩,⟨⟨(R u16 (R (R Z803 u8 8) u14 14) 16),Z5497,(R u16 (R (R Z803 u8 8) u14 14) 16),(R u16 (R (R Z803 u8 8) u14 14) 16)⟩,⟨(R u100 Z1753 100),Z6096,(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R u113 Z2928 113),Z4378⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4976 u60 60) u124 124),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1155,(R (R (R Z5629 u60 60) u103 103) u124 124),Z1155,Z1155⟩,⟨Z2237,Z6664,Z2237,Z2237⟩,Z3320⟩,⟨⟨(R u65 Z434 65),Z5211,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1391,(R (R Z5740 u60 60) u124 124),Z1391,Z1391⟩,⟨(R u113 Z2509 113),Z7260,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3639⟩,⟨⟨(R u16 Z576 16),(R (R Z5399 u20 20) u120 120),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u93 (R u78 Z1534 78) 93),(R Z5855 u112 112),(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u113 Z2713 113),(R Z7680 u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3883⟩,⟨⟨Z927,Z5525,Z927,Z927⟩,⟨(R u104 (R u100 Z1855 100) 104),Z6228,(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,Z2999,(R (R Z4544 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4716 u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z984,(R Z5557 u102 102),Z984,Z984⟩,⟨(R Z2001 u40 40),Z6440,(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z181,(R Z5004 u103 103),Z181,Z181⟩,⟨(R (R Z1222 u8 8) u20 20),Z5657,(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨(R u45 Z2302 45),Z6766,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3469⟩,⟨⟨(R u78 Z503 78),(R Z5260 u103 103),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R (R Z1437 u20 20) u60 60),(R Z5800 u102 102),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u49 Z2531 49),Z7388,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3726⟩,⟨⟨Z615,(R (R Z5440 u60 60) u124 124),Z615,Z615⟩,⟨(R u93 Z1593 93),Z5926,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2795,Z7829,Z2795,Z2795⟩,Z4196⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4938 u20 20),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1042,(R (R (R Z5578 u60 60) u112 112) u124 124),Z1042,Z1042⟩,⟨Z2170,Z6508,Z2170,Z2170⟩,Z3235⟩,⟨⟨(R u78 (R u72 Z275 72) 78),(R Z5030 u103 103),(R u78 (R u72 Z275 72) 78),(R u78 (R u72 Z275 72) 78)⟩,⟨Z1329,Z5697,Z1329,Z1329⟩,⟨(R u45 Z2331 45),Z6844,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3538⟩,⟨⟨Z543,(R (R Z5300 u60 60) u124 124),Z543,Z543⟩,⟨(R u29 Z1471 29),(R (R Z5824 u103 103) u120 120),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u49 Z2579 49),Z7547,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3767⟩,⟨⟨Z767,(R (R (R Z5478 u60 60) u102 102) u124 124),Z767,Z767⟩,⟨(R (R Z1657 u80 80) u88 88),Z6024,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,Z2845,(R (R (R Z4302 u20 20) u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4962 u120 120),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1128,(R Z5604 u120 120),Z1128,Z1128⟩,⟨Z2207,Z6584,Z2207,Z2207⟩,Z3279⟩,⟨⟨(R u72 Z331 72),(R Z5049 u112 112),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1358,(R (R Z5727 u103 103) u112 112),Z1358,Z1358⟩,⟨(R u45 Z2397 45),(R Z7111 u88 88),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3595⟩,⟨⟨Z563,(R (R (R Z5349 u20 20) u60 60) u124 124),Z563,Z563⟩,⟨(R u29 Z1502 29),Z5842,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2626,(R Z7638 u88 88),Z2626,Z2626⟩,Z3866⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5501 u112 112),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1786 u36 36),Z6148,(R Z1786 u36 36),(R Z1786 u36 36)⟩,Z2942,Z4420⟩⟩,⟨⟨⟨Z139,Z4980,Z139,Z139⟩,⟨Z1167,(R (R Z5635 u60 60) u124 124),Z1167,Z1167⟩,⟨Z2241,Z6680,Z2241,Z2241⟩,Z3339⟩,⟨⟨(R u65 Z447 65),(R (R Z5219 u60 60) u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1396,(R (R (R Z5744 u60 60) u112 112) u124 124),Z1396,Z1396⟩,⟨(R u113 Z2513 113),Z7285,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3647⟩,⟨⟨Z580,(R (R (R Z5408 u20 20) u112 112) u120 120),Z580,Z580⟩,⟨(R u29 Z1554 29),(R (R Z5860 u60 60) u124 124),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2734,(R Z7686 u88 88),Z2734,Z2734⟩,(R Z3958 u120 120)⟩,⟨⟨Z933,(R (R Z5529 u60 60) u124 124),Z933,Z933⟩,⟨(R u104 (R u100 Z1861 100) 104),Z6252,(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,(R Z3023 u60 60),Z4550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4724 u60 60) u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1017,(R (R (R Z5563 u60 60) u103 103) u124 124),Z1017,Z1017⟩,⟨(R u109 Z2116 109),(R Z6456 u88 88),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3179⟩,⟨⟨(R u100 (R u72 Z186 72) 100),(R Z5008 u120 120),(R u100 (R u72 Z186 72) 100),(R u100 (R u72 Z186 72) 100)⟩,⟨(R u93 Z1286 93),Z5662,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2314 109),Z6778,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3491⟩,⟨⟨Z518,(R (R Z5265 u60 60) u124 124),Z518,Z518⟩,⟨Z1441,(R Z5805 u102 102),Z1441,Z1441⟩,⟨(R u113 Z2551 113),Z7394,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3735⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z5449 u112 112),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u16 Z1618 16),Z5964,(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨Z2807,Z7835,Z2807,Z2807⟩,(R Z4224 u103 103)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4947 u20 20) u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1077 93),(R Z5582 u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2179,Z6528,Z2179,Z2179⟩,Z3259⟩,⟨⟨(R u72 Z285 72),(R Z5034 u103 103),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1342,(R Z5701 u112 112),Z1342,Z1342⟩,⟨(R u45 Z2337 45),Z6869,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3547⟩,⟨⟨Z547,(R Z5305 u112 112),Z547,Z547⟩,⟨(R u93 Z1484 93),(R (R (R Z5828 u103 103) u112 112) u120 120),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2590 49),Z7560,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3799⟩,⟨⟨(R (R Z774 u77 77) u80 80),(R (R Z5483 u103 103) u112 112),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6052,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2855,Z4314⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4967,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1140,(R (R Z5620 u102 102) u112 112),Z1140,Z1140⟩,⟨Z2219,Z6600,Z2219,Z2219⟩,(R (R (R Z3311 u112 112) u120 120) u124 124)⟩,⟨⟨(R Z352 u103 103),(R Z5053 u120 120),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1370,(R Z5731 u103 103),Z1370,Z1370⟩,⟨(R u109 Z2424 109),Z7164,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3615⟩,⟨⟨Z567,(R Z5371 u20 20),Z567,Z567⟩,⟨(R u29 Z1509 29),(R (R (R Z5847 u60 60) u120 120) u124 124),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R (R Z2652 u20 20) u36 36) u60 60),(R Z7651 u88 88),(R (R (R Z2652 u20 20) u36 36) u60 60),(R (R (R Z2652 u20 20) u36 36) u60 60)⟩,Z3875⟩,⟨⟨(R Z906 u20 20),(R (R Z5507 u60 60) u124 124),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u100 Z1800 100),(R Z6188 u88 88),(R u100 Z1800 100),(R u100 Z1800 100)⟩,(R Z2970 u60 60),Z4492⟩⟩,⟨⟨⟨(R (R (R Z164 u8 8) u20 20) u36 36),(R Z4986 u112 112),(R (R (R Z164 u8 8) u20 20) u36 36),(R (R (R Z164 u8 8) u20 20) u36 36)⟩,⟨Z1190,(R (R Z5643 u112 112) u120 120),Z1190,Z1190⟩,⟨Z2249,Z6688,Z2249,Z2249⟩,Z3353⟩,⟨⟨(R Z480 u14 14),(R Z5231 u120 120),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1407,(R Z5748 u120 120),Z1407,Z1407⟩,⟨(R u113 Z2517 113),Z7327,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3675⟩,⟨⟨(R u16 Z584 16),(R (R Z5413 u20 20) u120 120),(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u29 Z1564 29),(R (R Z5864 u112 112) u120 120),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2749,Z7726,Z2749,Z2749⟩,(R Z4059 u20 20)⟩,⟨⟨(R Z958 u20 20),(R Z5534 u103 103),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u45 Z1873 45),Z6272,(R u45 Z1873 45),(R u45 Z1873 45)⟩,Z3044,(R Z4648 u103 103)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24001 ok24001)
