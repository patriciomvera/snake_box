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
private def s30751 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490139) (lf 1130538762238869612) (lf 57349)) (node (lf 99517413499013) (lf 1335408) (lf 99517413499013) (lf 99517413499013)) (node (lf 1581121) (lf 1144001175227056158) (lf 1581121) (lf 1581121)) (node (lf 16040960235) (lf 17046683724) (lf 16040960235) (lf 16040960235))) (node (node (lf 1122437) (lf 107212584894488) (lf 9076870017950147264524) (lf 1122437)) (node (lf 846771849111306380) (lf 9371729699350954491928) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 61029271330887) (lf 9298122878036193493036) (lf 61029271330887) (lf 61029271330887)) (node (lf 1135041812513980596) (lf 882790748243132424) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 99516071190675) (lf 783720904101576748) (lf 828752495148138532) (lf 99516071190675)) (node (lf 134702322573461) (lf 7895918118056491204636) (lf 134702322573461) (lf 134702322573461)) (node (lf 53332287348761) (lf 7084369478396991160372) (lf 53332287348761) (lf 53332287348761)) (node (lf 70926084087873) (lf 1098963531162615828) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 5972893705) (lf 1144014371850010678) (lf 1153049056546455600) (lf 5972893705)) (node (lf 516147) (lf 85769423798300) (lf 516147) (lf 516147)) (node (lf 139652943757470) (lf 9298122883533751631926) (lf 139652943757470) (lf 139652943757470)) (node (lf 3326257) (lf 138004682096688) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1597579) (lf 3178861) (lf 6124994647185017716744) (lf 1597579)) (node (lf 1035927981061849222) (lf 6420169582758764707864) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1614019) (lf 138549069316126) (lf 1614019) (lf 1614019)) (node (lf 139104127639725) (lf 17046683726) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 9887797121270128132100) (lf 774708756574732316) (lf 8707538824106122330132) (lf 9887797121270128132100)) (node (lf 91277957943850287122169894) (lf 9297978751853001097240) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 48933972369477) (lf 7084369475098456277038) (lf 48933972369477) (lf 48933972369477)) (node (lf 135805189939383) (lf 1107970729612066824) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 7822122132367603810436) (lf 963864884029186092) (lf 8781695104366632828964) (lf 7822122132367603810436)) (node (lf 65424767508519) (lf 9371720694350722990108) (lf 65424767508519) (lf 65424767508519)) (node (lf 778315) (lf 98963563315252) (lf 778315) (lf 778315)) (node (lf 3416479) (lf 1071941933532561430) (lf 3416479) (lf 3416479))) (node (node (lf 237595) (lf 1135014321366990912) (lf 9076843038133824847960) (lf 237595)) (node (lf 1466523) (lf 10469769244) (lf 1466523) (lf 1466523)) (node (lf 1892515) (lf 954868679756595264) (lf 1892515) (lf 1892515)) (node (lf 3350935) (lf 1153059505665212472) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074117765) (lf 3187075) (lf 7305658325498614562824) (lf 11074117765)) (node (lf 7046897701) (lf 711652309108768792) (lf 7046897701) (lf 7046897701)) (node (lf 14430036103) (lf 9297969755648862617644) (lf 14430036103) (lf 14430036103)) (node (lf 140203773452463) (lf 1135024762163822678) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 9961593105864873598982) (lf 107212853608476) (lf 8560027923010472411158) (lf 9961593105864873598982)) (node (lf 62125695688749) (lf 1143997876692156440) (lf 62125695688749) (lf 62125695688749)) (node (lf 134704738771093) (lf 9371810776238875213870) (lf 134704738771093) (lf 134704738771093)) (node (lf 114852675792889672121417788) (lf 1062934733606715404) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 87421443301511) (lf 95662612439086) (lf 8560118003799113007142) (lf 87421443301511)) (node (lf 135802102669463) (lf 98966515908636) (lf 135802102669463) (lf 135802102669463)) (node (lf 1728667) (lf 12080382004) (lf 1728667) (lf 1728667)) (node (lf 3195157) (lf 828753601303609382) (lf 3195157) (lf 3195157))) (node (node (lf 1302559) (lf 117660831105102) (lf 1302559) (lf 1302559)) (node (lf 12953559221) (lf 783713201681711134) (lf 12953559221) (lf 12953559221)) (node (lf 15906709733) (lf 9371909865326282195008) (lf 15906709733) (lf 15906709733)) (node (lf 3260743) (lf 1130538759554515012) (lf 3260743) (lf 3260743)))) (node (node (node (lf 9597689991) (lf 13087146019) (lf 8781478916191355863048) (lf 9597689991)) (node (lf 1417261) (lf 7895981166252251250712) (lf 1417261) (lf 1417261)) (node (lf 1908873) (lf 94563235102764) (lf 1908873) (lf 1908873)) (node (lf 1990771) (lf 139654889193596) (lf 1990771) (lf 1990771))) (node (node (lf 5570224147) (lf 107212987531294) (lf 9076770944255903072278) (lf 5570224147)) (node (lf 12282388627) (lf 117657945423896) (lf 12282388627) (lf 12282388627)) (node (lf 103366625961301253300994070) (lf 9371900848231422787630) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 141304358887647) (lf 747682760227078164) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 7896026205551489900678) (lf 98961281540148) (lf 1062950674377408560) (lf 7896026205551489900678)) (node (lf 4362543157) (lf 864776896805077020) (lf 4362543157) (lf 4362543157)) (node (lf 16980353181) (lf 963870381587398710) (lf 16980353181) (lf 16980353181)) (node (lf 3309861) (lf 1153059504457252902) (lf 3309861) (lf 3309861))) (node (node (lf 6510092317) (lf 1135023662652096579) (lf 6510092317) (lf 6510092317)) (node (lf 4228309039) (lf 864777994974527518) (lf 4228309039) (lf 4228309039)) (node (lf 7986798663) (lf 116554675683404) (lf 7986798663) (lf 7986798663)) (node (lf 3391829) (lf 1130537661385048152) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408225) (lf 1130538762775740532) (lf 77978150488493595035746308)) (node (lf 1026915284114751620) (lf 138551552344176) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 141300197744825) (lf 9298113863140357341214) (lf 141300197744825) (lf 141300197744825)) (node (lf 16040943787) (lf 117654187327566) (lf 16040943787) (lf 16040943787))) (node (node (lf 9597722763) (lf 89620398997528) (lf 8560036925811680657422) (lf 9597722763)) (node (lf 8707709974640019669132) (lf 7822230218754297856024) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12322920488879339945998) (lf 1135001672419639340) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 2023543) (lf 1130512367248523272) (lf 2023543) (lf 2023543))) (node (node (lf 117110136283283) (lf 819749701120606252) (lf 1044925280483147812) (lf 117110136283283)) (node (lf 101716973625493) (lf 9297870667660967264284) (lf 101716973625493) (lf 101716973625493)) (node (lf 1549291054346977304) (lf 100067638165556) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 141304291885248) (lf 747682760361295894) (lf 141304291885248) (lf 141304291885248))) (node (node (lf 101715094462613) (lf 105558351306816) (lf 1108016358136594480) (lf 101715094462613)) (node (lf 1007659) (lf 7896161312436369653788) (lf 1007659) (lf 1007659)) (node (lf 12987084341976450695256) (lf 1144014369366736950) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3473717) (lf 138005219033136) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1089541) (lf 3285391) (lf 8707538817509052563464) (lf 1089541)) (node (lf 2617548809) (lf 702645109988229144) (lf 2617548809) (lf 2617548809)) (node (lf 1613893) (lf 783720898263105580) (lf 1613893) (lf 1613893)) (node (lf 130307833233580) (lf 9298122900026426048596) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 10537246853) (lf 864780749122306076) (lf 8781397857995132813332) (lf 10537246853)) (node (lf 131403384971431) (lf 7896071238244798824472) (lf 131403384971431) (lf 131403384971431)) (node (lf 48933972254741) (lf 819750796135940142) (lf 48933972254741) (lf 48933972254741)) (node (lf 1112522164304265398) (lf 698136016963354636) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 7822230220957885309060) (lf 94568939651116) (lf 9076861023945032040484) (lf 7822230220957885309060)) (node (lf 93696104730989123407855654) (lf 7822203199355556839452) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 104576584825608356753915930) (lf 963869282075787316) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3547567) (lf 1130494776941264932) (lf 3547567) (lf 3547567))) (node (node (lf 1269907) (lf 116553870311491) (lf 9445840970003470270552) (lf 1269907)) (node (lf 9224227824150015983770) (lf 1134992876326748188) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1990851) (lf 12885540928) (lf 1990851) (lf 1990851)) (node (lf 3506497) (lf 1130512371275055172) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13221798021) (lf 3416479) (lf 8781397851398063046664) (lf 13221798021)) (node (lf 7046832137) (lf 711652310450946072) (lf 7046832137) (lf 7046832137)) (node (lf 13356277897) (lf 7896026213243641315372) (lf 13356277897) (lf 13356277897)) (node (lf 139654017663150) (lf 138552827412566) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 11745222791) (lf 13087506460) (lf 7969741119849947774998) (lf 11745222791)) (node (lf 4362477613) (lf 83570400542744) (lf 4362477613) (lf 4362477613)) (node (lf 9003002018649834406036) (lf 95665028431918) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9445872513900345131196) (lf 747682759824424974) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 118207768879239) (lf 95663954616366) (lf 8560262118987189125158) (lf 118207768879239)) (node (lf 9076653869361651925158) (lf 819740899189112860) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510321749) (lf 1144013269855240244) (lf 6510321749) (lf 6510321749)) (node (lf 3375389) (lf 891803996086911014) (lf 3375389) (lf 3375389))) (node (node (lf 999886538786652302) (lf 639043) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12685058221) (lf 9371729702649489375262) (lf 12685058221) (lf 12685058221)) (node (lf 16443613413) (lf 1144019866924875840) (lf 16443613413) (lf 16443613413)) (node (lf 3391821) (lf 1044943975603830854) (lf 3391821) (lf 3391821)))) (node (node (node (lf 11208351879) (lf 711652308504789016) (lf 8560262102494514708488) (lf 11208351879)) (node (lf 59926672416781) (lf 9297933715856727310360) (lf 59926672416781) (lf 59926672416781)) (node (lf 7181295691) (lf 11543347244) (lf 7181295691) (lf 7181295691)) (node (lf 16443662515) (lf 698136016694919176) (lf 16443662515) (lf 16443662515))) (node (node (lf 12013723795) (lf 954870333990141982) (lf 9076861016248450646038) (lf 12013723795)) (node (lf 31339638579237) (lf 1134990677303361560) (lf 31339638579237) (lf 31339638579237)) (node (lf 135804250415255) (lf 9298122879135705120814) (lf 135804250415255) (lf 135804250415255)) (node (lf 9445881521099197104318) (lf 1130504671472320532) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 13745439023113) (lf 13087703092) (lf 1062958370958917680) (lf 13745439023113)) (node (lf 106115288719541) (lf 9371810766343270563868) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510338127) (lf 1135007169977614390) (lf 6510338127) (lf 6510338127)) (node (lf 3326247) (lf 138001863180336) (lf 3326247) (lf 3326247))) (node (node (lf 1297089473536049176) (lf 14362001475) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 8523341871) (lf 864777997390446622) (lf 8523341871) (lf 8523341871)) (node (lf 15638257863) (lf 1144030862041055308) (lf 15638257863) (lf 15638257863)) (node (lf 3359063) (lf 1130533264412213352) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1335429) (lf 3514795) (lf 6124949611188743929864) (lf 1335429)) (node (lf 3691372583) (lf 16912449603) (lf 3691372583) (lf 3691372583)) (node (lf 1153027620231151800) (lf 9371909846634584522782) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 62129722712141) (lf 1144031961552699470) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 13624270987) (lf 10201096216) (lf 1152999578522746894) (lf 13624270987)) (node (lf 26941189349391) (lf 98966247473176) (lf 26941189349391) (lf 26941189349391)) (node (lf 5839167571) (lf 138550008840236) (lf 5839167571) (lf 5839167571)) (node (lf 13798700558169410289718) (lf 1044920334828765192) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 99516071190661) (lf 878307491996762156) (lf 1107975676205858852) (lf 99516071190661)) (node (lf 6936804533563976614036) (lf 774704902915325980) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14564384921) (lf 7822284277342989189172) (lf 14564384921) (lf 14564384921)) (node (lf 3162371) (lf 1130504671606538262) (lf 3162371) (lf 3162371))) (node (node (lf 101715094446217) (lf 105559559266368) (lf 9002983986652628320312) (lf 101715094446217)) (node (lf 1548459) (lf 9298113862040845713436) (lf 1548459) (lf 1548459)) (node (lf 1892581) (lf 105558351380544) (lf 1892581) (lf 1892581)) (node (lf 3424567) (lf 1130512370469748792) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1409392645) (lf 3482023) (lf 6789140484234552836104) (lf 1409392645)) (node (lf 7046832167) (lf 702645112269930520) (lf 7046832167) (lf 7046832167)) (node (lf 14295801989) (lf 95669054717996) (lf 14295801989) (lf 14295801989)) (node (lf 1957999) (lf 1144030862041153620) (lf 1957999) (lf 1957999))) (node (node (lf 774704907278172292) (lf 85767142006812) (lf 1098959680723877908) (lf 774704907278172292)) (node (lf 855780147877691534) (lf 9298023787849274884120) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 102762089264516544363790356) (lf 864786791067549742) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2072827) (lf 1130494775330652172) (lf 2072827) (lf 2072827))) (node (node (lf 47830836387863) (lf 13087637548) (lf 828753594659766310) (lf 47830836387863)) (node (lf 93696104730988573316399126) (lf 95667980976156) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 2056413) (lf 1135006070466002996) (lf 2056413) (lf 2056413)) (node (lf 3227913) (lf 882795697320525860) (lf 3227913) (lf 3227913))) (node (node (lf 85837127663780156267462668) (lf 7516815427) (lf 9445831971600308535400) (lf 85837127663780156267462668)) (node (lf 4362575901) (lf 9372080982320913285148) (lf 4362575901) (lf 4362575901)) (node (lf 7315726437) (lf 954868680561950784) (lf 7315726437) (lf 7315726437)) (node (lf 3195205) (lf 1044942876092203076) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1543577607) (lf 3539325) (lf 972852292208689160) (lf 1543577607)) (node (lf 3154468875) (lf 9371657641756916432920) (lf 3154468875) (lf 3154468875)) (node (lf 15638143175) (lf 864785691690139692) (lf 15638143175) (lf 15638143175)) (node (lf 62129856946225) (lf 138546787516512) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 783713206178758790) (lf 774706001822973982) (lf 1062931982679670806) (lf 783713206178758790)) (node (lf 11216124835161333678124) (lf 7896161310237346398232) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1761367) (lf 963865983540903982) (lf 1761367) (lf 1761367)) (node (lf 2089087) (lf 882790748645785614) (lf 2089087) (lf 2089087))) (node (node (lf 100615985488007) (lf 13087653934) (lf 9003056034351061729318) (lf 100615985488007)) (node (lf 9076653868811560468630) (lf 819740900531290140) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6241820749) (lf 864791189114060854) (lf 6241820749) (lf 6241820749)) (node (lf 3490077) (lf 1044926383417786406) (lf 3490077) (lf 3490077))) (node (node (lf 2080612377) (lf 139646433083459) (lf 2080612377) (lf 2080612377)) (node (lf 16980091053) (lf 810734800788160542) (lf 16980091053) (lf 16980091053)) (node (lf 16443547813) (lf 138551351017536) (lf 16443547813) (lf 16443547813)) (node (lf 3539277) (lf 1130534361642156102) (lf 3539277) (lf 3539277)))) (node (node (node (lf 13356032135) (lf 783709902542848024) (lf 9003056017858387312648) (lf 13356032135)) (node (lf 90673421238059478307651596) (lf 783709903146827800) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 42336231399437) (lf 94564443078700) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007157) (lf 738675560167014408) (lf 2007157) (lf 2007157))) (node (node (lf 1220629) (lf 86868935335966) (lf 6789149506826970382372) (lf 1220629)) (node (lf 93089501971846011145191444) (lf 1143997876692451352) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 8191327264458147414166) (lf 1135002771931267118) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 70927023841377) (lf 1130512368053829652) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 5972893719) (lf 100060793167926) (lf 1071975465952673840) (lf 5972893719)) (node (lf 105565532897460) (lf 85768350040092) (lf 105565532897460) (lf 105565532897460)) (node (lf 8523604055) (lf 1144014369366589494) (lf 8523604055) (lf 8523604055)) (node (lf 3457325) (lf 138003205521456) (lf 3457325) (lf 3457325))) (node (node (lf 417827) (lf 13087146080) (lf 417827) (lf 417827)) (node (lf 12953575583) (lf 963857187447865374) (lf 12953575583) (lf 12953575583)) (node (lf 16040911015) (lf 1144031961552699468) (lf 16040911015) (lf 16040911015)) (node (lf 3490135) (lf 1130537662458789992) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1335431) (lf 3309923) (lf 639585917098639368) (lf 1335431)) (node (lf 100617059360903) (lf 17047249022) (lf 100617059360903) (lf 100617059360903)) (node (lf 565315) (lf 1144001175227203614) (lf 565315) (lf 565315)) (node (lf 68727060930605) (lf 139646433230926) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 42333143932933) (lf 1144021517937393688) (lf 8707908115977032499214) (lf 42333143932933)) (node (lf 61026184060943) (lf 7896026202248525037592) (lf 61026184060943) (lf 61026184060943)) (node (lf 14295916691) (lf 810743596881182766) (lf 14295916691) (lf 14295916691)) (node (lf 140204310421687) (lf 1071941932593037320) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 117108525670533) (lf 107213927055404) (lf 9445561718239270469668) (lf 117108525670533)) (node (lf 9002857884217955877012) (lf 774704904257503260) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 761939) (lf 105565196386356) (lf 761939) (lf 761939)) (node (lf 3260675) (lf 1044920335768289302) (lf 3260675) (lf 3260675))) (node (node (lf 972878684850667668) (lf 12885450816) (lf 9445840952411284226104) (lf 972878684850667668)) (node (lf 1564843) (lf 117658213859356) (lf 1564843) (lf 1564843)) (node (lf 1876131) (lf 105560633081920) (lf 1876131) (lf 1876131)) (node (lf 3391803) (lf 1062950677531951160) (lf 3391803) (lf 3391803)))) (node (node (node (lf 10000343173) (lf 3252619) (lf 9002749773083725561864) (lf 10000343173)) (node (lf 3825606693) (lf 6346391613663047041048) (lf 3825606693) (lf 3825606693)) (node (lf 56630687948871) (lf 7896017206044386557996) (lf 56630687948871) (lf 56630687948871)) (node (lf 62129856700463) (lf 139652204838996) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 43433863667727) (lf 89620667432988) (lf 9445795896623801139220) (lf 43433863667727)) (node (lf 1071961176664227982) (lf 963853888912982040) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 102762974726248130400518164) (lf 864786792409727022) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2072701) (lf 882790748511567884) (lf 2072701) (lf 2072701))) (node (node (lf 84023517546404981246148614) (lf 1144021519279570988) (lf 1071947978161651750) (lf 84023517546404981246148614)) (node (lf 105015777091751) (lf 810733700068573212) (lf 105015777091751) (lf 105015777091751)) (node (lf 2056415) (lf 9371900851529957670964) (lf 2056415) (lf 2056415)) (node (lf 3260685) (lf 1071946881670430756) (lf 3260685) (lf 3260685))) (node (node (lf 990878240020267148) (lf 138551552344140) (lf 9445831973799331790956) (lf 990878240020267148)) (node (lf 8389107765) (lf 774706003769131038) (lf 8389107765) (lf 8389107765)) (node (lf 7315693637) (lf 963875879816708160) (lf 7315693637) (lf 7315693637)) (node (lf 3342661) (lf 1071964473856475204) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4764852231) (lf 3441023) (lf 1098953083654111240) (lf 4764852231)) (node (lf 15772000427) (lf 7084324427007554584600) (lf 15772000427) (lf 15772000427)) (node (lf 1613961) (lf 864785693971841068) (lf 1613961) (lf 1613961)) (node (lf 62129722695729) (lf 1144052852273938528) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1155209) (lf 864780749256523806) (lf 8707754997987748134934) (lf 1155209)) (node (lf 7717969971) (lf 9298113859841822457880) (lf 7717969971) (lf 7717969971)) (node (lf 65426915254295) (lf 7896161322331974303790) (lf 65426915254295) (lf 65426915254295)) (node (lf 115457138711704186634616894) (lf 1130533258372415502) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 6715326495144419672198) (lf 864790095440904244) (lf 9076870032243798425638) (lf 6715326495144419672198)) (node (lf 31339772813337) (lf 864776895462899740) (lf 31339772813337) (lf 31339772813337)) (node (lf 6241755165) (lf 864791190456238134) (lf 6241755165) (lf 6241755165)) (node (lf 3522847) (lf 1071947981182058534) (lf 3522847) (lf 3522847))) (node (node (lf 6509813785) (lf 116554675683395) (lf 6509813785) (lf 6509813785)) (node (lf 4362592311) (lf 7084369466302363254814) (lf 4362592311) (lf 4362592311)) (node (lf 7986815079) (lf 6443089996) (lf 7986815079) (lf 7986815079)) (node (lf 3457359) (lf 1130531064315183192) (lf 3457359) (lf 3457359)))) (node (node (node (lf 10268778631) (lf 878307490654584856) (lf 747674507178983436) (lf 10268778631)) (node (lf 130303739125925) (lf 783709904489005080) (lf 130303739125925) (lf 130303739125925)) (node (lf 12249052438445024641036) (lf 954857685445673004) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 139104664576181) (lf 137997836484616) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 46732801155093) (lf 13087522846) (lf 8781397866791225835556) (lf 46732801155093)) (node (lf 101716973740181) (lf 6641539521041959993372) (lf 101716973740181) (lf 101716973740181)) (node (lf 9076798001593970114710) (lf 1144009971320356910) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 70927023611969) (lf 1130531059751780372) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 5972893717) (lf 12215148598) (lf 1062977062656868400) (lf 5972893717)) (node (lf 105565532881048) (lf 1144000075715411996) (lf 105565532881048) (lf 105565532881048)) (node (lf 8523603999) (lf 9371900852629469298742) (lf 8523603999) (lf 8523603999)) (node (lf 3408175) (lf 138004547862576) (lf 3408175) (lf 3408175))) (node (node (lf 1466531) (lf 1597536) (lf 1466531) (lf 1466531)) (node (lf 17114325175) (lf 1134993975838081054) (lf 17114325175) (lf 17114325175)) (node (lf 1908841) (lf 139646433230924) (lf 1908841) (lf 1908841)) (node (lf 3359067) (lf 1071986464089030764) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 286725) (lf 3539291) (lf 1153059509154873452) (lf 286725)) (node (lf 125906229502117) (lf 917571) (lf 125906229502117) (lf 125906229502117)) (node (lf 8657575993) (lf 7896161313535881281566) (lf 8657575993) (lf 8657575993)) (node (lf 15906726091) (lf 116555749425230) (lf 15906726091) (lf 15906726091))) (node (node (lf 10268778629) (lf 954852741401444376) (lf 8707538820807587446798) (lf 10268778629)) (node (lf 1062952877763674276) (lf 6715425574329711493144) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 61028197523471) (lf 9371909854331165917228) (lf 61028197523471) (lf 61028197523471)) (node (lf 1135041812513849524) (lf 1130511267736879112) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 117108257235091) (lf 783720897659125804) (lf 882795691481890852) (lf 117108257235091)) (node (lf 103916265447589) (lf 711654509474201628) (lf 103916265447589) (lf 103916265447589)) (node (lf 53332287332377) (lf 819754093328646196) (lf 53332287332377) (lf 53332287332377)) (node (lf 141304359002305) (lf 1130537656821645332) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 5973155865) (lf 105564055633984) (lf 1099008059235991600) (lf 5973155865)) (node (lf 516139) (lf 10469621788) (lf 516139) (lf 516139)) (node (lf 6510338137) (lf 9371909859828724056118) (lf 6510338137) (lf 6510338137)) (node (lf 3375413) (lf 134150821412912) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1335443) (lf 3309933) (lf 675614714117668872) (lf 1335443)) (node (lf 8486322024707295297670) (lf 6715317487938654404632) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1630403) (lf 139648580960286) (lf 1630403) (lf 1630403)) (node (lf 139104127590573) (lf 1144052852273938510) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10537246859) (lf 878296495806578716) (lf 738671705970737172) (lf 10537246859)) (node (lf 91277957880799342247591950) (lf 864774696439644184) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 64327403610195) (lf 819750794927980590) (lf 64327403610195) (lf 64327403610195)) (node (lf 1144050111280365782) (lf 1130538755527983112) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 7822230220957885309074) (lf 94568939520044) (lf 9003056033251550101540) (lf 7822230220957885309074)) (node (lf 65424767508503) (lf 6715398554930970476572) (lf 65424767508503) (lf 65424767508503)) (node (lf 680011) (lf 12080218164) (lf 680011) (lf 680011)) (node (lf 3449251) (lf 1130537656955863062) (lf 3449251) (lf 3449251))) (node (node (lf 253979) (lf 1144019869408149568) (lf 9076861052532334362712) (lf 253979)) (node (lf 2056371) (lf 1134992876326617116) (lf 2056371) (lf 2056371)) (node (lf 1990891) (lf 963875879145553984) (lf 1990891) (lf 1990891)) (node (lf 3375425) (lf 891820483057057819) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13221601413) (lf 3219847) (lf 7969741112153366380552) (lf 13221601413)) (node (lf 7046733833) (lf 711652309242986520) (lf 7046733833) (lf 7046733833)) (node (lf 1035945575395639430) (lf 9371756731943835041836) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 139654017663206) (lf 14362214486) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 10671480971) (lf 10469269532) (lf 8707601875600417259542) (lf 10671480971)) (node (lf 4362477615) (lf 954846689524039704) (lf 4362477615) (lf 4362477615)) (node (lf 134704470204565) (lf 95662746730542) (lf 134704470204565) (lf 134704470204565)) (node (lf 114852565098911132447113276) (lf 1130533258238197772) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 100615985504407) (lf 954858784151855150) (lf 8707691956389057855526) (lf 100615985504407)) (node (lf 135801968418967) (lf 9297969746852769595420) (lf 135801968418967) (lf 135801968418967)) (node (lf 1663131) (lf 1144013269855109172) (lf 1663131) (lf 1663131)) (node (lf 3277077) (lf 1130504672680280102) (lf 3277077) (lf 3277077))) (node (node (lf 2080563215) (lf 6443089987) (lf 2080563215) (lf 2080563215)) (node (lf 12953559213) (lf 783713203023888414) (lf 12953559213) (lf 12953559213)) (node (lf 16443580645) (lf 105560633245760) (lf 16443580645) (lf 16443580645)) (node (lf 3293511) (lf 1153029265336860699) (lf 3293511) (lf 3293511)))) (node (node (node (lf 10134560903) (lf 734172511369134104) (lf 9445561702846107680776) (lf 10134560903)) (node (lf 24741897609229) (lf 774702705234247704) (lf 24741897609229) (lf 24741897609229)) (node (lf 15638143113) (lf 963864884029259820) (lf 15638143113) (lf 15638143113)) (node (lf 7986913395) (lf 85221278965768) (lf 7986913395) (lf 7986913395))) (node (node (lf 10134659219) (lf 86866653634590) (lf 8707908120375079010326) (lf 10134659219)) (node (lf 16308953267) (lf 9298122867041077215256) (lf 16308953267) (lf 16308953267)) (node (lf 103367511432038939215151126) (lf 963865984212058158) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9445881521099734106334) (lf 1130494775867523092) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 7896026205551422750854) (lf 98962489499700) (lf 1098979471933243440) (lf 7896026205551422750854)) (node (lf 35737953542169) (lf 864776897878818844) (lf 35737953542169) (lf 35737953542169)) (node (lf 138553297895580) (lf 100062001201206) (lf 138553297895580) (lf 138553297895580)) (node (lf 3326245) (lf 101165472088112) (lf 3326245) (lf 3326245))) (node (node (lf 6510092313) (lf 1135023667417153620) (lf 6510092313) (lf 6510092313)) (node (lf 4228309023) (lf 864777995108745246) (lf 4228309023) (lf 4228309023)) (node (lf 6912794663) (lf 116555749425228) (lf 6912794663) (lf 6912794663)) (node (lf 3424597) (lf 1130538760896692312) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1106053) (lf 3440993) (lf 1153055653616320539) (lf 1106053)) (node (lf 1026919682161262724) (lf 139648916504688) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 141300197728441) (lf 963857188119035934) (lf 141300197728441) (lf 141300197728441)) (node (lf 9224444023324234301610) (lf 117655261069390) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11476770955) (lf 107212585041944) (lf 972855590743572494) (lf 11476770955)) (node (lf 1062952877763625100) (lf 7896017195049270280216) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 12322920488879339913230) (lf 1144008871808598060) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 69826975260759) (lf 972852292208517128) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 86321931657349) (lf 819749694678155308) (lf 1062939679261065252) (lf 86321931657349)) (node (lf 134702591025317) (lf 6420241642551826022428) (lf 134702591025317) (lf 134702591025317)) (node (lf 1549291054346960920) (lf 9297978767246163886132) (lf 1549291054346960920) (lf 1549291054346960920)) (node (lf 141304291885248) (lf 1130494776001740822) (lf 141304291885248) (lf 141304291885248))) (node (node (lf 119307280507029) (lf 954868679756505152) (lf 1153052355081388080) (lf 119307280507029)) (node (lf 94905178124558540946620442) (lf 954848889352650780) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 942183) (lf 12214730806) (lf 942183) (lf 942183)) (node (lf 3506485) (lf 140754333728816) (lf 3506485) (lf 3506485)))) (node (node (node (lf 872488965) (lf 3375473) (lf 8781325793804024987656) (lf 872488965)) (node (lf 7046750245) (lf 7822122132363240767512) (lf 7046750245) (lf 7046750245)) (node (lf 11953940565911115702338) (lf 783720898397323308) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 138554371817644) (lf 9371909876321398472788) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 11610988677) (lf 864776894858919964) (lf 9002758786880050085908) (lf 11610988677)) (node (lf 131403384971407) (lf 864774697781821464) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327403610133) (lf 819750797209681966) (lf 64327403610133) (lf 64327403610133)) (node (lf 1144050110474928310) (lf 698140415009931276) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 1237015) (lf 94565516730412) (lf 9445795905419894161444) (lf 1237015)) (node (lf 93696104730989123407855638) (lf 7895990175650529263644) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827037) (lf 98962489589812) (lf 1827037) (lf 1827037)) (node (lf 3383707) (lf 90170355744804) (lf 3383707) (lf 3383707))) (node (node (lf 1269899) (lf 116561319460940) (lf 9003074085033454960744) (lf 1269899)) (node (lf 1548349) (lf 1144000075715706908) (lf 1548349) (lf 1548349)) (node (lf 1990819) (lf 1135012667535769664) (lf 1990819) (lf 1990819)) (node (lf 3522881) (lf 972885277557686299) (lf 3522881) (lf 3522881)))) (node (node (node (lf 7231862348606289805445) (lf 3441021) (lf 9002758780282980319240) (lf 7231862348606289805445)) (node (lf 7046897673) (lf 711652311524687896) (lf 7046897673) (lf 7046897673)) (node (lf 1777863) (lf 819749696624312364) (lf 1777863) (lf 1777863)) (node (lf 139654017630382) (lf 139652339056726) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 11745353871) (lf 1144003926019784732) (lf 828744798566744086) (lf 11745353871)) (node (lf 7583703085) (lf 10201186328) (lf 7583703085) (lf 7583703085)) (node (lf 9002984002601856041108) (lf 11677564974) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 9445872513900345000124) (lf 1130494775464869902) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 118209782161559) (lf 95668451278894) (lf 8781623047872106397734) (lf 118209782161559)) (node (lf 9076653869361651925142) (lf 819740899323330588) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510321741) (lf 138550545711156) (lf 6510321741) (lf 6510321741)) (node (lf 3391773) (lf 1130512369261789222) (lf 3391773) (lf 3391773))) (node (node (lf 999903581552459926) (lf 1597518) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12685058205) (lf 7084360459103108497438) (lf 12685058205) (lf 12685058205)) (node (lf 15906676933) (lf 12885819456) (lf 15906676933) (lf 15906676933)) (node (lf 3440973) (lf 1130531063107223622) (lf 3440973) (lf 3440973)))) (node (node (node (lf 13355835527) (lf 878288798956634136) (lf 8707836055084459556872) (lf 13355835527)) (node (lf 59926403915789) (lf 9371720692151699734552) (lf 59926403915789) (lf 59926403915789)) (node (lf 5302214667) (lf 1144008871808434220) (lf 5302214667) (lf 5302214667)) (node (lf 16577880243) (lf 698139315229851656) (lf 16577880243) (lf 16577880243))) (node (node (lf 14161207443) (lf 89620801650718) (lf 9003083047152732979222) (lf 14161207443)) (node (lf 29140480991253) (lf 1143997876692320280) (lf 29140480991253) (lf 29140480991253)) (node (lf 135804116164759) (lf 9371909855430677545006) (lf 135804116164759) (lf 135804116164759)) (node (lf 9408965512754617893054) (lf 882786895388696596) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 48929945346069) (lf 1135014320561684532) (lf 1153030364848504880) (lf 48929945346069)) (node (lf 101717107974297) (lf 85767142080540) (lf 101717107974297) (lf 101717107974297)) (node (lf 8523620447) (lf 954863182198456374) (lf 8523620447) (lf 8523620447)) (node (lf 3375405) (lf 108862053597232) (lf 3375405) (lf 3375405))) (node (node (lf 303139) (lf 14362894422) (lf 303139) (lf 303139)) (node (lf 8523341855) (lf 105563719991326) (lf 8523341855) (lf 8523341855)) (node (lf 15638257831) (lf 117655261069388) (lf 15638257831) (lf 15638257831)) (node (lf 3408215) (lf 1071984265065775208) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1597573) (lf 3539297) (lf 8559919828922833928200) (lf 1597573)) (node (lf 3154436103) (lf 16913031292) (lf 3154436103) (lf 3154436103)) (node (lf 140750441922748) (lf 86868935573534) (lf 140750441922748) (lf 140750441922748)) (node (lf 68726792478797) (lf 7516979278) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 7453250302387237781643) (lf 13087473688) (lf 8707836058382994440206) (lf 7453250302387237781643)) (node (lf 34637904994343) (lf 9297969744653746339864) (lf 34637904994343) (lf 34637904994343)) (node (lf 7718232147) (lf 139649520484396) (lf 7718232147) (lf 7718232147)) (node (lf 13798732086115580952630) (lf 1130531058946473992) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 117108257235077) (lf 94563100622883) (lf 1153011673150652452) (lf 117108257235077)) (node (lf 9002857885867424759972) (lf 774704903049543708) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14564368537) (lf 7896071253637961613364) (lf 14564368537) (lf 14564368537)) (node (lf 3187075) (lf 1130511268676403222) (lf 3187075) (lf 3187075))) (node (node (lf 119309428007061) (lf 107215269396544) (lf 9076861034940148318264) (lf 119309428007061)) (node (lf 1548443) (lf 9371900838335818137628) (lf 1548443) (lf 1548443)) (node (lf 1925349) (lf 954868679756578880) (lf 1925349) (lf 1925349)) (node (lf 3473719) (lf 1130522266074546232) (lf 3473719) (lf 3473719)))) (node (node (node (lf 2483134469) (lf 3539313) (lf 7969732104954111623176) (lf 2483134469)) (node (lf 3825524745) (lf 85772107743256) (lf 3825524745) (lf 3825524745)) (node (lf 15369543813) (lf 9371729710346070769708) (lf 15369543813) (lf 15369543813)) (node (lf 62129856929839) (lf 14227996756) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1171471) (lf 107212853329948) (lf 9002983966861419020308) (lf 1171471)) (node (lf 1071961176664260774) (lf 9371810764144247308312) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 102762974726248130400632852) (lf 864786791201767470) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2089211) (lf 85221546786828) (lf 2089211) (lf 2089211))) (node (node (lf 47832447000599) (lf 1135001675037114412) (lf 972868784883105830) (lf 47832447000599)) (node (lf 101717107957927) (lf 9371729701549977747484) (lf 101717107957927) (lf 101717107957927)) (node (lf 1810587) (lf 1144013269854961716) (lf 1810587) (lf 1810587)) (node (lf 3326217) (lf 1044925283906158628) (lf 3326217) (lf 3326217))) (node (node (lf 103914386137229) (lf 13087146060) (lf 9076870070726705397868) (lf 103914386137229)) (node (lf 8389140541) (lf 6641602572536254922782) (lf 8389140541) (lf 8389140541)) (node (lf 7852597349) (lf 954868681635692608) (lf 7852597349) (lf 7852597349)) (node (lf 3227973) (lf 1130531062973005892) (lf 3227973) (lf 3227973)))) (node (node (node (lf 2617319431) (lf 3359103) (lf 1044909887320358920) (lf 2617319431)) (node (lf 7181033515) (lf 6420241640352802766872) (lf 7181033515) (lf 7181033515)) (node (lf 14564253833) (lf 7822284272944942678060) (lf 14564253833) (lf 14564253833)) (node (lf 70926084202601) (lf 139646433362016) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 9597722761) (lf 878296495940796446) (lf 1071939182068629526) (lf 9597722761)) (node (lf 1466419) (lf 954846690329395224) (lf 1466419) (lf 1466419)) (node (lf 48934106587207) (lf 95663954706478) (lf 48934106587207) (lf 48934106587207)) (node (lf 70927023792239) (lf 882783600545136654) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 118208171532423) (lf 1135002771931029550) (lf 9445777892120896274470) (lf 118208171532423)) (node (lf 1515577) (lf 100066027552796) (lf 1515577) (lf 1515577)) (node (lf 8389369941) (lf 864791189248278582) (lf 8389369941) (lf 8389369941)) (node (lf 3522845) (lf 1130531060959739942) (lf 3522845) (lf 3522845))) (node (node (lf 4362330141) (lf 139651063988302) (lf 4362330141) (lf 4362330141)) (node (lf 16980091037) (lf 810734801861902366) (lf 16980091037) (lf 16980091037)) (node (lf 15369543845) (lf 139650862661696) (lf 15369543845) (lf 15369543845)) (node (lf 3359055) (lf 1130537660177088582) (lf 3359055) (lf 3359055)))) (node (node (node (lf 7305658333200028598407) (lf 878297595049787416) (lf 9076861008551869251592) (lf 7305658333200028598407)) (node (lf 90673421238057828838834188) (lf 783709903281045528) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 51132458639373) (lf 11543363628) (lf 51132458639373) (lf 51132458639373)) (node (lf 68727329169461) (lf 747682759421771784) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 29138736029715) (lf 107212987826206) (lf 7969741127546529169444) (lf 29138736029715)) (node (lf 93091568025198314593337380) (lf 138548666662936) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9076798002144061571222) (lf 1144009971320225838) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 70927023841345) (lf 972862741596012564) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 48929945346057) (lf 954863182198366262) (lf 1098997064119550000) (lf 48929945346057)) (node (lf 864792845495992472) (lf 85769423781916) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 6376054815) (lf 7896161326730020814902) (lf 6376054815) (lf 6376054815)) (node (lf 3506477) (lf 127553751547952) (lf 3506477) (lf 3506477))) (node (node (lf 1351843) (lf 786467) (lf 1351843) (lf 1351843)) (node (lf 17114341567) (lf 86867861667870) (lf 17114341567) (lf 17114341567)) (node (lf 16577781959) (lf 7516979276) (lf 16577781959) (lf 16577781959)) (node (lf 3178841) (lf 1108013062084804712) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 1597575) (lf 3178857) (lf 8559928836122088685576) (lf 1597575)) (node (lf 819750800901554310) (lf 1144052852273938499) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 581699) (lf 10604118046) (lf 581699) (lf 581699)) (node (lf 62129722466349) (lf 917582) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 42334217805837) (lf 734173611149213724) (lf 9003074035555431710734) (lf 42334217805837)) (node (lf 25841409253391) (lf 819738701508034584) (lf 25841409253391) (lf 25841409253391)) (node (lf 14430134419) (lf 810743597954924590) (lf 14430134419) (lf 14430134419)) (node (lf 140204310323415) (lf 1130534357481406472) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 117110136348821) (lf 94563235029036) (lf 8560262117887677497380) (lf 117110136348821)) (node (lf 9002857885867424645268) (lf 774704905331245084) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 761931) (lf 9298023803242437673012) (lf 761931) (lf 761931)) (node (lf 3293443) (lf 1130531059885998102) (lf 3293443) (lf 3293443))) (node (node (lf 972878684850667656) (lf 13087801408) (lf 9076861041537218084932) (lf 972878684850667656)) (node (lf 1564827) (lf 9298122869240100470812) (lf 1564827) (lf 1564827)) (node (lf 1925351) (lf 12885524544) (lf 1925351) (lf 1925351)) (node (lf 3473723) (lf 1071957876786708536) (lf 3473723) (lf 3473723)))) (node (node (node (lf 11074084997) (lf 3277175) (lf 9445471630853560107016) (lf 11074084997)) (node (lf 3288637449) (lf 6420178589958019465240) (lf 3288637449) (lf 3288637449)) (node (lf 47834057990151) (lf 810742497369554988) (lf 47834057990151) (lf 47834057990151)) (node (lf 69826438094895) (lf 9372081013107238862932) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 9961448981879698046982) (lf 85768349966364) (lf 6125057705276382412822) (lf 9961448981879698046982)) (node (lf 8781505959233624260750) (lf 83570400526360) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 119311307530389) (lf 864786793483468846) (lf 119311307530389) (lf 119311307530389)) (node (lf 114852675792889672658419804) (lf 1130512367516958732) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 87421443301523) (lf 810743594935025710) (lf 1098969576328527910) (lf 87421443301523)) (node (lf 135802505339063) (lf 7896017197248293535772) (lf 135802505339063) (lf 135802505339063)) (node (lf 1826971) (lf 117659824472116) (lf 1826971) (lf 1826971)) (node (lf 3293453) (lf 1107975678689460260) (lf 3293453) (lf 3293453))) (node (node (lf 990895282651873428) (lf 139646433067075) (lf 9445831974898843418734) (lf 990895282651873428)) (node (lf 4094009373) (lf 774706004842872862) (lf 4094009373) (lf 4094009373)) (node (lf 7315693605) (lf 963875880890449984) (lf 7315693605) (lf 7315693605)) (node (lf 3162439) (lf 1130534361507938372) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2617434119) (lf 3473791) (lf 1152996279987863560) (lf 2617434119)) (node (lf 11745452171) (lf 774702703892070424) (lf 11745452171) (lf 11745452171)) (node (lf 14564237449) (lf 105564659515436) (lf 14564237449) (lf 14564237449)) (node (lf 13577380161132323242032) (lf 16912449648) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 9530605704) (lf 864777994370547742) (lf 9002902903167637831702) (lf 9530605704)) (node (lf 12282405043) (lf 9371900836136794882072) (lf 12282405043) (lf 12282405043)) (node (lf 65426781003847) (lf 954858784957300782) (lf 65426781003847) (lf 65426781003847)) (node (lf 115457138711704186097745982) (lf 1071941932995690510) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 7895918115861830975622) (lf 864790088998453300) (lf 9445804913718660546598) (lf 7895918115861830975622)) (node (lf 4362543159) (lf 864776895597117468) (lf 4362543159) (lf 4362543159)) (node (lf 8389369885) (lf 105565330604086) (lf 8389369885) (lf 8389369885)) (node (lf 3178785) (lf 1130534359494672422) (lf 3178785) (lf 3178785))) (node (node (lf 6510092319) (lf 116555749425219) (lf 6510092319) (lf 6510092319)) (node (lf 4362592303) (lf 819741998700740638) (lf 4362592303) (lf 4362592303)) (node (lf 7047274567) (lf 7516831820) (lf 7047274567) (lf 7047274567)) (node (lf 3490127) (lf 1062968269717995608) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1122439) (lf 83567984533528) (lf 8560036924712169029644) (lf 1122439)) (node (lf 130303739125901) (lf 783709905562746904) (lf 130303739125901) (lf 130303739125901)) (node (lf 12249124504285601153036) (lf 116559775957036) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 139104664461493) (lf 828747552714588168) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 46732801187861) (lf 1134993975838007326) (lf 9002758795676143108132) (lf 46732801187861)) (node (lf 134702591025331) (lf 6715326497336932417564) (lf 134702591025331) (lf 134702591025331)) (node (lf 1777753) (lf 138550143057966) (lf 1777753) (lf 1777753)) (node (lf 70926889525345) (lf 1062934734143586324) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 48929945329673) (lf 12214362166) (lf 1071984262045827120) (lf 48929945329673)) (node (lf 499755) (lf 954848888547295260) (lf 499755) (lf 499755)) (node (lf 17114587351) (lf 963870382258569270) (lf 17114587351) (lf 17114587351)) (node (lf 3457327) (lf 130849266073627) (lf 3457327) (lf 3457327))) (node (node (lf 1351717) (lf 138546787385411) (lf 1351717) (lf 1351717)) (node (lf 12819226783) (lf 86867861684254) (lf 12819226783) (lf 12819226783)) (node (lf 1621357445551800420) (lf 917580) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3391835) (lf 1099008061853302892) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 90119) (lf 3318163) (lf 1130537662861443182) (lf 90119)) (node (lf 810742502000967812) (lf 1597552) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8657575985) (lf 954849989938020382) (lf 8657575985) (lf 8657575985)) (node (lf 15906726059) (lf 14227767374) (lf 15906726059) (lf 15906726059))) (node (node (lf 1253513) (lf 954846689523949592) (lf 747675606690611214) (lf 1253513)) (node (lf 1062944631225090188) (lf 7084360455804573614104) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12322920488879339946054) (lf 94565516967980) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 1103514964915290292) (lf 891787497707888648) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 99516339626131) (lf 878297596391964716) (lf 891802890870849572) (lf 99516339626131)) (node (lf 103916265447573) (lf 711654510547943452) (lf 103916265447573) (lf 103916265447573)) (node (lf 12691792317210438565912) (lf 819754093462863924) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 17249059068) (lf 1153059503249293332) (lf 17249059068) (lf 17249059068))) (node (node (lf 84628054252196339615170568) (lf 105558217089088) (lf 1108015258624950320) (lf 84628054252196339615170568)) (node (lf 516123) (lf 1134992876326469660) (lf 516123) (lf 516123)) (node (lf 8657838173) (lf 100063075106870) (lf 8657838173) (lf 8657838173)) (node (lf 3391797) (lf 138005084799024) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1597587) (lf 3342701) (lf 6789077433839769534472) (lf 1597587)) (node (lf 3288653861) (lf 7084252369413516525592) (lf 3288653861) (lf 3288653861)) (node (lf 1663171) (lf 9372080983420424912926) (lf 1663171) (lf 1663171)) (node (lf 138554371817700) (lf 963886876006727764) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 11610988683) (lf 783715955829489692) (lf 747678905225494548) (lf 11610988683)) (node (lf 91277957943850287122169870) (lf 864774696573861912) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 64327135158341) (lf 7822239238048180518958) (lf 64327135158341) (lf 64327135158341)) (node (lf 1144050111280365750) (lf 1153006725885853704) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 7822230218758660702340) (lf 94564442988588) (lf 9445777891021384646692) (lf 7822230218758660702340)) (node (lf 65424633159703) (lf 7084333436405832597532) (lf 65424633159703) (lf 65424633159703)) (node (lf 1007691) (lf 1135006070465986612) (lf 1007691) (lf 1007691)) (node (lf 3482023) (lf 1130538756467507222) (lf 3482023) (lf 3482023))) (node (node (lf 1286299) (lf 1144019866924638272) (lf 9445804941206451241048) (lf 1286299)) (node (lf 1400987) (lf 1144000075715575836) (lf 1400987) (lf 1400987)) (node (lf 1925315) (lf 105559559356480) (lf 1925315) (lf 1925315)) (node (lf 3408193) (lf 891820488761327684) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11074183301) (lf 3375485) (lf 8560036922513145774088) (lf 11074183301)) (node (lf 3825606665) (lf 7822131139562495524888) (lf 3825606665) (lf 3825606665)) (node (lf 1630405) (lf 7084369473998944649260) (lf 1630405) (lf 1630405)) (node (lf 1144045712696983726) (lf 1135024762163953750) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 11745222795) (lf 10940022812) (lf 747680004737122326) (lf 11745222795)) (node (lf 7583703087) (lf 963853888912998424) (lf 7583703087) (lf 7583703087)) (node (lf 9003002018649834406084) (lf 963865983540887598) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 141304224719085) (lf 1071941932861472780) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 118208171548823) (lf 954870335063883822) (lf 8781478932684030279718) (lf 118208171548823)) (node (lf 135801968320663) (lf 9371756723147742019612) (lf 135801968320663) (lf 135801968320663)) (node (lf 9224371956932425629850) (lf 12080513076) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3162391) (lf 882796796832153638) (lf 3162391) (lf 3162391))) (node (node (lf 86441664369572064459407374) (lf 10939662414) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953559197) (lf 783713204097630238) (lf 12953559197) (lf 12953559197)) (node (lf 15638241477) (lf 12885688384) (lf 15638241477) (lf 15638241477)) (node (lf 3342663) (lf 1153059506470518852) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11208302727) (lf 878287699444989976) (lf 7305793433487435923464) (lf 11208302727)) (node (lf 26941055082509) (lf 774702706307989528) (lf 26941055082509) (lf 26941055082509)) (node (lf 1044953874094915720) (lf 94564443062316) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 7852679251) (lf 698134917183275016) (lf 7852679251) (lf 7852679251))) (node (node (lf 12013707411) (lf 107212987547678) (lf 8781713111068560949270) (lf 12013707411)) (node (lf 8929043885775664726162) (lf 9371909843336049639448) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 103367511405016791359471638) (lf 963865985285799982) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 9445881521099734106302) (lf 85222083657748) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1253401) (lf 12080930868) (lf 1153022668266995760) (lf 1253401)) (node (lf 3825639449) (lf 105563585773596) (lf 3825639449) (lf 3825639449)) (node (lf 1826911) (lf 100063074943030) (lf 1826911) (lf 1826911)) (node (lf 3162407) (lf 138001057775664) (lf 3162407) (lf 3162407))) (node (node (lf 1297071879068287000) (lf 1144030862041055299) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 8523341879) (lf 7896071241543333707806) (lf 8523341879) (lf 8523341879)) (node (lf 16040927463) (lf 14227767372) (lf 16040927463) (lf 16040927463)) (node (lf 3473749) (lf 1153059507812696152) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1138821) (lf 3473761) (lf 1153059509691744372) (lf 1138821)) (node (lf 8412526040113556504708) (lf 139651063988336) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115624304824) (lf 117658348077086) (lf 106115624304824) (lf 106115624304824)) (node (lf 1941613) (lf 14362001486) (lf 1941613) (lf 1941613))) (node (node (lf 13624254603) (lf 107212585173016) (lf 1044913185855242254) (lf 13624254603)) (node (lf 1433647) (lf 810731502253277208) (lf 1433647) (lf 1433647)) (node (lf 100949364644899552838074382) (lf 11543642156) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 69826975031351) (lf 972862740790706184) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 99516339658901) (lf 864785697394393132) (lf 1071946878650023972) (lf 99516339658901)) (node (lf 134702591025301) (lf 6715389547731715719196) (lf 134702591025301) (lf 134702591025301)) (node (lf 14564384981) (lf 864790089602433076) (lf 14564384981) (lf 14564384981)) (node (lf 17249059008) (lf 85222217875478) (lf 17249059008) (lf 17249059008))) (node (node (lf 101715094462601) (lf 954870336271843392) (lf 1153055653616320560) (lf 101715094462601)) (node (lf 1564861) (lf 954848890426392604) (lf 1564861) (lf 1564861)) (node (lf 942115) (lf 138550679928886) (lf 942115) (lf 942115)) (node (lf 3522869) (lf 882806692436803640) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1409359877) (lf 3408241) (lf 6125057697579801018376) (lf 1409359877)) (node (lf 3825606695) (lf 7895909108658213191704) (lf 3825606695) (lf 3825606695)) (node (lf 11953940561512599404548) (lf 7895990184446622285868) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1135037413930598572) (lf 116555749523540) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 11611119757) (lf 878307490923020316) (lf 972858889278455828) (lf 11611119757)) (node (lf 131404458746023) (lf 864774698855563288) (lf 131404458746023) (lf 131404458746023)) (node (lf 64327135043605) (lf 100067235512366) (lf 64327135043605) (lf 64327135043605)) (node (lf 1024123) (lf 738675560435449868) (lf 1024123) (lf 1024123))) (node (node (lf 17044108140563) (lf 107213927350316) (lf 9076870031144286797860) (lf 17044108140563)) (node (lf 93696104703966975552176150) (lf 783712103512260636) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1810643) (lf 98963563331636) (lf 1810643) (lf 1810643)) (node (lf 3178761) (lf 137999715532836) (lf 3178761) (lf 3178761))) (node (node (lf 1286173) (lf 117653516156995) (lf 9076861061328427384936) (lf 1286173)) (node (lf 4362575925) (lf 138548935098396) (lf 4362575925) (lf 4362575925)) (node (lf 8929278100447367282850) (lf 1144019866924728384) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3547567) (lf 972885279906660420) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1105927) (lf 3473789) (lf 9445480638052814864392) (lf 1105927)) (node (lf 1400875) (lf 86871619387416) (lf 1400875) (lf 1400875)) (node (lf 1908935) (lf 100067101294636) (lf 1908935) (lf 1908935)) (node (lf 62129856946281) (lf 9372081014206750490710) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 96217938911371) (lf 1144000075715338268) (lf 972859988790083606) (lf 96217938911371)) (node (lf 62126769446957) (lf 1134990677303214104) (lf 62126769446957) (lf 62126769446957)) (node (lf 9003002017000365523092) (lf 1135002771931103278) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9445872513899808129212) (lf 85221681004558) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 100615985488019) (lf 11678277678) (lf 8707908129171172032550) (lf 100615985488019)) (node (lf 9076626847213796245654) (lf 7822239228152575868956) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8389402717) (lf 139650057355316) (lf 8389402717) (lf 8389402717)) (node (lf 3440925) (lf 972868789379727398) (lf 3440925) (lf 3440925))) (node (node (lf 999903581552459918) (lf 138546787237955) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 16980091061) (lf 810734799445983262) (lf 16980091061) (lf 16980091061)) (node (lf 15906676901) (lf 1135012667536048192) (lf 15906676901) (lf 15906676901)) (node (lf 3457357) (lf 1062958374113345606) (lf 3457357) (lf 3457357)))) (node (node (node (lf 11208417415) (lf 774702703288090648) (lf 8781623031379431981064) (lf 11208417415)) (node (lf 90673421238059478307651620) (lf 6715398552731947221016) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15772246155) (lf 954857684640317484) (lf 15772246155) (lf 15772246155)) (node (lf 16309182643) (lf 1130484879457419272) (lf 16309182643) (lf 16309182643))) (node (node (lf 14161436819) (lf 86867861594142) (lf 9445804904922567524374) (lf 14161436819)) (node (lf 64324987412517) (lf 10201464856) (lf 64324987412517) (lf 64324987412517)) (node (lf 135804116066455) (lf 95665028595758) (lf 135804116066455) (lf 135804116066455)) (node (lf 2105473) (lf 882790749048438804) (lf 2105473) (lf 2105473))) (node (node (lf 1677910025) (lf 1144013269854871604) (lf 1044953867785797680) (lf 1677910025)) (node (lf 106115288719513) (lf 954848888547278876) (lf 106115288719513) (lf 106115288719513)) (node (lf 6510338079) (lf 100062001217590) (lf 6510338079) (lf 6510338079)) (node (lf 3391789) (lf 138001997414448) (lf 3391789) (lf 3391789))) (node (node (lf 319523) (lf 1135024762163740739) (lf 319523) (lf 319523)) (node (lf 12953575607) (lf 9298023791147809767454) (lf 12953575607) (lf 12953575607)) (node (lf 16577847527) (lf 14362001484) (lf 16577847527) (lf 16577847527)) (node (lf 3424599) (lf 1130534363923857512) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1138823) (lf 3162467) (lf 8707493781512778776584) (lf 1138823)) (node (lf 6912598055) (lf 17046986878) (lf 6912598055) (lf 6912598055)) (node (lf 140750441922744) (lf 10603986974) (lf 140750441922744) (lf 140750441922744)) (node (lf 62129722662989) (lf 786510) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 1155085) (lf 1134990677303123992) (lf 8781623034677966864398) (lf 1155085)) (node (lf 26941189316623) (lf 9371756720948718764056) (lf 26941189316623) (lf 26941189316623)) (node (lf 5839151123) (lf 9372080991117006307372) (lf 5839151123) (lf 5839151123)) (node (lf 113039213249465437307715638) (lf 1062934733338279944) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 117110136316053) (lf 94568939356204) (lf 8560118002699601379364) (lf 117110136316053)) (node (lf 9002857885867424759956) (lf 7822194192156302082076) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311374647448) (lf 864790090944610356) (lf 119311374647448) (lf 119311374647448)) (node (lf 3195139) (lf 891797948437413910) (lf 3195139) (lf 3195139))) (node (node (lf 828746454143238280) (lf 105564055928896) (lf 9445795916415010439224) (lf 828746454143238280)) (node (lf 2056381) (lf 963856088607408156) (lf 2056381) (lf 2056381)) (node (lf 1990885) (lf 963875879145537600) (lf 1990885) (lf 1990885)) (node (lf 3506487) (lf 1044936279022436408) (lf 3506487) (lf 3506487)))) (node (node (node (lf 4630618117) (lf 3195253) (lf 8560027915313891016712) (lf 4630618117)) (node (lf 7046897703) (lf 9297861658262689251352) (lf 7046897703) (lf 7046897703)) (node (lf 1026937276495052932) (lf 810742496027377708) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 69826572574799) (lf 1144030862041284692) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 25840603750411) (lf 954870333855924252) (lf 9003056024455457079316) (lf 25840603750411)) (node (lf 1071952929991475342) (lf 83568118824984) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 102762974708232082422267924) (lf 7822284274044454305838) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2056435) (lf 137998104920076) (lf 2056435) (lf 2056435))) (node (node (lf 47832447049751) (lf 1135014320024813612) (lf 1044926379994775590) (lf 47832447049751)) (node (lf 101717107957911) (lf 6715425576528734748700) (lf 101717107957911) (lf 101717107957911)) (node (lf 1827027) (lf 954862083492184116) (lf 1827027) (lf 1827027)) (node (lf 3178765) (lf 1130531060825522212) (lf 3178765) (lf 3178765))) (node (node (lf 121506572181645) (lf 622659) (lf 9445804952201567518828) (lf 121506572181645)) (node (lf 4094074925) (lf 7084324430306089467934) (lf 4094074925) (lf 4094074925)) (node (lf 7047258181) (lf 116561118134336) (lf 7047258181) (lf 7047258181)) (node (lf 3260741) (lf 1062957274601717828) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4764803079) (lf 3383707) (lf 1062924286098276360) (lf 4764803079)) (node (lf 11745468587) (lf 6641602569237720039448) (lf 11745468587) (lf 11745468587)) (node (lf 1777861) (lf 7896071249239915102252) (lf 1777861) (lf 1777861)) (node (lf 62129856913457) (lf 16912449632) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1171597) (lf 878297595452440606) (lf 1153003976569258006) (lf 1171597)) (node (lf 3691421747) (lf 954846691403137048) (lf 3691421747) (lf 3691421747)) (node (lf 65426915254343) (lf 11677581358) (lf 65426915254343) (lf 65426915254343)) (node (lf 115457138711704186634747998) (lf 1044920335231418382) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 118209782210711) (lf 1144009973803499566) (lf 9076861025044543668262) (lf 118209782210711)) (node (lf 35737953558581) (lf 9297978754052024352796) (lf 35737953558581) (lf 35737953558581)) (node (lf 6241820701) (lf 7822284278442500816950) (lf 6241820701) (lf 6241820701)) (node (lf 3359007) (lf 1062940781927301158) (lf 3359007) (lf 3359007))) (node (node (lf 6509813789) (lf 963886874261880899) (lf 6509813789) (lf 6509813789)) (node (lf 9298023808193998979228) (lf 98966650126366) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1892455) (lf 9372081002112122585152) (lf 1892455) (lf 1892455)) (node (lf 3408207) (lf 1130538759688732742) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1122313) (lf 864780748853870616) (lf 9445795890026731372552) (lf 1122313)) (node (lf 90673421238059478307602444) (lf 7822203197156533583896) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 59928551661581) (lf 1144008871808450604) (lf 59928551661581) (lf 59928551661581)) (node (lf 13724936101522781798484) (lf 1130494775062216712) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 29139004497941) (lf 10940039198) (lf 8560036937906308562980) (lf 29139004497941)) (node (lf 93091568025198314593337364) (lf 139648178307096) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9076770979996205891734) (lf 11677859886) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 70927023743073) (lf 1130522263658627092) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 48932092846103) (lf 100062001127478) (lf 1108004263508508720) (lf 48932092846103)) (node (lf 101717040857240) (lf 10469605404) (lf 101717040857240) (lf 101717040857240)) (node (lf 8523604047) (lf 954863184077553718) (lf 8523604047) (lf 8523604047)) (node (lf 3522861) (lf 138004279394352) (lf 3522861) (lf 3522861))) (node (node (lf 1368227) (lf 1335392) (lf 1368227) (lf 1368227)) (node (lf 12819292335) (lf 86868935409694) (lf 12819292335) (lf 12819292335)) (node (lf 16577781927) (lf 786508) (lf 16577781927) (lf 16577781927)) (node (lf 3211609) (lf 1130538761970434152) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 1204363) (lf 3211625) (lf 666607514862911496) (lf 1204363)) (node (lf 1035927981531652258) (lf 5829873772398985314328) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 614467) (lf 1134993975838375966) (lf 614467) (lf 614467)) (node (lf 68726792233005) (lf 138546787516494) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 9887652997285959254020) (lf 711654507528044572) (lf 9076861011850404134926) (lf 9887652997285959254020)) (node (lf 61026049777679) (lf 819738702581776408) (lf 61026049777679) (lf 61026049777679)) (node (lf 8929188018558074372242) (lf 98967723868206) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 140204310323383) (lf 1098963530357309448) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 117110136283269) (lf 107213927071788) (lf 8707836070477622345764) (lf 117110136283269)) (node (lf 1499191) (lf 94568469331996) (lf 1499191) (lf 1499191)) (node (lf 761883) (lf 98961281613876) (lf 761883) (lf 761883)) (node (lf 3318163) (lf 1062934734277804054) (lf 3318163) (lf 3318163))) (node (node (lf 972878684850651272) (lf 1135012670153392192) (lf 8707836089169320017990) (lf 972878684850651272)) (node (lf 2056383) (lf 9371909845535072895004) (lf 2056383) (lf 2056383)) (node (lf 1990887) (lf 1135012667535753280) (lf 1990887) (lf 1990887)) (node (lf 3506491) (lf 1130537659237564472) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13221568645) (lf 3309943) (lf 747672308155727880) (lf 13221568645)) (node (lf 7046832165) (lf 6641539518842936737816) (lf 7046832165) (lf 7046832165)) (node (lf 12027736546106338197510) (lf 810742498443296812) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 110621361578709332567834670) (lf 117655261151318) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 9961593105863866925062) (lf 107212853477404) (lf 738672805482364950) (lf 9961593105863866925062)) (node (lf 3288719405) (lf 10201169944) (lf 3288719405) (lf 3288719405)) (node (lf 121510599237781) (lf 105564793733166) (lf 121510599237781) (lf 121510599237781)) (node (lf 114852675792889672658419772) (lf 972862741059141644) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 100615582834835) (lf 819750800632234030) (lf 1107976775717486630) (lf 100615582834835)) (node (lf 101717107859607) (lf 810733701276532764) (lf 101717107859607) (lf 101717107859607)) (node (lf 1728715) (lf 9371909858729212428340) (lf 1728715) (lf 1728715)) (node (lf 3162383) (lf 91269867372582) (lf 3162383) (lf 3162383))) (node (node (lf 990895282651873420) (lf 139651063988300) (lf 9445840982098098176110) (lf 990895282651873420)) (node (lf 8389107757) (lf 94568603549726) (lf 8389107757) (lf 8389107757)) (node (lf 7852564549) (lf 117660629778496) (lf 7852564549) (lf 7852564549)) (node (lf 3211591) (lf 1098986069003108379) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4764917767) (lf 3506559) (lf 8560117987306438590472) (lf 4764917767)) (node (lf 15772016811) (lf 774702704026288152) (lf 15772016811) (lf 15772016811)) (node (lf 1908953) (lf 9298023798844391161900) (lf 1908953) (lf 1908953)) (node (lf 13577380161132323209264) (lf 17046683760) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 1204243) (lf 878307491057238046) (lf 8707836062781040951318) (lf 1204243)) (node (lf 12148170899) (lf 963853889584152600) (lf 12148170899) (lf 12148170899)) (node (lf 65426780905495) (lf 954858786031042606) (lf 65426780905495) (lf 65426780905495)) (node (lf 115457101795695841518534718) (lf 1130534357884059662) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 7896026205551489900690) (lf 878307492533633076) (lf 972878680487821360) (lf 7896026205551489900690)) (node (lf 35737953558553) (lf 7822284264148849655836) (lf 35737953558553) (lf 35737953558553)) (node (lf 16980353237) (lf 9298023804341949300790) (lf 16980353237) (lf 16980353237)) (node (lf 3244321) (lf 1130537658029604902) (lf 3244321) (lf 3244321))) (node (node (lf 4362313753) (lf 14227767363) (lf 4362313753) (lf 4362313753)) (node (lf 4362592287) (lf 819742000042917918) (lf 4362592287) (lf 4362592287)) (node (lf 7047274535) (lf 639052) (lf 7047274535) (lf 7047274535)) (node (lf 3539279) (lf 1130533263338471512) (lf 3539279) (lf 3539279)))) (node (node (node (lf 10268778631) (lf 107212584878104) (lf 8707836057283482812428) (lf 10268778631)) (node (lf 130304812884133) (lf 95667712540696) (lf 130304812884133) (lf 130304812884133)) (node (lf 100344827939107644646129676) (lf 9371900847131911159852) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 139104664330421) (lf 1130504670667014152) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 83418980840614172431630340) (lf 1135014319085289502) (lf 9076545771971115532324) (lf 83418980840614172431630340)) (node (lf 99517816152213) (lf 7084261378811794538524) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332287348821) (lf 139649654702126) (lf 53332287348821) (lf 53332287348821)) (node (lf 70926889525313) (lf 1130533258775068692) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 48932092846101) (lf 13087719478) (lf 1099005860212703280) (lf 48932092846101)) (node (lf 499739) (lf 963856087936253980) (lf 499739) (lf 499739)) (node (lf 14967038111) (lf 963870383332311094) (lf 14967038111) (lf 14967038111)) (node (lf 3506479) (lf 130852286480432) (lf 3506479) (lf 3506479))) (node (node (lf 3557138469) (lf 139646433230915) (lf 3557138469) (lf 3557138469)) (node (lf 17114325167) (lf 86868935426078) (lf 17114325167) (lf 17114325167)) (node (lf 15638249700) (lf 138546787516492) (lf 15638249700) (lf 15638249700)) (node (lf 3440987) (lf 1130537662727225452) (lf 3440987) (lf 3440987)))))) (node (node (node (node (node (lf 155655) (lf 3375457) (lf 1130538762373087342) (lf 155655)) (node (lf 1026919682631049378) (lf 138546787516483) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 96718788228421268288241712) (lf 116558836432926) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16040943819) (lf 1144030862041055310) (lf 16040943819) (lf 16040943819))) (node (node (lf 1006739467) (lf 954870333587488792) (lf 7969741115451901263886) (lf 1006739467)) (node (lf 1062952877763674252) (lf 810731501045317656) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 12322848423038629232654) (lf 11543511084) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 1135041811574325428) (lf 891797947497889800) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 117108525670547) (lf 810742495423397932) (lf 972867685371478052) (lf 117108525670547)) (node (lf 134702859493557) (lf 86871887822876) (lf 134702859493557) (lf 134702859493557)) (node (lf 1549287205854937112) (lf 819754094670823476) (lf 1549287205854937112) (lf 1549287205854937112)) (node (lf 141304291885248) (lf 738675561106538518) (lf 141304291885248) (lf 141304291885248))) (node (node (lf 84122774184073) (lf 107215269232704) (lf 1153051255569743920) (lf 84122774184073)) (node (lf 417835) (lf 1144000075715428380) (lf 417835) (lf 417835)) (node (lf 8657838169) (lf 12214599734) (lf 8657838169) (lf 8657838169)) (node (lf 3424565) (lf 135250333057072) (lf 3424565) (lf 3424565)))) (node (node (node (lf 7158066364012550996100) (lf 3162479) (lf 7305586267904576503816) (lf 7158066364012550996100)) (node (lf 3825524773) (lf 702645109854011416) (lf 3825524773) (lf 3825524773)) (node (lf 1728707) (lf 7084333445201925619756) (lf 1728707) (lf 1728707)) (node (lf 1135037413930598572) (lf 117661971955796) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 95118293049483) (lf 878297595318222876) (lf 8707610881700160389140) (lf 95118293049483)) (node (lf 91277957943850287122137102) (lf 7822284261949826400280) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 64327403610181) (lf 7896026214343152943150) (lf 64327403610181) (lf 64327403610181)) (node (lf 1144050111280234678) (lf 1153059502443986952) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 7822230220957683957892) (lf 107213927219244) (lf 9003074047650059616292) (lf 7822230220957683957892)) (node (lf 93694038668630720082395158) (lf 783712102304301084) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 614427) (lf 1144013269854945332) (lf 614427) (lf 614427)) (node (lf 3514795) (lf 747687708499165220) (lf 3514795) (lf 3514795))) (node (node (lf 1302683) (lf 5235114051) (lf 9445831962804215513176) (lf 1302683)) (node (lf 2056363) (lf 10469900316) (lf 2056363) (lf 2056363)) (node (lf 1925283) (lf 105560633098304) (lf 1925283) (lf 1925283)) (node (lf 3473729) (lf 891820486613844036) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13221666949) (lf 3391869) (lf 8707610875103090622472) (lf 13221666949)) (node (lf 7046897713) (lf 7895918115857467949080) (lf 7046897713) (lf 7046897713)) (node (lf 14564253893) (lf 819749695282135084) (lf 14564253893) (lf 14564253893)) (node (lf 131407344877742) (lf 1144031961552912470) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 10671480967) (lf 10469531676) (lf 7305658333195195957270) (lf 10671480967)) (node (lf 62126769446959) (lf 83569326800920) (lf 62126769446959) (lf 62126769446959)) (node (lf 8117540287063797563540) (lf 95663954690094) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 141304224653533) (lf 698140415144149006) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 100615582834823) (lf 95668451147822) (lf 9445561719338782097446) (lf 100615582834823)) (node (lf 7010591510958326464662) (lf 7084369465202851627036) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810525) (lf 1135006070466281524) (lf 1810525) (lf 1810525)) (node (lf 3424537) (lf 1130511269750145062) (lf 3424537) (lf 3424537))) (node (node (lf 855771350710796430) (lf 13087146062) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 16980123837) (lf 95668115193886) (lf 16980123837) (lf 16980123837)) (node (lf 15638241445) (lf 1135012667535917120) (lf 15638241445) (lf 15638241445)) (node (lf 3375437) (lf 972886377069330459) (lf 3375437) (lf 3375437)))) (node (node (node (lf 10134610055) (lf 734173610880778264) (lf 7969885227341442498568) (lf 10134610055)) (node (lf 59926672416805) (lf 94568200896536) (lf 59926672416805) (lf 59926672416805)) (node (lf 5302231115) (lf 94565516804140) (lf 5302231115) (lf 5302231115)) (node (lf 16577896691) (lf 1130480481410842632) (lf 16577896691) (lf 16577896691))) (node (node (lf 14161191059) (lf 954849988058832926) (lf 9003074039953478221846) (lf 14161191059)) (node (lf 1482805) (lf 10201333784) (lf 1482805) (lf 1482805)) (node (lf 103367511432038389123694614) (lf 117659421818926) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 9445881521099733975230) (lf 137998641790996) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1677910037) (lf 12080144436) (lf 1153029265336860720) (lf 1677910037)) (node (lf 4362543129) (lf 9298023790048298139676) (lf 4362543129) (lf 4362543129)) (node (lf 6510338135) (lf 12214435894) (lf 6510338135) (lf 6510338135)) (node (lf 3211559) (lf 107762541953072) (lf 3211559) (lf 3211559))) (node (node (lf 1297089471254331416) (lf 117660831318102) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 4228243487) (lf 864777996316704798) (lf 4228243487) (lf 4228243487)) (node (lf 16577798375) (lf 1135023662652096588) (lf 16577798375) (lf 16577798375)) (node (lf 3539285) (lf 1062977065811017832) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1204357) (lf 3490145) (lf 1153056753127964699) (lf 1204357)) (node (lf 1368103) (lf 16912769148) (lf 1368103) (lf 1368103)) (node (lf 1153027620231151800) (lf 9298122870339612098590) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 68727060930667) (lf 1135024762163740750) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 11476787339) (lf 10939990040) (lf 1071934784022118414) (lf 11476787339)) (node (lf 26941189349415) (lf 810731503327019032) (lf 26941189349415) (lf 26941189349415)) (node (lf 1728595) (lf 1144008871808729132) (lf 1728595) (lf 1728595)) (node (lf 13798732086116386258998) (lf 1130522262853320712) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 117108525703317) (lf 864785690951942188) (lf 1098968476816900132) (lf 117108525703317)) (node (lf 134702322458773) (lf 7084324429206577840156) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311441764505) (lf 864790089736650804) (lf 119311441764505) (lf 119311441764505)) (node (lf 17249042624) (lf 137998776008726) (lf 17249042624) (lf 17249042624))) (node (node (lf 119309428007063) (lf 105564055797824) (lf 1153056753127964720) (lf 119309428007063)) (node (lf 1548467) (lf 116558702215196) (lf 1548467) (lf 1548467)) (node (lf 106994141370981130044981282) (lf 139650191573046) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3359031) (lf 1130511270958104632) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630585349) (lf 3457393) (lf 738665108900970504) (lf 4630585349)) (node (lf 3288653833) (lf 702645111196188696) (lf 3288653833) (lf 3288653833)) (node (lf 11953940565910645915652) (lf 783720899605282860) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 138554371768492) (lf 14227865684) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 95118293049477) (lf 107212853313564) (lf 1062930883168043028) (lf 95118293049477)) (node (lf 131403384938639) (lf 105563317338136) (lf 131403384938639) (lf 131403384938639)) (node (lf 102762974726248130400632900) (lf 9371765740242601426990) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1040507) (lf 747682759690207244) (lf 1040507) (lf 1040507))) (node (node (lf 30238650343447) (lf 11544059948) (lf 9445831934216913190948) (lf 30238650343447)) (node (lf 93696104730989123407757334) (lf 783712104586002460) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1810635) (lf 12080234548) (lf 1810635) (lf 1810635)) (node (lf 3211529) (lf 828752501791981604) (lf 3211529) (lf 3211529))) (node (node (lf 1946329101) (lf 6443073603) (lf 9445795942803289505896) (lf 1946329101)) (node (lf 4362575917) (lf 139648446742556) (lf 4362575917) (lf 4362575917)) (node (lf 1876069) (lf 7896161332227578953792) (lf 1876069) (lf 1876069)) (node (lf 3178821) (lf 1130522266879852612) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1006706695) (lf 3506557) (lf 828737101985349640) (lf 1006706695)) (node (lf 3154485291) (lf 9297870665461944008728) (lf 3154485291) (lf 3154485291)) (node (lf 1630345) (lf 864785691555921964) (lf 1630345) (lf 1630345)) (node (lf 70926084202605) (lf 917600) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 96217938911367) (lf 1144021518205829148) (lf 1044917583901753366) (lf 96217938911367)) (node (lf 7583834161) (lf 1143997876692172824) (lf 7583834161) (lf 7583834161)) (node (lf 9003002018649834291348) (lf 954858784151945262) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 9335178535360133824700) (lf 137998239137806) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 118208171532435) (lf 11677491246) (lf 8781695105466144456742) (lf 118208171532435)) (node (lf 9076653869361651826838) (lf 7896026204447548293148) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510321693) (lf 9372080995515052818484) (lf 6510321693) (lf 6510321693)) (node (lf 3473693) (lf 1130522264866586662) (lf 3473693) (lf 3473693))) (node (node (lf 8191210140077751713934) (lf 139648916504654) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12684992669) (lf 7896017198347805163550) (lf 12684992669) (lf 12684992669)) (node (lf 16443547845) (lf 1144019866925006912) (lf 16443547845) (lf 16443547845)) (node (lf 3490125) (lf 1130533262130511942) (lf 3490125) (lf 3490125)))) (node (node (node (lf 13355901063) (lf 878296495538143256) (lf 8707908112678497615880) (lf 13355901063)) (node (lf 90673421184014633310388236) (lf 7084333434206809341976) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 128656485138570) (lf 963864884029276204) (lf 128656485138570) (lf 128656485138570)) (node (lf 9224480056519836713138) (lf 698140414741495816) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7748434236364146507923) (lf 107212987695134) (lf 747687701318516772) (lf 7748434236364146507923)) (node (lf 64325255864357) (lf 1134990677303492632) (lf 64325255864357) (lf 64325255864357)) (node (lf 9076798002144061571270) (lf 11677728814) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 70927023841393) (lf 1130511268542185492) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 3825410071) (lf 100060658950198) (lf 1062968266563715120) (lf 3825410071)) (node (lf 106115288703129) (lf 963856087936237596) (lf 106115288703129) (lf 106115288703129)) (node (lf 6376054863) (lf 12214452278) (lf 6376054863) (lf 6376054863)) (node (lf 3440941) (lf 118757658394672) (lf 3440941) (lf 3440941))) (node (node (lf 352291) (lf 10939662432) (lf 352291) (lf 352291)) (node (lf 12953575599) (lf 954849988058906654) (lf 12953575599) (lf 12953575599)) (node (lf 16040911047) (lf 1135024762163740748) (lf 16040911047) (lf 16040911047)) (node (lf 3473751) (lf 1099005862830047336) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 1204359) (lf 3195235) (lf 6124958618387998687240) (lf 1204359)) (node (lf 88859811120685952352403462) (lf 17046683715) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 140750441906360) (lf 1134993975838244894) (lf 140750441906360) (lf 140750441906360)) (node (lf 68727060930637) (lf 138546787385422) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 42333143932939) (lf 1135014318682636312) (lf 9076770939857856561166) (lf 42333143932939)) (node (lf 61026184060967) (lf 7084369463003828371480) (lf 61026184060967) (lf 61026184060967)) (node (lf 14430150867) (lf 810743595673223214) (lf 14430150867) (lf 14430150867)) (node (lf 140204310421719) (lf 1130533257969762312) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 99516339626117) (lf 94563100811308) (lf 8707691955289546227748) (lf 99516339626117)) (node (lf 9002839869819446395028) (lf 7895981168451274506268) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 778333) (lf 864790092018352180) (lf 778333) (lf 778333)) (node (lf 3219847) (lf 1130522263792844822) (lf 3219847) (lf 3219847))) (node (node (lf 972861642219094152) (lf 12886237248) (lf 9445831945212029468728) (lf 972861642219094152)) (node (lf 1564851) (lf 963856089681149980) (lf 1564851) (lf 1564851)) (node (lf 1876163) (lf 105559559340096) (lf 1876163) (lf 1876163)) (node (lf 3359035) (lf 1130531062167699512) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630683653) (lf 3309941) (lf 8707601867903835865096) (lf 4630683653)) (node (lf 7046750217) (lf 9371648634557661675544) (lf 7046750217) (lf 7046750217)) (node (lf 1630279) (lf 810742496161595436) (lf 1630279) (lf 1630279)) (node (lf 69826572574767) (lf 138552693194836) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 43432789794827) (lf 963877533110681628) (lf 9076861015148939018260) (lf 43432789794827)) (node (lf 1071961176664260750) (lf 954846689524023320) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 102762974726246480931749908) (lf 7896071250339426730030) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2056427) (lf 828747552983023628) (lf 2056427) (lf 2056427))) (node (node (lf 47832446984199) (lf 1144008871808360492) (lf 1062940778772693030) (lf 47832446984199)) (node (lf 135802102669491) (lf 810733699934355484) (lf 135802102669491) (lf 135802102669491)) (node (lf 1827019) (lf 116560312827956) (lf 1827019) (lf 1827019)) (node (lf 3244301) (lf 1062939682415673380) (lf 3244301) (lf 3244301))) (node (node (lf 846763051944411276) (lf 138546787221571) (lf 9076897092324469669996) (lf 846763051944411276)) (node (lf 4094074909) (lf 774706002426953758) (lf 4094074909) (lf 4094074909)) (node (lf 7047258149) (lf 9371900858127027437632) (lf 7047258149) (lf 7047258149)) (node (lf 3293509) (lf 1130533261996294212) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1543626759) (lf 3408255) (lf 1071931485487235080) (lf 1543626759)) (node (lf 11611234443) (lf 6715389545532692463640) (lf 11611234443) (lf 11611234443)) (node (lf 1908933) (lf 864785692898099244) (lf 1908933) (lf 1908933)) (node (lf 70926084186217) (lf 17046683744) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1171593) (lf 810734798842003486) (lf 8781478923887937257494) (lf 1171593)) (node (lf 3691405331) (lf 116558433779736) (lf 3691405331) (lf 3691405331)) (node (lf 48934106488855) (lf 1135002771931119662) (lf 48934106488855) (lf 48934106488855)) (node (lf 115457138711704186634747966) (lf 1062934733740933134) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 118209782145159) (lf 819754099167117364) (lf 9445795906519405789222) (lf 118209782145159)) (node (lf 3825655861) (lf 9371765730346996776988) (lf 3825655861) (lf 3825655861)) (node (lf 8389369933) (lf 7896071254737473241142) (lf 8389369933) (lf 8389369933)) (node (lf 3490079) (lf 1130533259983028262) (lf 3490079) (lf 3490079))) (node (node (lf 4362330137) (lf 963886881576763476) (lf 4362330137) (lf 4362330137)) (node (lf 1564735) (lf 9297969747952281223198) (lf 1564735) (lf 1564735)) (node (lf 7449944167) (lf 117653516173388) (lf 7449944167) (lf 7449944167)) (node (lf 3440975) (lf 1044953871208480856) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1188963496369373188) (lf 864774695835664408) (lf 9076870015751124008968) (lf 1188963496369373188)) (node (lf 95119232770189) (lf 7895990173451506008088) (lf 95119232770189) (lf 95119232770189)) (node (lf 12249124504285601153092) (lf 7896161321232462676012) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 13724904574675183108148) (lf 85221278351368) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 46731190542357) (lf 10603749406) (lf 8707610890496253411364) (lf 46731190542357)) (node (lf 101716973740197) (lf 9372080980121890029592) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076798002144061472918) (lf 1135002771931398190) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 70927023743041) (lf 1044920335634071572) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 1677893641) (lf 100066497790006) (lf 1153040260453302320) (lf 1677893641)) (node (lf 105565532897432) (lf 1134992876326453276) (lf 105565532897432) (lf 105565532897432)) (node (lf 6375989279) (lf 116560447045686) (lf 6375989279) (lf 6375989279)) (node (lf 3359023) (lf 129752774836272) (lf 3359023) (lf 3359023))) (node (node (lf 1400995) (lf 786499) (lf 1400995) (lf 1400995)) (node (lf 12819292319) (lf 10603823134) (lf 12819292319) (lf 12819292319)) (node (lf 15503777959) (lf 138546787385420) (lf 15503777959) (lf 15503777959)) (node (lf 3277145) (lf 1153059508886437992) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1335435) (lf 3309929) (lf 8707529810309797806088) (lf 1335435)) (node (lf 1035923583015338118) (lf 6346382606463792283672) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 680003) (lf 1144001175227334686) (lf 680003) (lf 680003)) (node (lf 110016382146554406048989228) (lf 16912449614) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 9887797112474035109892) (lf 878288799225069596) (lf 9076870019049658892302) (lf 9887797112474035109892)) (node (lf 91276186993368266130636814) (lf 100065759117336) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1744981) (lf 9371756733043346669614) (lf 1744981) (lf 1744981)) (node (lf 140204310192311) (lf 1130537656016338952) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 6641530511650192507012) (lf 954857684640227372) (lf 8707908128071660404772) (lf 6641530511650192507012)) (node (lf 31339772796967) (lf 9297933718055750565916) (lf 31339772796967) (lf 31339772796967)) (node (lf 778323) (lf 98962489573428) (lf 778323) (lf 778323)) (node (lf 3350935) (lf 1130533258909286422) (lf 3350935) (lf 3350935))) (node (node (lf 1269787) (lf 1135012667535679552) (lf 9076861042636729712710) (lf 1269787)) (node (lf 1466539) (lf 85769423945756) (lf 1466539) (lf 1466539)) (node (lf 1892547) (lf 1144019866924712000) (lf 1892547) (lf 1892547)) (node (lf 3522875) (lf 1130538758749208632) (lf 3522875) (lf 3522875)))) (node (node (node (lf 10000375941) (lf 3449251) (lf 6789149491433807593480) (lf 10000375941)) (node (lf 3825508361) (lf 7084261376612771282968) (lf 3825508361) (lf 3825508361)) (node (lf 12027736550504384708614) (lf 98967589650476) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 140203773485231) (lf 14362083414) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 9961593105864873598986) (lf 89620667564060) (lf 6789140491931134230550) (lf 9961593105864873598986)) (node (lf 35737416622125) (lf 1134990677303197720) (lf 35737416622125) (lf 35737416622125)) (node (lf 119311307415701) (lf 9298023799943902789678) (lf 119311307415701) (lf 119311307415701)) (node (lf 114852675792889672658288700) (lf 1044920335097200652) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 118207768879251) (lf 864786796906020910) (lf 1153012772662280230) (lf 118207768879251)) (node (lf 135802102669479) (lf 810733702350274588) (lf 135802102669479) (lf 135802102669479)) (node (lf 2056403) (lf 98963563479092) (lf 2056403) (lf 2056403)) (node (lf 3244303) (lf 137999849750566) (lf 3244303) (lf 3244303))) (node (node (lf 8117414155484147122316) (lf 116553870327875) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8389107741) (lf 9297933719155262193694) (lf 8389107741) (lf 8389107741)) (node (lf 6778560549) (lf 9298122889031309770816) (lf 6778560549) (lf 6778560549)) (node (lf 3227975) (lf 1130537660042870852) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4765048839) (lf 3539327) (lf 8707691939896383438856) (lf 4765048839)) (node (lf 8633859947400709554314) (lf 7822194189957278826520) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1777801) (lf 9371810775139363586092) (lf 1777801) (lf 1777801)) (node (lf 13577380161132188991536) (lf 1144052852273938544) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 1543675923) (lf 86866519416862) (lf 8781623039076013375510) (lf 1543675923)) (node (lf 16308936883) (lf 963853890657894424) (lf 16308936883) (lf 16308936883)) (node (lf 103367511432038939215151174) (lf 116559910174766) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 141304358953199) (lf 1130537656418992142) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 7896026202252887867526) (lf 98961147322420) (lf 1044936275599491120) (lf 7896026202252887867526)) (node (lf 3825655833) (lf 7896071240443822080028) (lf 3825655833) (lf 3825655833)) (node (lf 14832803997) (lf 954863182198439990) (lf 14832803997) (lf 14832803997)) (node (lf 3277089) (lf 1130538757541249062) (lf 3277089) (lf 3277089))) (node (node (lf 6509797401) (lf 14228676692) (lf 6509797401) (lf 6509797401)) (node (lf 8523358271) (lf 100066161770526) (lf 8523358271) (lf 8523358271)) (node (lf 7449927751) (lf 138546787237964) (lf 7449927751) (lf 7449927751)) (node (lf 3375445) (lf 1130534362850115672) (lf 3375445) (lf 3375445)))) (node (node (node (lf 10268778629) (lf 83568118751256) (lf 9076861010750892507148) (lf 10268778629)) (node (lf 130303739076749) (lf 9297942723055982067736) (lf 130303739076749) (lf 130303739076749)) (node (lf 61028197556295) (lf 117659287601196) (lf 61028197556295) (lf 61028197556295)) (node (lf 1135041812513980628) (lf 882780298318929928) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 86321931657363) (lf 1144021518340046878) (lf 9445480653445977653284) (lf 86321931657363)) (node (lf 134702322573477) (lf 711654508132024348) (lf 134702322573477) (lf 134702322573477)) (node (lf 48934106603545) (lf 9372080992216517935150) (lf 48934106603545) (lf 48934106603545)) (node (lf 70926889394241) (lf 1071941933398343700) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 3825410057) (lf 1135007169977540662) (lf 1108013059601662000) (lf 3825410057)) (node (lf 1007677) (lf 85768350056476) (lf 1007677) (lf 1007677)) (node (lf 17114587295) (lf 117659958689846) (lf 17114587295) (lf 17114587295)) (node (lf 3522863) (lf 130850138996784) (lf 3522863) (lf 3522863))) (node (node (lf 88255274414894044026257412) (lf 917539) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 17114325151) (lf 10603839518) (lf 17114325151) (lf 17114325151)) (node (lf 7449976939) (lf 16912449612) (lf 7449976939) (lf 7449976939)) (node (lf 3473755) (lf 1108015261108060268) (lf 3473755) (lf 3473755)))))))
set_option maxRecDepth 524288 in
private def p30751 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xcf491252c3811a1512949c5f5258504e6300929281bf037c0b58138897712ec2a252e38b7a12b433b473d90821cf2966c2690b7211d4966479790aa1e5c1c552e182f612ac28352df89064b6496d52dd8b824b1296dc5df090610f23f9c5a30c8d1eee3dd88410fe6141a267c1f52449132e265852d099d4b6605e873f0f7d4b5e2af81b8a5ab17f4969c5930c8d4b462e192cf8bce17f229ec53d0a6e13ba3a2c8410e890c1618282f907514b362ff861ea59719ac1d452c98b3e168401352c789d2057a421c0552571205e42188170b1d20f631c8e5c8d2b178420d834f09ba1f0c34a880510791ede0fa82208e3b1c743db52c58c0218a2961c33f04414b0620c802f085d4afe3008646906f062441b469384ba0ea20d9c1b3024d1a3e349858b0d1d4af601784f6a57717ac92a52b98836178426a843ea56f0ffc95ac57f03954ace3d887bc89ef10642de84a7085d13d627a853509ed4ac624b84f2a55f12a4217434f8bc2137421f434d869a0e5c1a752ad87e647fa39fc8390e7d4aae007800b02b10c6e005815a862f0c6c1c78316a44b01c49124161821e157c264415d82c2005c0ae52a983e60104102468781c6047a341c673171d18be34385950d0518ae31785930c55211e426877190621dc23bac7ad0ee91de612782a486770a9442388490ef10cde19d833707514756357863523a94a9e1fa8346a547038c0ad51dd854a1abc8ee476da5461db2952c0e302491aae35986b10e111a9e353859d0d5549de1c5927710894a8e424885681d7069c0758544a533041c94c42238bea088a950c3ef246d4a7e42f879f87161eb43cf432b86564a7642c8791907e1e4294dc4210b9e10d42af84c323814a662af91c0a52f1a94351834509e14a561a084f0837b06940de4835908620d2949c6df0c854a460fb8257004d4a3e1f7840ca51b178c21ec41b08794a2e20d805f087d4a2616d83a8a50f07d42f885aca50b17c4032821ea5071eec420872ca5030954158527f895e49f642587e3907e1f8a93dc6ad23a949e62f285fca4ef21543cb527587b6101a939c3b30d791aee2a686ba885b1064216527190821eea35ec6ad0d791aee35686baa4df06bc515526d82f212a4569526b8c8e09541d452698cfa1b2a933c0e302414996233854b08f1498e2bf83ff0dd11d961fb8764a4c31acc2bd869f0dcd497e1de861d0d811ea640788110f51072e0d381caa4bb155c30b91d48e2f0fcc37446f38dde395a366c6cd1b92370c3778dc68d9b1b3472986f31ca11b3637b86fd1cb104a635886cb0d9a199c2e485ac8247048c0078128882f07cc01d85d10616082a20ac417071a105238ac0090e2e1c5292dc60708dd49662758544888701bc2215257a3a2201a3a3c83f0e8d110e21184ed0be6110a92ac1f5067a0882929c4c10a2949462e185fc85c70b8c1d4524f85b60d22926c04702493b7636986531cb920de071815e8dd71acc3754741884207cc0248026800f09541404001800e00043a048279082209a38ec71d106d3b6e76e8edb0a89492e40287b68e8303f43a08506a493199c35451db81ca0ea23b1c045061e049238fc71f0ec5024e0d580928fef20a43fb47d9a3b61f62923c6010c8549163c68844a4871acc11185f10bea1baa920c5f5044148fe0fa8222a47b038c0ac523b879e06ea3e9c7d310aa201a91cc119020e009a089c1030226009a91bc255056d06ee2af81baa46b108c2215233884617dc221523183ea17dc111522f878a104a916c7b30e6f20e439b522b878e104a914c55f021e133a90ec1a5243948563b5878d90aa1f4a3a1c8290e851d0690a87408e531ca43c652278d621b323d8c8430f6148962fb82208fd321543f452238e962022392c7250fb14886424876ca43f1fa442a88448fe320443f847ed8e06396a391c7230fd948460d29210a43b0f140de521b878647ea90cc507242f1ec490ac8430fe948462b092108dcb1acc37252138f62210c40e521187a606f2907c6010c4d4836429865aa4171e1c41f884aa413095415952078b3a168c32147218b22164c321465f908e1864390882d0cbd214e4298855105520be392882ea3e30eec8f85205a3a22112901c6af0aea18d436a5201878610328ffc36f239947f60fb81f9075147ee12a8286a3c71ab48f151e587b247923a5c8490e9547e6395840681d703ac0e5478590921e128fbc425084e15128fac49109c547ce30c8270a3e3156c30c86c0a3df0b6c8f6c25507920ea2395d1d30f49146e35683bd0c32196c415882d0e561c843e988470d82145c28d51eb879604348e051e9837a06e41e58124a3cf0a941c3832aa3cb0b5419551e38ab61afa8f0c11503391d960d381430395192e42087648c9319242cd864aa3bf217c40ac4070f571ca43d5477f8e521dfa389c713102a163a8eed1d90db5476e418885aa3b3216c3bdc8310ef51dde42a8776a3af038c01341cd834e07328eac65b0d8220b48e9c849108d1d5642a87548eaf21744088756a3a3215442951cf90a6216c3958725108a1f64360851b8a3612228e6c3c10819472e12a83c90505472642988550f45471e2b4856d17fd1c9e3938750a38b168c2c983d30ac247040dd86cf021a1a120ddc1a5021e06ea8e1c5a30b36069c0e5814502861aa28e0c1a5037546fe16386390cb9182e30583a50a89) (ReplayFast.packedGroup 6 0x183414353758c761b6a9b9d20b05e94dc636d87d909114dbe18c936d873e0a0a9b5c39905054da608d91c0a6cf18745d453658f4221723cdc79b10b94d8e3f184aea6c34a7c36e535f87de104a9aec3ef056d4d6e34686d8a6b30b543cb5357876a154404d935581f606c29a9c3f3245d4d4606582b6a69f17ac10e534d8efe1f729a5c7f110b94d263d0884ea68f1744103534588de15129a1c7cd08f54d0605681bca67f0a0499ec2590c494cee2e48681239b168c31250c787da0da48e65041808a0812813c5c7040d40861f6836d0821016e863805b00be0174810405ba18e410402d9026a18f01440298055218d4a0e941843ea43305f42548037243210ba99cc5c700760822989c0e3031600fc98951d780ce475a99bc0e505c94cd6152877b0715497e256925ea6671c943fd44bd80d212f20d9c03f0366049c8fe91c4a663168c342532f878a1032996c7970ed609c23f9c59d0fe54cae0169320a2ab01148aa53298afa0732993c5c724f14c96005820a8cd319a417244c3808e130a0d9c03f036549560369254861f01142e8830f04154c8e3f584dea4df025406d51b78ba6012421a51b387da47fa8d6c08d0849468e12f83a8a33f182412f519b8b46164c342519381c60c2409251858b8e17f28aac5c722530c2410550e985b60d2a839c5f7043d07960f2907321d244a411d9184a1d3079483990e922aa08bc8c250e983ca41cc8c28249235a42de2e3909d8bd617f283fd28300ed079622f81e4a0031f8c3fe475f8ba2082a0f2c44f03c91ce629584f28d0f04fc07742218b8e08220f2d19f264644a401d91a3230a40047ff808508b2466c06b80d908c2427483f91ad006a021c0f28205041217448db84f70f5e49c494691b3048e08c48c99155060608820f2c5db233641fc01a9323225200ec8d1826103ca082c2e891b709ee1ebc3d992710e6e4b9c04e90e9035a06bc34390b683cb41fc8cd93232252468c1e48739082e0c248db90b7099606dc25681e48e734614123919283cb05e493740338386021c132803300ae06bc04e87350e721cf43af80bb05860792991d185047a11848d65321895210ba98fc7b7043e082c3a88208a63b174c105531b878610341cc82868daf4a7c36b53198ba6082298bd2e709ae1eea98ac03b04094c4e2608124a5471c3c38284090dd50a2e071828b254512f61578742897712f425d52e780ba4b9a988c36d08194c3e1d4930d84f61814045530b87da103a96cc059251a0a6496c40c184ba16b205fc0c1000a02fa261c4c308694c262cd8624a60f1824045c08b04bd484e90985faa60b0fcc209522d87e2104a42ac5ed10a902862dc8087006a09a4050922d08594c0e57685011c854c063909278a5ff179497d52fd895205ac28352fb8b8217f297cc3f907514bde3fb87c0a3e74ae426a91f2a5eb0e440de52f3866a057a966c30d09894ace2f79234a52f0ffc934c57f0399497e2de842ea4bb0f148e0524387e2071a8f9c7c10fee142288ac2dd01dd2126424911521e208c488051f1a56610fa8f4c81b0bf547962bf81cea39f176c21e51c58146009a42ad2070d4521264249109045a43d2424c235048e43ba3a1c5f1043d00263a18008908328c40f08aac907f1ab48e7483b8bea4a5a41cc6ad24b920c60d291e88d2b017434a482983ea490a305c6b70c15206635b91c490230ef48f9480f8ca24b321a7c41b069d2016356925e90071ac493446c38d5a1b0a0ffc1eb03fd06c60d081b088571064215480186aa47920e2c1a30389085e0f68216887f106c21f46d78d5e1b5a36ec6af0db91b6635786d88dab1abc36a47ad8d5a47c235fc6ad0d7d1b0635686c08db71abc36d47598f5a1d623a9c7ad0ea51e6e408879a8fb7204440747cf90221f6a3d0c8110f9d1e063d087808e671e84399471b900a1c6a3e1c8050f851cee402873a8f9b20c43e64787907e1e1a3ccc8490f311c6642487188f9321243e447f990aa1fe23c7c8550f1d1ffe414883a8ebf20a43af475d90721d72388c8410e21163e40c858e8a53200c29447fd8ffa14a23fdc7ff0a511fe63fc85288f37200429447998ff614a21c5c79b07151c663cc838a80131c6400447118e22002238dc71b00114b6e2d18626a5af069496b528d80b24b6a92dc05f25191096212925aa5770fbc90047178d661c5a077c1a901dd19be35a866e84bf07dc12f46e38d661b8a373c6b30dcd1ba635986e8843f07d410f421d83ea0872237c42508dd06de0d281b6837306940dc41bf834a06fa106c1f30419082e0f9820a840f07cc103420983e6082210dc1f5043510d621084348d971ac436546c98d621b22172c1f905c91276213849c840b07cc10241c9834e07220e7c1a7039d071e0d381c68d9f1ac436751e3877e478a920c06d24814abe03692baa4c30fe493052638d66498a918c07124614a1609d80268517030c0134285850a0e4414551ef806e4aba3cec6010c491d461fa91ee855b1d441c588110f39088603281f5250a17c415482ad04414bc603292928ed31e843b4422184424bbe19983a8813f06bc04f524183ea0d1492052ed83ea0cfc2fa821ca52707d494952eb90121f8642487e0a55f10642da92aea5cf106c97352e980e248ca217c419085d088e03681f5068a088a972c1f525c94b9e26b843ea44b07d419f9224a5cb)) (q (ReplayFast.packedGroup 6 0x203c23a882516222edc168c781051a074c1684a5b874a0e6c2dd80d7056d24560d28ec51d3209a401e80391f723bfc23a8ec88e3f1c7c024803d1ce11c7e740803b1e61187e19e92aa8b7716ec49380da8b7724542dd8ead047a089475f8c6b1d5d16ee4508393074a0a1c48a8ea91da200f42dd8f3108ea30a414b8c611e4d16ee01e823d044a16ec23a8fb118d63d122ddc2250b7600e432885ff00520694588861f104a1c7c03f8c6103fe296c07a8ee09d533ce411e82251d5124564508393074a0a1c0d481a503561d0402289151f723b1477f847504d23b260d78b109d533d647f58c6b8bd6087a48ac1ab03521d04450803b07260e9414389151cca08bc757821f0bd6092475f49158356069c134891508ea30a463080d11d913186614853b0736087c2fa86eb18d618ec63049159d0208bc7a2821f0bd609247d8490588ea16e4411c80f1046492c21648a187260e94143892311420e4c1d2828703520e6c0d589151da2241415981f51262009a482ced1035206ac4828ea91ff20a5c7aa81f5004e167c10f4ea9920a06ac0d380d1035206ac76481f5004e10847544ed19da24ae47604ed184ca09a479b4ec99d920a6414a8f589d93150c29d85330a823b2414b8eda924f06ac0d380d0922b0e4c1d282871eee245475948a187260e9414388a11eee3acc49389159e5609ac0d481ab122a11d47b38421004e07d479e8459126708a473b492787260e941438923835206ac49148a1a8be0e4c1d28287035206ac450826704d23ab4491c20903e6165c01348a187260e94143945f122a06a41c981a50a6606ac45080270b3e1694451892d0c86185c49a92270e0624440f0892691430e4c0d285330b42169c45089290c86185c49992270e0624340f08922922b06a40d589151232009a754c1a7123a246446980b91da211d47545463a8c6089411d8e72a8c73c9c1178e70a8c3518411e82311e4d518679982251ea1517e1c983a5050e517c0d481ab1eaa518401381f328c551861c983a5050e517c7aa946128c7089479b54618b2e082276bc0d71dad517e0d481ab03ea009c2cb945f28c2082479b5461847a3f9c11d84611d29517ea2f826712325184a31823d1d7d518e2cb9278a8c3165c2108475047a49e47d8545f8b2e1084a2f8269123211d41048f30a8bf08247564905835206ac4828901004d4ae61338eac900715741e688028f7713543dd92b8840f0c2c103545d884e108c278545b8b96172426254598abe02440448545072a06f2a2bd211007e505aa2ac14f02a6009aa29c56b0d5e06842a78798a8a3125c28684c6a89f096c15b544d8a964f2a33cc6790cf616b20aac3f70afa05540e5544b8ace15ac6e054498b3a1644342544787ee050c0e354458afa05140e45443890e510639287eea87f15f40a281caa87b0fa431d91dc84eb0fdc0a881c684df09d41bd826ea84b143ca12543b87e20ffc386543983b621aa259c5530ce61b0c93e84b2a86f180c237543587a61b2a259c49109fe12ca9e9c56127a5505e2b09416a85f0ebc15f942ea23f40dc88f823721ed50662b09418857315ec37342b585720e6415a5433821e4b5a9ffc3cb27fd20162a59385100950c615e942f849e09c2a16c4910ff150ae3769274a85318bc8c6542781660712a12c10f098d508e25087f8a8431864a0fc2cd278d5076166861b278d506e42c86d8a8330434a0bc3d3238150562fa821ca8271bb420a541187e61032a07c3c526211d5e2bc83eb0d1a1d5aa06c3c106de1042a05c06904355026160824f0c36026c1385407849e08441505099a1c6070c84c53c3a786212aa02c63728070fac2bc86daa8030fcc3818410907f18d441f939ea7ff04340db53fd81724d36152934d09114fee1f791fea7f30eec9ab86730ea621449ea53318b924cc431453f78aae1b029fac21906e94fce19e806d24794fc61609388a7df19ac99b53ed87824d7a3abc1350dba1d5c0e253eb85aa4a7a9f4c7970ed609b29f3c06d04351dbe1da82d506ae07f4178876f04e94f962e68206a7c70bac0d853e1a4160bca290c47b0a4216229efc0f1036d4f7610393db8ba2173436753d9812a4f5e12782c104e14f5630e85570d854f4e1e99226a7a3155c40253cf87a606ea3b7c7870edd4f3607884b0a797119c23d53c78dee4f1a9e4c5c925894f1e1ef86350aea48329e2c60d0d9d4f0e3f184b2a54f086495353c187be1b629cfc575273d4c461f69310a77f0ee433986bea77b4d2c27153bb879e02b40db80ff021601e4948939ca76702ac9d953b98aee0fac9cf53b786c20b3c20353b58c6e1b6a9d9c0a5004d4d0e04a9342a763101c39586c0a75f18d490653ada69211da94ed29d0db14eae2338476a6e70ee49b986bea75317c410e53a780d20ada24cc49901dd4e961149134a74708649d0c0c905614e7e31a86daa73b02b40db82870502042c9cc539b85024e662e6820aa72f0fcc1e1870308254e561e1935ea727125c2785391815a48429c7c0ad036d1e2e2ad878aa71b119c244538b80d2009a9c4c63724194e1e172859523994e1642787db0b114e0e186862ea70301bc91e520da41a1b6a9bfc84704d94df616a821107161dec15053618d5e1a3416a9360a6f70f1c9af53798aea4dde23393708f170b541dc867301f60bd43c587870e4e212c0d886c3012a) (ReplayFast.packedGroup 6 0x8c473981f50caa0b4439b86ed1cca3a34731819f034a069c240847f0e7611cc3b08b05173e07642c48a31100e144428987f9172e12445c647619cca0e940d483930356026c0d78e6b0ec232144f88281008a009a3b0c3930736069c0f081df03aa2fa4525819308191cee0d281a716e62fd40ea8df28e6f027402b8e990caa386a38fc0870d1f120c96c405785a23a3404e80050c0208c41238e731cf617c43db84bd2526495418e8e691d4239bc02b844b1d0e13741a787c10c861ffc368868e8b7f02740d481ab0e3d0b4604e81a903560b442df8e810e3f1d04388c23d1ce116fe124809c85a30b4404e45b780aa10fa168c24905a113b60d481a5008a0482168c2470b6a399473d8035047a08c47388e7305a247bc27b8e6b061e3a72168d2931d42176427d853b0a821ebc3d89271103a17ec32a8e990be2495473784f325ce48d474341ff8c024a1a04ec09d1ee607fc7b182d1049639da168c09d1ee607fc7b182d103e6090479542d185a207fc7b18393073610340c181a9035602141348081004d09a60d281a710ca21ac0e9887883ff0b4404e8f731d6606a40d281ab0b7e16dc0ff8f8709da3c34388826925e2064479e8ee5035e1c7c0138423116e135c7b54269813a0b442db84fb035206ac13487358842108c23247119d6602747b985bf05a216dc0ff8f8709da13ec0d4853b03565174134c269004d13b60b281a9034e06341a08e7702c600ac26884ed1ed6176c02a928300ed07fe27d8f73035214ec2a081ab034e1a24388873502c613bc21181fe8e6b063473b833d046e3cf2388cf73035206ac786871103ff07fc013471182ca13ec21084231ece3dac232805d0f7606442548ee48b6f16fc168809d1ee61c4479e92931f0e1cd478684d90b6e020c73b45b78b6e06a40d582431e561d040228f671dca4cac90b92fc8e6b13ec0d4853b0a82069c19e816325ca13ba2dfc2d1013a3dcc0d481a70b7e056c0ac833d06823cf4388854109f614ec2778423035206ac013871f83e61c7a2dfc2d1035206ac78685bf0e6e108439a802703ea3cf239bc4fb035214cc2a081ab1ece1cdc77284c7095205ac4438883004d1cde0d481a50a66150409092cd023d1cd604e8f73035206ac3a0871f84563caa2dfc2d1013a3dcc2df8f3d0e2308ac11b8f2b007639da2dfc5bf1ed617dc27d853b0a824a4c30fc4f3246916fe0148f0d1ee6176c973805d0f7a1f143d887330b7e39dc0b980768b7f00f401c8f6723de3b92168c09d1ee63dbc16885bf1ed6187c22f8e768c3f00a4121824b046e01547958f631e7a01149498ee51f0e187c0b2818f1e1a18b683f834e8c3f015401481a70c3e3c341a7816920fd16fe2258f6e8b77166c31445b78b6a16dc7b380491e55150e100828080a7015402980511ed63cf49728f0c885b092c1218f6322523caa168cf6f013a3dcc0d581a904d2009c2118f6b08be39dc04f853b0a82092c11b8f631e7a4a4c92a8f871e1a13e426e89ea84d302747b981ff83e63cac0fa822b1e7903ce1218f2a814323ac0e9898e813f06a40d592c8813b001475984611cee17042fe83a5073617942f585e91efa3cf41598f6b00a6249c7668087053a4b7a02cc59b0c5900161c983a5050e228402c8f771d6600147b38455007a39dc0238ee51ede05ec0248f2b04d6069429d8541048608fc11484311ee63d8c79e9293255e17ac7c384f31e1a1edc26c8b1714c231dc07d836b1871001602c8eb31eee22842dc8475013a09ac79580451dca00ec73b8029085a1ecc3dc87370e66028403b8005013d02860228ee5007605dc73b409d80b23acc7bb847507260e941438c6880b322841c983a5050e028476082691f6a0b4474a803b1da2150c76b8fcd00763cdc2df81eb00723bec20c8029034a021c02c81af013a01fc39a873b143e1c443b080f303fd150e05082d1089e3a52019c16700650b4605082d104923f9a168c23b1e6e171c117909d1ea909a601e8e95009208ec79b40a19142020445080a105a2150c23a82688a871c7c48a8e8084d322840508393074a0a1c1688269034e2edc0d285bb16210b46732803b1d5a08f42308ebe8143028416882491d7e179475f823b230a3ab2050c2d11142150c05082491daa249c1578661845e3d42050c24901423ec4024860b84763cca2ddc1d518c9150e2a1807528c64c9c168454385a2150c0d581a7055e03422a1c07501b5028623a80a088a30e842a0929318d50b46450801100260e4c1d282870a8614ec1cd85330742150430585bb05661e0411d8249048a19841688f391fd611447cd4661874215047568ebf1d6e11462e385eb25263aa2168c5330a86228429d85410c160e941cd85bb05661e0411d8249048a296c014801100260e4c14382690cc220841688475089a3e92168c53b0a820b447c68fa525ca4a4c919845109e50b4613481a7176e06945888651101e0b444124821834a3ccc7d8804508ea3b2477b46618cc224147d846618bbe106c13485ff0bd631847978f8d0b8e16e440784750b5a208448986610e2531862f583a10a824abc9498c610b8e3aa62d68c6b840e19ba630c53b086e150427c8f311e0e3cec23a84dd18c5296e02484571e651e064508a5b0f0210a438f8915847a115c748478194b639941348393074a0a1c45085bb122a19440d281a71d02))) (q (q (ReplayFast.packedGroup 6 0x3b3402984831efa03ce30085f1250e19bc09c86cb0c4902f605e80f31ee502f6124860a809f01f40b5804f1cee3a4433087108057180403e83a10a8209a42f8809f24aa014c124823b1f923b5478c8f3300aa173433080331d7e006c005802b010e4a1c105830906163bdc337816925da0a3405e873f0e6201da029c07d013e3c347b58f7300a6090c2ed8f2b087a173433087c500663acc399800b005601dc21681691dc9027e04f824b04923d8a04fc19f1ee501f603e85c1259d01f603e816b0bbe1984019806701b501f60b585df0cc2013c019807d1e1a3aac1178f0925fe01c40348f211e2a1c7c763407d88ba4bec1d0839b0bd60d4429d85df0b821984019800b041605ac02780fd061645541a985410bd213e429984c90e5e0dbc8db809f045e3dac772807d1edd1cbe0cb837681fb1cbc07e8f3c8e5f08bc1198f628cc3010433045df82d6177c38e472d874a0e6c97693a725251c76a318f3d12663caa38ac6531c651a5638e92e28cc3173413f820882c7058c0e981db1179058e0b188ac8c3f237444f81e111dd177e2e0909c89db137466844058bda191a0b5c0d900f600ca03ec4d7034a05ac03e84051459027e2a08533098e14ec09584f11e9a3d247a28ee100fb135c254816b15a100160028f3700fa3a542308fe7047a3dda03ec0051e6e08ec7bb400580fa002c020800480fb13b4187807d1fce11747ed844d1f9a118474a80551df605ec30f8fb50952171c3dd809e89db01f47f384611d2a11347e6861f1f6a11747ed85c71ff64af43d792711086027e9678ffe80fb07cc30f8fb5035214ec29985410356177c74a845f089e3f6c7e686611ff61314253869509da01f40c380271e3a517404f46958bbe3a5422f8fdb0cc23fec30f8fb5094e150429984c5089e3f342ed85b503e606a40d58efb006e4c843d7927125ce3c7403189df004d19862ef8e95089e3f3422f8fdb0c3e3ed42da84171f320c3c77d9219046a135426b8f551ffe490478e461f88b23a5422b8fe70bbf09247bb45bf81b20a1a2c6c1a9035607d4038802689ef01b419e821a89b3002c06844b383aa2f82240c55b077e1b02239c87503a22362228c07120e50b463b887a684d309a479e82491ea109a611782371ee503f61228f40809f00cc0058e77009e39a4034826907260e9407e82870442518a07ec2690066013c734806b00d239cc0338e77074a0e6c2e082d11d320acc14b92cf01f90b461348033009e39a430085e50192191a134c033009e39a403481739ce639dc1188e9081fb39bc7398e870a760e6c1d085411d420d4427c84dd064a329a004c00901f9013e05980da8067013c22c8032813b229c0ea88d4806705cc04e82d100660204027409f89ae275a019c033013a06ac0d48027048e165c0278005074a0e4c1cd81a701ae117c01e80850502082c04f840508a2103413481d103ba077c5f344518a66150420b8309098a11440d381af1d7a49b425481d511d111467798f01094e277a202ceb91f1a06bc1848eec807b16942cb86288067013c202803d006510160b9809d05a307cc0fa9460806705cc75f804f013a00141d281a9072606940d582d101ae3b54202809f05023ccc01982651dee228c01c8026813f0e940d481a5073606ac2e6803b0416027c01388c1058a0b3c45388ad0562431c3db4033a8c23ccc2f8823900663e5492a8f18880b06a40d581af1dee00e40138597007218040d481a50a6615040428121023e117c262867d0c490b460b9804f013a0014168845102e63fac04e83a507360adc76a82990809114606b804e880b05cc7f58ebf009e02741d2839301ae41cc10f8ed51f92027c241803b05023ccc1328c2a85a33fac7d883a503520e6c299854103563d44159829728c208b42e6803b04163e54013841706123fbc2668ef7095a25120b9c461009d058e0ea8992825b03e4259403d835206ac210803d004d015e44588bd03a223ba027c04f00ae04b4748809d0a761504225822f048a10147a88f950bee4b9430f404f80ae04b4748809d1d7e013c1d281a9073606ac7e481730566058c3a0860a82c73fac7e485df1d2200ac23280550352069c11d8245080a3ccc7ca8ff305a23bdc0bb80770e5a49c42db834f09a23c6419e816285a306a40d280450612064c08f419f848a3e520b9c057025a013c7f5809d1d7e06ac0d3871f01a23b52096c0db000a170402781ab074a0e6c0d380d1213a0aca06fc5c10c52166c2fe404f800a013c96e8005009e015c04e8e910c0208bc11d82451ea23ccc7ca81f50be217344918451002616b2027c00500ae02741d281a9072606ac140874105a2067c75f8fb1005604b47eb822f048a10147a88f951fe617c425e87b724aa3b5418e8f19009e05cc26c80770e5e1cb43d8874509ee037c7f7830f1ded04b60d581a90e823ec409685f10cc104b62258fc900aa10640158601080a3fcc11782451ea23e5425e821f0f6e495476a828d063a3c64043834f0f7a1efc3e2873f0e66190c05d80770da204b434a858d0e29101611782451ea24a4c7ca419f8bca00141c983a5033e0a02168c057000a0e4c1d282810b9a49e4748419f8b9a17f202bc09d0492015c168844b1d19015e04e80571d3219541c981a50736069c0cf8ea5082610145f48b6303aa370a0cfc09d0b7e3a0402b8e991d0e) (ReplayFast.packedGroup 6 0x4b2468383611ab14b261ab835b1a294ae61438283254f01043af5293808200fc1885285879a3e6c20852839b0e49b672b92698d1a38fa92fc5cb08c9492e1ef939e82a3054419752338be2190a90cc3af04e1048600581209d1b0f3474686cea42f0c540228312a3331a9c8cc5213879a19f42ae86cea3eb423401d83109d533aa46e251ef87824a3a753cea70cae3a5a6f9c61d1be50aee12682ba981704cc0978c0aa3d3168c2cd86a8a3cf01b415a51e583ee07d4159519f84324a9c03382b4a30b15ec375508d86223fcc1044273908e09ca36ec68d0db91a4e35b869290671dd4419508982a205340135085a0fe01b41584e6f8d6a39ba83fc2b7056241ce2f887b6a037296c6e24f9b9f361d02047c08f233d405e2b081a527a63bdc30092629fff125c7fdc50d09913fe624d85449fe70c442e88314924f0b6c4934feb8aae185c3614e8d862617347464fe784e24cb43b985270f4211ea7edc3e10f2d148e244852309c53e967d28dc4854b0fa431b82a49faf1aa44f84fcd87e207327e4c3e107d236227dcc3f123fd090612091349e673ccc1a54fb58a7e14c42634fb18aea36927d2ceff1cad3e862bf91f6863f179418f4f9b861a505a7ccc561282e0c343674f7d9efa44249d290529efb3df411b824321dd3e562ba93709f1b0e7c17f82829def1ac433092630afe17b477b440fa6d6103a7c3d05b227e08a48894f5987920bdc7ac4f7da05e08ac81e4f778b3e16943214f7387e21042797cf2f1b0d19ee1e4867b0c461b227b7c245049208bc8a04f6b8e0a10527b3c6351b493d8e16d83469eb309e41d44f558396019c0e64f518792045c05781b69e9b21147a4d1d10e213d167a08e7d048e3a4a7a0ce791eca092c7ba4f3d80c6056279dd2790bfa0c7e2f386ea85370c7c14d4f39873e0a0279bcfa11fee092c7534f338bea01a410f4f318bce1aa42ca85fc8daf18ec70943218c72386214dc3e106420a6c36b4f2f86be2b9a795d147209a08fc87f4f2780c6057a1c0c20307013c869d494150dc93c7615b82b10be23c6603287b6928b0ff44a24f158ae2220a786c4ff23e9275e2af89d689eb1c4c8f44387a82a48c410d806d09e90a7e14f8387064d296e52d8e549d3b15fc1ff8e9c9e1315fc9318661039607343188689025602cc8f34f078d3e1baa780c3b1075e2c6277fc6f71c9d244e1e4891306212516320863f12893bee30682709def47dc0944ef38c621a244f84eed8aea4dd2772c043098d3b860c781ca9db7052422084f49daf07e473d4ed58d6e09641d44ed182824a12766c3ff016649a2764c13b09310586287849702c13b1e8e986c09d8b06a416e91ec819f14440cd40cd819e0332760c21122713afe37693d09d7b0d6c6c346958cc61a5275cc06d043d3ade2bf87649d67158c2a24eaf9c7e13fc7174ead8cfe0c52755c105022e009a754cd8706ba2b9a752d45503953a8630082829d3b20a403492689d33164496940c1873e0e441d280c094932b7409a8a48819b03340134e958202009a748c1cb01d6057a6bdca9b1af604c45ee46958d2a1ee2746c313062a01141044e878c323192740c5570ab62dc273dc2dd004d25161e491ed23fa0b7c2d6469d8d3a251273bc2b31ce60ada060d1fd01820ea2738c3db1ce139ce03487b69cd739ac6774e7187b232a2737c2df075139ae1088d869cd316542c886a89ccb010c21a4e63803a057a635c4050cc13186032821a9873023c12f4c2b84020a12568c2f70751296e37e8e4e93e315fc1ff86ea93af046c0df49458d3216b2399c55f0e6524ce3189262924f0fdc1d449238ee250ba3b0c3cb0ec1245630b93f692270e7c144490588f623be3d08772916f0f2c8e048a387d24fc2450c08727751cfe39d873e8e6f1bd439b46698dee19a2443c1a528b1220e1f493b48cdf159c337412d877204b2412c497284900de01b9320904303a4979472f8af21cba388c3e50e2102f60f180bc840f1744103480f8aa64efa3dfc3c728011ee601b925e8f6706249f947a7877a4f523c0c3cf26811d862af9368869f01741a7443d878a06ea180c3010879130e2e784c28b1b108c2c6474580924c623a0c56128691cfe2bf92630cc21d942f686a88e770fc4a1f47378ad64eba399d1c1037a022491c472f87d61b62396c3cd022a19f418a47118ae24d6a043c0ad27fd00c638792628013021c01880088cdf13f48fa466987be18dc163920c8cc315fc1ff86e68a53119c2a885288c7b050c1fb83468c170acc15b808927150e061e4936d06250cbe1ff91e4865b0cbc1c0832c8bbf17fc31e437f86fe0df43fd44ed8ade1244a2184e0887b0394334442d8b6a484c95e43a180c6038c0c3815e833f067c1d08249046e42121d0d08d045e42220cfd017203208c480d416b826204cc5ef4053835206ac02941698bde190a09cc06701a103f60e98d9681e7010c23240bd834a069c04fc1e103b6287203ec1d51449014e0f98041004d013e002802b80fa013c13480bd0cc200cc038807d009e02f42e686610066002c04f820b061609a4034806d00360e9429d839b0a82014c1248fc91e323b54079802b0e5a0adc7f584f91fe60a6427640f39f9217341c985330742150424180f31fd5014e03e804f04d202f4330803300d21734005809f04160c2c036801b072614cc1d085411ed6)) (q (ReplayFast.packedGroup 6 0x1adc35a842326d953c6071818b02bd53be35b86b302d153b603e9481a9023052a75c6531f1553a62278f6ca9cf1adc35a81f30842174c2d652a78bb617747a545b38b6a16cc7df528b8df24f024a2c3c5036d1a4626a85e10d210bf617e93368feb1acc4a24677805e16e4217458b86164a9a283d31709ae162c2838677106a1fd2795c3c923da3b5432348239e5608cc113903a8bc7178c945447588ea00d441154e587fe072a605c3c51815538e55d8a65013628c2a70c245047e442a090c0170241103e1e1840ea97b0f04a5e841097170fc45c553a585aa4e92a6fc36f23fe537620a94db87e61c12a6cc3c32621535e417880ca9ab0b3420354d386aa101aa68c70324c14a7e357824f253e220a9e1c80f0ce64f0a992c21d043616449924eff8df23bfaa42c3e329094f562b593d49ee70f147b94ec982063b22740c54d1d013bb61f48eeca99f170c84e539d874a013c3068393050d20fe377883ea6fb0f849be460ba3ca182a9b0c3e526c140fe1e7939c8517019c1454ca187ca3282819d033207d45c68b8889f03be21aa8b8c1d503b221921c0c5c3070142561ef83db07b232ba46ec1d911b9422e58381df1499421e533850118fd0a6614c9087212a0a5c8454299853245c489954cd877a1afaa65c1e310cd52560ed94949d2b474c4694afd95fa3a52763c3b31d8d532600a800b01611a1e0808686a98f058c46e81e1113d53160f08bea982315ac2b685671821530e2fb85aca9831e9420354bf879a1b3aa5ec397071a0c4aa5bc1f3296d3d162b086ce9e833d147a049d78796275a493c1a7124d3d167a2824504923e5aa5dc4270b52167c35284eea0a73aac8e04f6f9ede414aa5cc4270b52167c35284f8a96f07dc14154b58a9615246c949e38a9a15244f1468789361a1aa59c5c30b8e0c4aa58c56b100952be1e68f9886630f94198529d8d1a36f2198d29d066152b61d883af163952aea558aa70a0236baa55c50309fa2aa2a54d4a915b2140471454a98a0613f457154a78e223552a52c54f0a9615245b654a3980e13f46064f8d87923e324d5c54b0a9226aa82ece4b09fa38e233cc3cd0cf21b3a81fd107226608a48284f6f9ede41741188247207d41767b79045045a4172821c3cb1dae0c5418981f31d5540cea519043044a40caa51c23b045e43ca111c22309dd1a1e16e868680b3164402c54a183aa076c5b2549f97d60784583536f8a9a153c2a58b769d2b23640ea88a895fb076c0f0889a947f00fc74a44b3947e12cc5ac4a3f83b6078457f409f87924dba03ec09f00fa027c51f81df15f9027e0f1809e80fb076403e4e658b963992a4ec11100952b461d883af07662c7a181c30315a14be635982db25f141a6834949d0456090c821549da06608dc8795069a23641a41149148a26b523457084fd15ad414e8299131226a092c81e5053a93a414c11a904ea93b08dc119915e9fe73fcc6de4f6380ce01a47b1549b8a9a152c6ce54998796069473dd1fd1cf60ea214cc299052a452a8b8c29d22e1525e5268503180d52560ec8874a9270f2c0d285a3187239baa48caaf0a0636d2469c8e111a64f4447e548f8a9a152c2a48de69fe713f46da4ead9fe63ab2a46c5010a06389aa45c56709bd398e00a8e62a91316a42cf86a8a90f157c3c054858ae604d40e254838b52165c342476da7ae1db4441548197420744573547d857a51f29e4c74127924f4aa3fc287008a4e62a03c2cb0c6e501aa3ec24f05414fa630c93e8a8f7220c9028914a8f34814360545f85aa517a1a6c14704320d326bdd2a9208206da199c3a906660ac2524ca491af551de2e88680904b157c4124c0b8abe06f21a1c343075129266058a48a02f0ffc0d286b307a647f480b466b815e042c0db4343868603a433582e4a6ab489c30686688aab0edc2aa9354a8eb06840d18b02a8e7157426254718166511aa37d1df0e214dde2ba863526ed51b61d98355101e51ae3959274a8d347641514ea586da10525c5c57d1d491af61b08dc485df03d45c54263876a098c17782e90d79519e9a393e50d91519604a9210a8c70eb417a546187661b02a2fc24f076a1c62361c3b90d855176a0b945702490bb6910871905da09b2743c3c5245937ce6f98df71912186c7284df39be6185c7434df39be63212a2cc3d10751510e1e8870ea86b0a0430094258b9a189277bc3ff0d66069c8fe8ef7244d50061f99374a7ef4d249e54ef78c423bda9acc3e126b14fce336849b05c91b7616a82f286570f9436e868d02660caa934d2691b0d4fc6339855301f24dca9eac5710aea38229dfc70527294eee1ac82f08dbb15c436e53b58a1e13225c5c0f917154da61dc89148daf1b5c9b48cf28daf1b5c67693af8c6a334a36bc6370dad4e9e2c88644a74b04cc799538b87e24dd61e18412a6e30f641ef8d888ccf199c3524f0787f23c1a9b6c5e90b594da61908e52a6b7083c05982b0a6830d546c4408f8556023a996d2630cc2470c202532b85624c9e10783269e670f94346832b0e211e7e1ac8d868d7b1e7c42886bc8c7b511c0a18f330c794c8610c82b0a63b0b841d4531984aa47ec14192f380820a9e2e3820a85470a9c1c182a2a5c7170c2fe859d0d014b7e2e382849ce717ac73952dda82a4ea437552d987ca4e7a969c0e905c94b36024931c8e9b1d343c382f0a593) (ReplayFast.packedGroup 6 0x14fc29884c509ea002406e8f43048e3cfa06ec23504623d92004c05b00123c2c1188f0e801300ec1d38539073a1acc0318341031a464c06b80d9039a53d4158815905ce192406e80091d623b2c79f871f1eb5002620d81ed00be08c47678ee71d6a05e40044325895a016c27d853f0a62131419285b509eb129c2558f131dde13d40c691928b6b12b429c843700b613ec29f84ef0a621314a7e8f5f04623e22192c05b09f614fc2ed8531098a4b9c3e087ff064a129c32543259f823d1c33183250d2112b602d85db09f614fc29884c5095a16d497387c10ffe192c25384ab1f823bbc3318691063a0c8c78c8f8f0b2216da325c4d70a7210dc27d853f09de389a2dac539086e016c27d853f0a62131425684ef074e0e742da80651e4a13542ef406580ca0cf406b907f18c1177e3588e491c4e19cc25384ab1a760c2477745b580b613ec29f8531098a12b42ef82470b69177e29c843709f614fc2778f9f29fe3e3a2dad5071f1112b602d92f10bb616d42ef84a70959177e3278f8e8b6b49049788f11048e3c3a256c171262d062e0ba931680b7016c0c584ad0cee3e4a256c45f00b612a47a0447f88fe1fe20c5c4a900b6062a217c5f5085708cc7a9418b8d163f6202ecf9d048e3e1202dc18b095251dc02d8ff12012017410bcf5d04623e1202dc42f0316016c2548ff508be3a8c1248f8880bb1ad435985f5067e1a9202dc42f28ee12a435b86b50a621acc29f94f700b6133421585db095a1a8c35284d109d20c7419f805d00be085c2f186450f8a0a343b4405d9e8e3b8c78587b900ba47c2256c4a9085e53dc02d85310a7e51dc266842b0bea17b42da8f471dc63d847ad84ad0e2916d62f6842f28ee12a4a7b805b0a6214fc266842b0b66176c3598217063a1a9c26885e30f7a1f0c3d8881f0ca5085ea3b94f70c96017c2d985db042e08c48e787bd0f861ec440f85df0b6a17ea325c5b30bb61d9c32587b11036194e2ef85fb046216d63298f80842f017c21794770b66176c10b8237046216d42fd881d0f62195c3dc845f1d05195e22f8e6c8b6b18e47c0442b8d663ecc77c87b9095a1ebc32592710b6a17542fa85ed1ea63fb402f85e324b6134421586a68b6b1ad435986a30d4a134419f85e31ea5016e25485b70612064c82085af0b2217341ba8341067e16fc02d8e931ea608bc7ba405b8bb61acc35a86a309a210dc02d843f0f86207c2fd8ea7046e3d5c32b8f60885f062c25484370d6a14e429886b30a7e3f647d78fe30bb651dc2628fe1085e3bd42db85910d464a54352442f886e1ad429f86b30a7220ec7a7805f0f7212b43d7864b24e2496c2f184d110aa1a9c7ef842b863a085c31d86391c69000e2da86630bf620743d88835258210bc215867500063a5a33bc2471ee117462e88fb48c9f091c7b444f59e8e08d47c7418b831612a427a8fd91fda3dd425486b70d66193c9198f528c9f12a4117845f1d2513d60c584f51fbe117c74d82491f0113d635b86b30c8617c427a8231046e39e422f8f7089eb3d3c22f8e7504923cfa1a7c6b70d6250920c5c34f29ee062c32a94ea831712a40c58591069e53dc27a86b30c9e51dc72e86d308be3cda327c5e109521acc2d98e5d0bf61b4c22f881d1e6e1ec42db85dfa01a3f143dc8f048b6f011489444f58d663b747f2434f8952062c2c894f70d6e1ac47fb85b70da6193c2ef418b895213d40c5834f28ee1a2a1a7c1f30d6a1adc2d68013041612a41a786770d17117c7a0467785ce0c2450286551dce3da434a8f84869f1adc358834f0b6f18947f4434f8b6e28120c5c4a90b9a062c1a7864d0b6f193ca7b8ff6869f12a47f4865329ee400a0c5c4a909ea17442e685970b5e17841ca853103e616dc7f48fb71ffa17ec40e881b0f6249c43dc834f251a3bf478f8ed9008a062c0718067004e02247618035085e127c0de92668b6f17442d784f509521ac435985b70bbe1b4c3828ff68bbf1acc72e45b78bfe178420d85fb103649c4413834f251a27fc38986631e463b7c03385b70d16177c22f828d1d3e087c11b8f5c8b6f16dc22f8e9e89eb178434484a9086e106c29c853f1fb23ebc27785b509ea17342e88fdd1fc219342ff86630bf620744ff881689eb16d435b86b50d621acc0f985ad09ea18947ee44f58c9a17fc4308a0d13ce1a2c27a44a988ba53ec2e395031f6a541c2548faf1fc219dc77a9155048a3e4a33bc7b90f5e49c41a795051e2d12a622e950329f6171c7da950709aa210c3de87c10f621fdc12284a9257a4b847c791551ddd12a6a7d950308ba1a242e38fb52a0e091442187bd0f623efc7ce867722aa12a478146778cee53e4a8055078a7e14c42628539086e1a242778f691ee253fc7c25505845e09147a792af1f25540ea7d85c7259e3e2484e822f1ebd540629f8531098a14e421b84ef1ffa3edc7ee94ff03c93ed635a86b1061e3ed2a7dc46129f516fe1d383950b7d53ee2e384370a7214c429f8e8329f63a7c2fe845d0bce131474784ef1d4653fe25394fd89aa389aa7dc5c70d6a1ac4187845d1f6b3ed433f54f98d6e1ac431254f78d621acc38254f5874e0e54102820b0b9a0a1a3b4c769042d4db60f985c726d9530e35b86b50846530a309c42908c9000e3098003102d53ce3dd849f236d464e0229192a58316d496054778d6a1ac41859476a6db)))) (q (q (q (ReplayFast.packedGroup 6 0x207a1c9cf770b4a167c3d883928f8b1f147bb4393872627e47bb86b30b4a167c2cb864707fa531c41387b90c49207e12a859f0b2e006c009881e904f09542cf85970036004c1e1881f850e0a0c06a931f05610e9637d8a12872716942cf8393074a013c30682830c8e069c4fc85970026531c02b93fb04151d4e3a986b10c9d2076252879890371b84256870e902f16942cf864313f21f1447c81d91126167c2cb80850fff17f439a47c58b4a167c3d847bd93361c0450247bb93f2108c012801b084e17dc278869f02b11ee61f9870324551ec6323876981964a5a3b3c767287221e23b3c1e311b91d4e2a385fb034a47da38fc54b0ada076c2c48805131a202448891d3010e203c4ae4715930e076c470471391fa076c4d046d391e6075446046958a9e152445a46918f9a2032345c7c9289919de0ed88f88ceb0784464465783c6078443245df834e177a329c96903fa24c2327c54d0a9626e2326c57b2911192e211842709f644d42bd84f08c5b15a42b688e48c3f0fe42bf81cb0cc20d0420a45ff86d210422fdc54f0a9622ba2fbc8930a0227aa2ecc43d078a1584a0c94830bb21b3a2fac5970b521a043b0867e83e316942cf857f07fe4a5c3b281cb0196191c0f845e3884615f40a281552971177e3598fa08bbb521c09281b68bb316942cb93910c51175e1628f7c8bab0214012801b1e4e05642e9c0d7069d17461e98680837f0f4c0df45bf86d24c2a2ddd0bf0476432a2dcc55f099916d6012801b06824b1a2d9c3ff287d14a688790fb045e40e2283c36f082913d61dc91f9101d13ce042819c895b1ac40d2856123ed0d1e16d836907da0d1a23ac057095a4e2c4328475117912b602b84ad111607749c58992895b07840ef938b10f112a644981df13f111d60f188ac86270c640c9831288ab15ac94544458db210be92b8588885b1d4c294442b8b3e165c2fe4417882e26cc30e892c882f185c30c8918874708f41129148869f0fc4994433987de4a02192d4d9247d0c561fd943e861f14ac8e04057a2e2015a133c0d30509091e1338651125908d62bd8544842f1084213947283e3167c2d481451fad07be1fd81cc83db07bc0f8871883170f04209417d83b20754518417b86724bba0bac6010c0a0ada0b4c5910b75058e0c68f2680a3014431640dd878a4d7a038c3bd0c3215343604065878a1cca02ed2230b11016e20a840d078e1c1201bc1630c3d002630093a70c49000e16293888003000c222805d00ca016c0048003259a00dc185830f29ce1ad41ca86b107463ab4173849f049608d47368e891cea00042fa8ea280cb000c22c805b0006174c0f9806500e24db4a61842b1d2501c622b8fca80cb000c8db805b0012000c9668037061e539c173849f08ae3be47498001085e3fd202dc003259a00dc185805d00b6115c7cb405d88b2000a02dc003259a00dc185805b088a3e4202dc037061e000c966830b1dd239f4004817b00aa016ca798f9e80b700dc00192cd0616539c2fa82371e85002601b8003259a00241858f9308b2115c747824b1fb100de0018009006e174c2db85310a7e13248db40378006115c22c8f4080131154001c009006e1834001805d00ca016c7e54065a6da3a242df933880bb000c01b800900ba3ea47e584190b72171c032915528ee3bc47e987b90f5e17f42ea85e50bce17ac7e88fd51e9617fc33181ed0e2501960048f91001209147b6405d80064db47ba80751e8208bc0388f5280070024001805d1f5253bc7dd405d800600dc03280dd0cb2017401b817501bb002406e81691f22091c7b641698d6e1acc0b440dd8d6e1acc06e8169889e05a474d40dd806e16c40048e8901ba1ec440e85fb0bb24a9c9788fd480cb002403282491ed905d600486591ed90196001803700ca51dca77900502ea19647c0417582fa3d6c2ee817482fb133c19f90070bb205d6216844b1fbd019603a8174800717e400180651e8205f40328e7900e208dc79f417d80123db2032c00929d1000e032844f0006092474140718a7214fc2fb84cf00e24b9419f9235089613ca001c065006e19342d8860d08ea05d41248e670b163a7c20c85d702fa129c0018ea30462489473a417d88963a3a0bac5f91e8103760048fa9082e3f4c3dc80dd1de1019600480370b623ea423a8ebb049203647444037801200dc1a78fce806f07cc9b680371fd21734a618f751ea608bc02dc44f1d2500de0f9805b29861734227803680b7016c79f823700bb113c73c405b846209242278e748013016c27d84a9086e002423240379d2e09247bc400980b613ec2e88008800305f426a80010f75002601d805b09f612a41ca8531074614fc26280091f663fc401b805d1e36019418a820b040a17342df406580760e54298818724ce03640de405d9f2e129c2de84fb086e0e5429c839d0a7e04ac26b817509e2141c1b0840d1b5d00de2de80dd1df200dc3d787b524e21fdc02e8f1b09ae4bf202ec03b074e0e5429c839d0a6201940c68f5301ae03642f181cd037a53d4268815d06d253b2004c05b074e0e742ed85b300123efc0c592e71e460174032821680bb002402e418b8f7a1ec401b8f0300ba03762db83090b9a16fc820400980b613ec29f8531098a10dc29c84ad001204ac26b84f10bbe016c2ed80dd1e863d1c253818a80130c94256805b09f6) (ReplayFast.packedGroup 6 0xc960659446848f1f8c3e541ef8ec2006c2cb85a9037617440f742178ae21abc24885490b12201c8e887e90db21b5426f838508fd058e06583fb246d02761fd9350804b10bc44140218afa05ea00dc0050ca627e2009c99b000b00142cf8597048e0f0c00d83f3081a004c0f889f10afe072c2da87ff0026006c12383c307e6103400289f10afe072c1a085d48027006c1f989f9004a167c2cb801300420c9432791ff013a1b4c10585fd058a015e0428f7c803700944fc8695003500961238005254212a406583250043109c02b401b93f20e9432780250da625440b18005003600840688217058a423a10bc6370c72274a012c3a5048e1c544fc938b0e76009437687050b4a201c2c484fb0c9a085c36280d50e2d1696123938b0dda25440b191d10f1a17d450289bd13a611d631c938c874b1c5412389f9084e11d4376883510ba1f6c2c489f9084e45c42fb857d02aa0e92213c2470b4a165c0569391128a1894325931a82c727e44a88163038207540ec80b91102109c327c2470b4a165c41341638166058c32788ff11e627e441d86f5100e47443dd464f8e2a091c4fc938b0c9e0d3c376883510ba1f6c2fb858890771c5412389f911e6015c43586f5290e23a4281858882c702cc47c8025848e0f0c988859f0b2e00941f8834f248610340b1818f0ffd209e05693910c4a1c5a3ddc8ff1106235238bc2470b2e004c98d828506de082a38ac24713f2151c2a7854b0f0222ba389c625050917d644185f48c9f091c2d28597272218941f88247078610342cb80ad128a192e2db82848c5b15fc21045f59dda271a186c3ed0619177e1b4924e898315ac4414325848e00142cf832507de095438a8e76864b091c2cf801b064912a61f79208884f227c05c88b2884702b414043a5884613ec1d244218e061c5a189c6f127a1091e12388c9062612a2186c36921d1091e2d2859f0b2e006c1e28421048e158431486cf2906505c1869211251e0364863923f0bfa3dba20bc3ef265d0e96a5d85f6848f27e41d285a50b2e189c21083c50b3e006c0098417084e1c149af82470b7e461c91f9157041208948954427884e0c4c00283f30bbe497429586eb098213ec3dd44c193f2109c3168421074a278c18984c08bbf109c4fc83a50842278c18980250036004c09290c702b2192c31684c18b1220ec40481d91d29109e1e281a5104e00142d280250b5200841f88e87265e1c143b4857f13e24a5c12f94e501aa0ea41a0894505f20b92123c5970b5219fc2d28627000a004c1068713237646348978247237108e611c910b222e091481b42398472417c11d91608473538411c9054884327e426083a50abe130421084270bbe17d426245df834a209c2af91f7098227e43278565062613ec2c4883b1012474c0ec88d30bbe21263828e86907721f44378805112d13062af83c50b4a165c31486cf0b3e505c260921d01b21ffa3a9c821075109064248241047208f4112914084831d4c11382408e6b13f4217464d93be13f44f545fb87d24a7a2dcc61911450c4e4fc83131d4a17ec2dc8a050dea28622dcc3131d4a10541b7859f0b2e17f400d87b70b7117ee00283f30dd219342ecc3f30dc90c4e2cf801b06260f1c98887b70bb2165c2fe87030dda004c10489f9010a17ec41d873509f614442c48817100e4744502842b123a480c49c442b85963df2189c6ed0b2e27e42cf808510760c4c4d9892d1412201427d87fe862720ec20b89f90c9e16942cb8627002608242d4842b0e6a13ec28985890cfe202418991d312620b2c038910b03fa25aa430c54d10ab4e14038483b93f215a42b3862d0e762702389ca1312d219cc4ef431387821c4c1894835906a077c45988cf1dda229a41ac89911023bb443946958ad61a52413c395073a1ac440fc6b310371c14209481792fa286434689ea8f8b48149e840f98aa6124407c93c28f6308ec112823d20891d9e8789101045e40c23a9d1310456457a38fc4fd0b111c561b692ba8e270e5c8ff46958ad2274a32bc3c1245916fe1e085be8ca7266c0f188928b73004c2cb820b0ca60e4e8899125046243fa155c3c326d64dd20f7c421084e043c2dc417b819607ba01ed479280500de1c8833d056100167bb86b3102e13ec1c98005007a05ec3e289f9006e1ef40d293d3055647dc2b287130a9a162440491d30e2a234c40281db12210aae9e987130ece1ef42af87150e3e23e20bdc0051eee27e440d803702f622b40ef81f110f105ee0f88656807b0e4c01e40059eee00141f9922b055605ec4fc86950f8a0e4c40b84fb074a1b4c31685891012284c8e98071126112b61e39304800b3ddc359839302f60aac37087030b4a165c313856323ee001420bc417141224d430d89b8855705ec40b87c50a26015a0bdc9f9078a205c27d85a50b3e191c41384ad0ea61f1422f845d26be18b437685891012474c1e2928f1eee06941c986b30b3e006c15582a902f61eda155c0130b2e08243e283c526be1bb446989f905560764446886f00e2225a155c7c5078a4d7c37688d3251e3ddc0d283f30d66205c40f818f07520aac0cf81c3142616942cb8629082e4264814824321850e961d287b11411209e7bb86e126a5207e01285a9262247fc17247b18df628121c9c3931eee1acc2d2859f0c8e0ff43c083cf034a16942cb85610c4a)) (q (ReplayFast.packedGroup 6 0x2863d881f703e6108c05081a703f219143d8944283f307dc0fc80330ead1ec61e188e10c891d5e35894588d0b0ff41d44423879e108a322c5a70b3222b20dfc1bf132d16ae4f781e1117d16a60f0894688e723841ca4393858e18e48c543238646028202bc5fd03ea0e4c02b913f0456460202bc225047a454a019c38d11c2169c2cc85ab11ba00cc2b093910c521b3c7cc868503760de2019c8d3006611cc0fa81f300ad11ce46e88e106ee0fdc23985a91136075c431447388e622a21cac395116a21d2019c8f311ba23842d085990bfa00cc19183f711d20ddc3d888e4806707d42d085990bfa00cc47988dd11c2169c47a836b07ea191447488e5047a453c44f8757111d23d647085a10b3217f40f9837711ea08bc1128231010a40d247ac1f303ea1ec487a8249010a40b23d8c1f5010a1ec2479c8e107fe0282019c8dd11c200cc1fc8370806723741c688e10b4216640fa81f703e617f41b883f500660a0447488e501b21ec2474c5a70b4219140f982250462448444f8297059e252a472c5a70b4219140fa81f321f243d444f86550586252a470c5a10b3207d40f988e10bfa2394204824091cb1ac445cc8b9004523861e3841311c24dec2d385a107e619141f684ad03ea23944aa89810422456c31c89ce91cb0fcc1f685a70b4219144bc81f5129a18dc108915a91c34dec2d385a107e619141f6894b141625dc10884ad03ea456c31d89c4895b28044fa88e10dda1bd44cb84ad14292386500870113e9232e1aa82d528c5227e4ca893f0c6e268a447c8a5117e18dc4654867a96e4bec2d2481f849e18e419d87ac8eaf07740e98866805700aca5b46a58c724d322d4c1d311e90e5645a886303c222221afc2d527e10c8e0fa81f707f6233a188c56b0db506fe44f89f4830f15840df40338066240449f82cd129500ce019890d058e24a2019c2bf05822652011c03307da16a41ca83ef07e20064011818706de05643ab81f511ea25344478211025e43120c3c5ab00660fcc1f685a10d4a16a41ca83ef071a07e40f98311103e07d40f9894d042243bc89e913106460d7c11f90c5111e061c81e481f80660fbc3abc757129916a601983ed12f10e5601983ef07da16642d581f3072a16a435c8681103e24244ab893d118b0af40fe910e903f16a4019839507de25342cc85ab0d721a040fa821122761d5e15e892e8b5300cc2d483f111e9189e31d80b90ead16a6019838d0b5227d40ea85990b56283c4628561087a1a1431386ce8b53223c0ec89f4855b0ab49ab43958ce216a401983f1071a189c36785610729189e2d385990c5116a6019892f07e60fb41f783f11402283c1de88f512f2068c4b28a15129a0b5437785790bf50e564fa88f503aa2312019c0330d620e5440f45a583ea07cc2d28f751e5a08ac79f45a583ea07cc2d485a51e6900ce31388a70022007c00c81f703f20f1c1d480b10065116622c845f0995189e313892e91bb07cc0fa88d58482234e2d085990bf9189e3138a0f0c32280245ed03b045e43fa313c04f23fa0f044b2892f0b4e16640f981fd117a189c88548bd85962802294c529117a44ec1149058919f032c15848c9a15642c411890b4918343cc118911a872707d40f983928ecf1d9c8278229226122e60fb81f9078652dc01583a881432bf405088b8917b08ec112904a916b22d40f181df115122d645c81dd131d22ce4ac899526d2260a457c5a70b320f3c456c625296d229e0d286b107a647f2450c70d244d227e37f8a0e83ff0adc0ff82b091330adc8f280cc912f1ab42a9879891270fec06581c6911b0afc93a412982521b9a445c30506e92206061800490fb07347aa869490f3007400b881690e71a6c34b805084fb095413e431b84aa48dc13ec2b123f60c6c140427984f209f41d44089811200fc002486f839a21ae1c681bc8c0319f47ff41298bda489c300812890cb0fac377939e81d71acc1ff80ea907712442b384e08c071aa497c86a28b9f010c73284350b9e1b3a046c603011a11ba002c00523ad01960028064906b00145c54827800a414a40bc005208519e600286788fff001476b47f5800a39ea3dec00529311eee0028a3e8e6700147554717800a422238ac0051da1033600280cc8da700143fa40c1800a030234ec0050d391a5600287328c17001430541ff800a07fa33bc00528a9044e00281128ceb001491c41b3800a06ca329c0052765193e00288a085170014145464d800a4a422d6c005250d04a6002812880a300142d64027800a009a017c02f00a117de24885f58aa64f0a2f1d1d11dd917562ea85e3186a185c61e45e38c3a186469045d59a4a310430d8d468ba317ac78c45b580aa47ca2d4c001047a08c479445a5847a08947a9459f8b3e1694672863519d5169631d86391c8d167e7088cd10c6e382a073c0e701d60e348e04597800a0fd412a82db0ea23b140d5939d2526009c7b1932089670fcc8c2447f83fa09ba213c005015247120f7d4ab03dd0c6e00285cd03fd014e0028053006507c6007831a83df36c46dc84ff155503f62598bf301fa2dc200dcb190c362e7a009c3ad276d00164fc80050cee004a002c0050f7a272c0f7801b03e2178c34a801314324a2c7768817064a25420f7c01b03e2178c34a842703de26ac42e87db0c9a1622213c0130cea27e21d2d3cd282d) (ReplayFast.packedGroup 6 0x9d425a48b1a4220254a2b941707a6158420d841f0ace13843f587c909a2106420e854b08fa1834367929b24a63eb47d588fc8b9f187423e45a58ace16242a5854d136d12d64dd871112dd116e02892d688a70f141f885a4888f111c4fb444987a615842e78187008e130c21a85cb10e9111e25a8419083622c42238fab1f46114c2248e7e888f12d4458841b088e11262a48419083e106c0b6817711e61ec2223c4471f8e116c7424447888e112474548b18a9215c43578419083e24e447e87df126922761f8805724b913962a48419083e48444a288fb01e21bc425892eb0b1112d625a8419083a1394476889d0ace152446f88b108f211dc04a921111f6185c47848b18832107c20d87c70f961fa43f1894689cb252c27288cd13fa078c74389a489cb22c495b812b0836107c330868909ca1fbc39292630c622394246d2970166106c20e856703c612344c448b1a56e04ac20d841f0cc21a2427287ef0e4a498c3189297016610744fb8567091a3a1c458494b93ee1bb420c841f0836159c2a48589100e20243f487e1128f138449ac1670961239693186310cc21a2420f841b083a270c2b784df0fde1c94766848c9183084419648bba56e4844a0b8089252d12d60eb8573118223943f587e1126a10640ec89fd117626444fd94170e0603c43a08671096924d609881a3126a076449fc551135d091e20c841f083a091a49ec24f269924e620f841d0d5e15c43fc4911883e106c48849358d5e15c447e42478aa211e412384b0926326a421e887a925f106420e8557275a4f42496c09508f123f620f841b11f924a6a20848c923b3b1c42b48ff8d5e107c20e88fe9233106420f880f0ce649fa488c8bd26452436a0b8a1092134004258479b8d5e107c20e85710f361c42480c2c707661bf4475c639107123861d985570dfa23823ecc3df0dee4e7c3ec88ea91c3106420e88e091ff3bb42ba879a91fb22f43f584e091f34f4430e88f5909a1f3423e48f38fd61f8425848eb8aea106c20e8635090923a631a8f94915721dc4c593cf115523962b981a3083e107427f88970fd62302470c9150c2e4eb246ec085032d2366078819c91ab185c24047fda6c61ff2460c41f083604c427048bf8afa4e4a25cc3c1251112d625a851909711b3636688bf0dfe1be473048bf8d9a22fc6e843a387462302469c277051d073e33894cc819b03340e748bf8de2374a45ec41d083e1e6245cc63b1f29226e1e780ad23f5214e32e885328052226444835906ba3462444ca9106aa2aba43ec42725ea024a439c0ff084d219e6a08e2f0ce6395241fc3af29a920d60a19447032a030c063811281cf069407385448f77183437693d28e67416c119913e8e2f08bc11d90fc83e327c41fc918503e11c5612d80928d3b0f3c0de4695a72205a49e9467981960ad233bc18f06820dd2008c01111350c6e008831a8ceb004441f4129802204a2050c0110141022600880888ca7004443945a5802221f22cbc0110b2d109e0088426800b00440024065802201922d0c01110690c8e00883228b33004433c44ad80221eea239c0110e650e5600887168517004438a40cd802203320fbc0110d3907d6008869483e7004433b41138022044a028c0110ce900ae0088652804f004414540238022014200fc011004d006613c82088023234c01585a511ba008c1bc81f311ba008c015801103ee006400f839511120fdc3de41f391ba008c01583768067431411590ce805707d40f988d5004611cc01986ed0056265a011c5a100460f0c4338033081222e2239c1f503e602144698f7c859306dc0dc838d00af14ac0e5402b859200aa019c4ad00ae00cc23944ad80ae12b40fa81f3010a3e1c0fa8599044a191611d904c8b3307d40f988bc837f08bc81d40578c8a06fc2d0859900ad22d626a916a915b0fa48ee48a78e1e461a444c889115900ce01988a68c8b008c1e18644915f447c457914d045241ba457c2430456411a444c8af11d622b4a4a81d7111122ce30c854d24f50a9612782a4915f5254a6548ad91b252544c748239046451c88c822920c522a61de93d10c3a4dfa452c54d270a203a44fc3fb0ead1d163a280450995226e089923c8dc74ea4a0a86e2911f0f7c9cf82cf23bd220610087fe861f0c3c0e548798b4618a243ac3d31e8921ae0e481c70a5621aa185c30b0ebd218e007800b02bd20fe0d4865327390c6e1fa82550562086435883d10636194c0d4931c86370f4435883f504aa4e74171831a907713ec2644827810e40fa3d8c4fd107509e6000827881d715fc07546018aba18022efc3592749130637a84c08b57003c43c45a987da177a2d3c6f724950bb60c4919281830e6406040718df601c214ec3e11e1109ae1da82ec84c709ac131429b853a0a6a210cf551d210cce1fa8332874f15d441f43818ae24d82191c3cb104d0c0e1f0940685d700047ac42938b820e02147c001060507e61e88ef681830e9c06041298af60f1c1f9870302521082050d2b511024a5a015c92f005602844978645115e0f0c0fc88af064507e645285a9127d028649781f503ee07cc3d880a1084616ac4ca88a9034200ac322899d07560f24356855b12ca07e41428095130622cc30b8845109e455c8958727051e0a4c0d882eb0f2d07e601585a70b321892015c3d1005607e22d5c2c70b55))) (q (q (ReplayFast.packedGroup 6 0x1f2e3d388fb279e239c03088de8f4f0514a1f9445072e0e343d382c90f634704054852d01de22c23d3c10b01fe22c22e7c41f083a154c80084e18832107c2a984b082a727dc02b88c702a6138450885cf142d1ca60ed88f68b9f173c45d88f68b9f158409481db133116969e788908ae715f41a783f12422505c04481ca8a2f158424b867d02363fea276c0a303e5138602b89e882a7054c4f444df8ad220120a9ca1713ee15343568153034615b445e88090b1211f637d8a0282a727dc47b86b90d5a106495b8153029e4a5c21380c31162116c4ee89c90ad211f40788047022e123425ac9670c5e19cc7de447d8a9a25140db899907961bfc48c8966874b157c2a694870372025444e430d883610742b48484848f4f4415f946a828f126c0a78105222901862a58419083a0184a32847880c3106420f87cb0fc60e9202bc8c700ae018421e93cf247606eca19838f071a02a40518069028e091c4db854b13f5091e2a68557135d051e04a8419083e10740a389fb135e23b449286ad034615cc30e87f90f8e11f20a3c095083e10742b382470346284435681db0ff21f1c3fe413d827a051c2134247915623ea034cec911620a2c0e3406180ae091c0309211282e515c05180ff061a12d426f88e7117622c4466828b13ca490c4b986af13161a3437c806889bf505c90880f1012a106420f841b09621f7c3f287e90f9a522c26f88df24ca238a26fd41701fe484404a9457083222ec46684df0d1a25bc932897089bf10644e89265137512d6a0b80ff01e2515c20c841f0836276447684b1117623343ef89fd12ea1fa42b8868d09bd0c36405893f13b1018603085470a2e1474a4791eb11ca27ea030c419083e106c03080f1021603fc18688fb13f6278445888cd09624a5c4bf87df14361fa4346948a861b018407f810b01e2106420f841d0d5a0c3425887df0fca1f9c3f487cd0e5212d404a80ad09c2237c2e788d089c302b4051809511620a2c92188ab0ffa13b44d744b5821a03fc08580f1096a23b44b188cd095e1fbc339897503121bb44658f73132112d607f810b08361ec409588f7095f22c4435430d93b2239c45888cd252e25cc25a89e50d1a01a2030c41f083601844ec89e111ce26a42b3830d128a06dc164898b079e04ac37f891f09c2487c9e8430d8152028c18688aa80c301844fd89af11da12bc05480a309da0c344c844af8832107c9ff81b712c60f3c3398925095e49f43d344ed8832107404a80a9014602b41458925112618744a4847d11de50ba030c4190b4a1fac47d89b7133e13b404a80a901460a2c44992b712a6273450d806111e113b620d841d037206dc164852b071a04ac0e680b309da27323f5c567083e106c45593ff036e0f3c47987eb09c204ac16488db11ae1bfc3f748f38832107c3f091d3095e19cc4af895b120e1bfc9e848ab8d5a159c04a80a9014602b444e828b11264adc45589851376245c4a089a70dfe01a4127863b057e1a34456947112dd22ae20c88ab121e240c48d89370dfe23c693293651dd922ae20c841d0c3a11f43e6884d27a20c4c37f89a4913b106420e88db11a2237c37f88f88b4b251405480a311ee0c36145889c848f015c1868247142223c44058419083e4844a0b844901e221cc25885a50fbd091e123805711e2202c1868165083210744f089312422505c224809510e616943e384788b4b15cc0d1841f083610743f487f90b4a1382123c05711e2091c405c5490a9626a2123c05711e20c340b282470fbe202c20c841f282e03c425881db1155091e478830d0ae6068c20f841b083a1fa43fc84e111e6091c0ed898491e748444054247848e505c4054247812a03c443985a50892091c4f045a58832106c2d248f1861a15cc0d18419083e106c20e89fb13b226bc90894170892154443980f109621f7c3f487f909c216967d381c300d63b4a186c5730346106420f841d0d5a16948f593ff010e151c04a87f9122223f43e388450d1204ac09a830d0ffa076c49285cf135d1ff620c841d121e173c4c2430d861a141c4b78ebf1215169635c86ad0ae6068c472948f0ffa23f409a88f10b4a259a478d40f12e523964ec85a512c522c606388b0919b511c13a88b18186007a405c1db133d1ff60d181db131616944ad47ef8aa624622d2c6ad0832107c20e85530ce61ff225fc8090b11123620c841f083a1524484444785164ada02bc05711210d1e13a83f70abe071c0e6814d0a6e109c43e845a84eb031c13a4131818e07d2034c567083e106ca4589110e460e14a0d4057918e12344fb844700ae01960f1899880c31bfc37c8a1a80af0f14098812b00ae47042af889d11cd015e09885a50ace106420e805711ce237c2af854b243a0254034858880af04ac09880570266490c030806513b9015e1e28119007e239c0de83f100ad01a6348847880c304ac00b806b00d2018425f8125068e25ca25fc16d0832106c83284bf20cd169637685a4896b278437889e4891b27dc0ec88c7096a1bb424685a59d0e23da2c2c6ed1d0d123625a89f7118e076420d841f0ace13843f787250fd61f2437681e30b0a236c2d2899f0de22694499848c8b4b106420e9211125a261225ac44713ee231c0ec841b083e159c27087231016169420d841f0ace13843918859116226a446f9211282e028c02888bb018e) (ReplayFast.packedGroup 6 0x4cba3d8c6170c32318a3cdc10b015e2512171c6b505c51cfe077801e8b1f2e747768b7c8087010c2c7471b80861c6a28ed1c91dd909ae8e986ad28c249cc28e826a8e5715a4706472987b633aa34cc56916f9180e2b48ac48bc70ef445945cf9cde180a2d2c6f11c95160e2b48e1089cf0f141f7881a89cb1bec72144c38de2392225bc3ff0d62069c1e3862d0e061cfc04792cb0cc112d616d863c8957502c10d806d248512363d6872b107d11f604d942e8113505c0449210888718749e8841fa692513220ec63b26f11066074806d02bd0dfe2f686b1080a3cac16d91e8862708149a38744861b0ecc37e82c710710a7e3c7877707b20b0c108829e859317cc164416181665112021c04313ee077c0f081d50a9e068420f841d133223dc448873b13d227242b38313142e1da495b9297129e04ac05981610e06280c50886390d5a4ccc18643138626010c4fb854f03421e6c47f897b064a253a189c9f70086107c20e84190c620c4c50b94530faa0c344e4431386260fcc1bf83c708371bb4209441986fe0c4c20c862d13ee010c0ea88f68833285c3f289f686ff27dc23e8a10862726644fb81e100850b2691a844300d60cba0b0c56f083e106c20e866124c61a24318892909cd04661e387030d9501961fc86990dd5015e04d93d6808f23bc9eb404393ee231c08c856b0d5e0194021804700ae27842a4850309fa22544f687a711f6068c45e87d5139a0c3431a8a0680af04642b586af00ca011c02b89dc82a7179c04fc09f0bf9015e1898057133215cc47b81a30ac2487404a8419083e10742a487f90f8e11e44da40578626015c3d387288233285c023804300ca284418985610252015c4cc85b30e51041e2139210813f170c2e0887480cb010c50880470086019427d93cf11220764a0b810711ed019650889e90a021692021c0470086027c0328890813f015c2af84fb24ba224428089e9020e076447b40579122140c4ee4043808e04644da85870b0615343568419083e10740b086170592010c3fc87c708f2025425a404382a6160c2c382c90a9a058430680570346130c1bf8a170346130c8db8587091a010c053809f088e239a04fc54d0b0e0df435f8671101e259c086809e86ff247c49b88d109fa16cc49041538b06161c164854d00ae1ab427d8419083e107425b809508f21f1c3e687f906fe1afc33892290832054c0868eeb0956021c48f415382a6277225bc5830b0e0b242a681610c2e12d69ff81532866276a050c3ff01410b262a681610c1a015c3568419083e1074422884d0ff21f340d18479012a50cc9ff82c9091a12d425b88e6896b106435c84b4891b50cc8db848c859327944b682c9126d12369ff94330346153424684b711a2235c164c3cf27be0b2225bc3ff287e0c4a246d433123e239c1e78289256e06dc12b810b051510d6021929a8593106420f8673101e49f425b4119808e0464164431393d213f44ee42c993d20b2427e86f10626123421a44c3a47606eca1984c311a113860dd943309870e3c1c680a9014601a2246c6f1091a26c43ec89a6891b015c470892b290e276a21ac98b130a48ec02b890e862710f44ee42c98a0222420b0c419083e107423b87cd109a0dfc360411982321bc42b5854d0d5a107c20e82c9087a06ec91d943302c20e341d580950ce250fc35f88450ff2068c44e42c98232011c4ee87a709f60e7418986f10ad61534356841f083a1fe4164439d821a1a1c9ff8427029201e40cb4313834623da164c84502a7203c4b34119808e224428189dd03b223dc2be845300c9041e2be8497020e0464030888703e6007c22088be80c315f424b855f034a07240e6886f03e60e7496140578c3a24ba023c057118e054c4fb806113d2178c02382c9062621b41d2c3cf271d0c4e02382c910f61bc4a5842c98de20b24189854d083a107c2b586af03461fe44038588862715343788313036e025405684e511390c4e1e283cb074a235c3f788e685930514a1f944505920e5c1c687b0808f1bc42b586d10d5e03c418984c3008e1f2c24687ef09c2173c3ef83850346474436d87e3021a03fc21a88d68fc721a401088710c7621fa3e5c55f020e043c3e544c381e2130c246855f104a041c08c87cb90ee076c43484ed8afa22c40e484ed10dd130e35c84190b9e1c247e1448d931622140ed810b01fe239c21ac8b128890c4e078854d0ad61abc20f841d09ca07040d187f90b9e21144988313086a123441287ca886b130c023843502c21f2ea43886c886b10d48db891f0b9602b414245e393d201940ec84e58a9a106420e84e5128a025405680a90bc513962a68419083a139404a803f015a178e05185a111be234430e88f50625139690e855f0ad6178c27288e68bc7157c29580f10de210740aa83f1069e00847aa80b3018611cc2f18973137e250c1f288b88bc71fbc27089611276178c3ef406180ae27a403089f7118e1f2c50885730fc51f9637a8a028fc723dc0ec88908d231a442c447cb942201840a989f7118e1f2c4cc86f90ad61abc20c841f083610743f1854b0b12201c40487f90f9211dc306887509863eac2258fa28fc7078c43d47cba82e231a030c8c7121a01844cc805713d2054c35789f70ad603c4463810f0e7612364ee88f703461232030c9f7118e015c0ed87cb13da4f3c4d6806113a9)) (q (ReplayFast.packedGroup 6 0x29a24bec6170c362efa4bdc2ff12f3077c598497795e2140c71a496da71a18d431c8a808ddf1bbca3d40af8c9a02ba363c00b0d8d10761f4841c853f0d6c14f45e38df6178a246c6fd0919223e37b888e8033173400c44ff8dfa25b2152c2c1054912e61f684b881f313fc07c4975925e406a4add2bb04aa0fbc9ce83c312b50a761ff829c903f0b0440f42638d5a098a14dc6af0535085e27e821680070fa4001489987f622622cbc3c90b2d25ce05988ac92e31c046fd496f9b163874696835f1c0525b630b9460903b4eac40e86ba92d702b44eb496984ae096423749679aba4f4462246c98a96152455b4697857e2992156c24f05590bfe5108a7f11aa29ea15cc56b1c410a2659785a7166507e633086970d36498c1ff81a707a222340fc88690d920ae42ae860923363b5417f8288924b18e4443488d8156029449248878c36259a334c61b0cd107ce0f981ca8d5700e406d40bda48a203a048c3af1119023604881db03c6293404881e303b625a44b58155011a051c05e888906e61c2437386ab15e51b9e2be849700c2221c06380d508b51aae3179197112a2a4205ec09103c625a4046815503b625ac05e814711122bcc3558abd14ce091c53e46aba56e053c2be83ff028e05541e7870f0dcd023645d86ab011925ae37c86ff15ea293445d8af292d30244488c1e311e3078451942478766091a437c3bd058220e2030c55f0afa0184054886e8fa7140c45241478afa051c3e980a9014622c40f981c88fa715f40a38117095e07cc4588186855b0eec0d082d5055913ae2178eec812302440aa8aaf09d307645f5409181221c3c0488aaf03b2077c5f58b6511761aaa073c5890c721f4a048caaf01ce23c40ec81df17d6374c2be81a70d660ffc9318661252e4adc7aa809109d2030c0a784eb03e615145b284270abe524408b88ff0c5e244208bc3cb022e06da478caaf03b2077c4788bea92cf0b0432d48f1811a2d9236dc78d08e913b612782c12699039e55781df03b2366c2b586d10a962d945f586ab011a1b34073885710ba474c3ed858929223744a4393d118b5039e2b588f10db502362be86b127a615849089457011a039c27646ab8afa069438486ab0ac20f4c908941728ae13b4082929901ce126c046890292cb07645f049359b321bd46cf48ed991e185c64a420d8c6e369a0c3c1cd073223b44374041841a011402081868a1b143495847338e6645948a3822f20c51cce399824512691b8e2bd92610dc5088e9188222831b063432349638c722432487caf50dea2bb2373c6e7121e1ba24b0c64d0501257e2e4831892bb2bb437d8af2831b0964750404b831a062402588c68573192420282b891fb33ec37d8cf48d8f003c47e46218d8e18849a2495b851e0a024acc69f0b5108d6359823492af170496f4917a57e245a4aac57b1e0d254e1f8873b02aa25461ba840c929f0dbc979494d84ae024a262c55d092e514426280e30d8a242a48bc9170c8d252e14389330c49252661081d915e5251e2be81a70d661c0c4f8856324b1250e44a8af287470e8c8839133045645b24a0c6f11bf924fe12a83c32736486a219c433127115062c893088a7f150429f493b8352476a49cd33f050924de2a6854b157d1ff68098231202116b61f783c325420ce43fe92070e421a4c2d647fd87de095483f92a1002e1ff249ac22d209913be2968739270213ba499c2870b9a0a0229fc53f27e60ea2057c01f015e024a498c50f27251b0e9f086c2925f24bc38086ff1cb524be6e586fb1ba124b66e986f51b9524ae1df88389253125c277806f256124960f992b6890f15a423384869243153c2a48b5c913f095444f491f8a9e152c5ba491b8862119248cc1a91ff1245e12c82868d0b1acc12a8684922322241b99190921f1a5c359890905ca3b54329490d8ad24e32485c287050a011432649098b2216542c982e524d5241e033923c9207466c43a40918c0e02442374889920622246ad490391122a7c1b18d0891f712f447d48ff9a3237443398db491fb0b942ce87b68e7314b439c48fb85b60d4247cc2a711ef4b34232437d86fa225a36dc6db1b5223d631d8cbc91e70f7c478c3e9194123be926803908c903361fd80cc91c7238c69948ed8a5e024a24dc01d09364d12053c0a7118f052446340af814e02ba473caf50a0638e2472ce050a062b2a471cd711c0e0d7c71148e18a92152c5f748df8a223b6a46dd3a9282a12ca46bc31f25f511de233942308ed23463398bd4918f04fc00f48bd98421bec60d48b99172307c37d8c2491731bc437a8c1c91670f9c05c841c91570a0414285c12679227644e8af10df62bda44ec6f10dea2bba44ac67315ad224631c8ace910b13047768ac886bf0d641af46918d225132322c64521fd21fe10882c50c6e51a426048798c92456a180c301266e21d42ca887890f72b7c2818e2490ef390c37a8e4a90e3007407291a290db44d471f441988320ac2057c0af003d1f4e3e9938c90d7516c31447798c721de2434c6230c42008a319c51522ed184631986110cb5202e6e0929d1aad1ff690382e48fdf15a4452430f827603fc18747eba3d210123f3c59525b516de12a83c324360a042e685b7259a132a3f2d33b25711f8e7768e0c8e530f7c394466b879e19aa3efc84710211f66382922e8e371c6c02147cb87e2) (q (ReplayFast.packedGroup 6 0x1a961e28c0b2532109a20fc0ad12b5023661094d11845015e04686a5083e015a2f1c6390582178a446cd6706be379202bc057157a015c11146a580ae2dd40ef8abc898b0f8440f42ff85fe29040ea8a2685ff077c0ec8afe817b15a423386a480af0234262841f00ae023405e84c50f7223f4446897914f629fc5398a2105fe294c30b89b090df535c2c44057811a02f426287b900ae107e1e2814712a5015e04680bd098a05541a780b3111a239c4ae805715de2a8456684ed14d1015e20f8617128e0ef4038886f109a18e43b880571451251e50f8a5d128e235220fca651302538c564861d083d239e0ef88e717522d545c28b1f09db0f842b484670c7213b24a3c63913122112473cb83174e2c7431c86fb10dd22361a783f30af6072c0a788b107865004446895304020a0449c8285073e25a42c885c90632245c08e8946898b131446dca7d03b22f1a262c0bd011a131446d81290ac226b246dc4c5149a023405e84c5135a0fcc359895912ee236c473856d14ce2bb44b68aca91cf239c5764977811a02f426289ad12b20f9c0d183f315e6257457689770d5a299c4d9824f077a49dc03849778a9602b4a43932f128a0d4c0788a91136622549b949598d3e25544ac895d15e618c457686170a962a441dc82c524f5131605e808d03be076426281290ac22c1a262c1d9098a3082471c5210ee64f5a262c08d017a07644d088bd07e61acc26288e311b6306c30b82c511ce18ac5ef896f842244da473c3c5034a02b47a8932f128a0c14184810511561934162807b1ef91f4e1f087d291c7306c30b8bdf17aa0ee41af8915180e2134a438c0b0ee24f645de44c5a18e255431881d9117a131240ec4970abe302c8d68234898b306c5ea83b9058a20e205ec0bd157a077c04684c5017a20742b98b74903b077c262808d017a21245ba47d3842251f2262c4c5017a2af2262c0bd044707645fb40bd811a02f41118a8119f2077c0ec8b33179215cc0a3857d02aa33fc64f8453195e1bec1af8ce0844702f404682230dea13140aa834f01661f4c536881d14e51f4e1a780b302aa15f437a856b03be238c229814711ce15cc3e948e78dea15ac2a58635271a1c9442d880d25b216242818ca48fa7335c66787d3192d238e5918b27103b0f949bb44c5811a02f411184c514760754510881d24224e4404a8a530c3629cc44ec6f527724d94a26481d817a131451d808d04461bd453f881d14a601c442291d1277229ca40ec4c5017a29fc0468a3b03aa2884111948714ea29cc35dc61703461bd42b586af0a96119c43288570f92474c40e44a5a756129435d44c583b202f45e3422394f6077c0ec8b2f178a15f42b9815508a6051c4cf8cf7195633741af8c9a817b0234262822311c615cc1a7889d0166239c578857d08a62b6c2b98af7028e2b3c54a8639017a2432473c56b083a15cc0a38ac9159a26dc54348e38446243c11188e315e229442b684c511ce4e445358acf12db0b0412783e708ce18e49fe48e78446238c5788af711ce2246535889110dd239e11188e315ee2bc452884c5290e2b6c56786170ada152c05c896d0faa1c943e491d3101a4eac35d84a70b11238e111890f0446238c260863710b620bc44388e7147222cc52e48e791c61314a43854b0ad6130442e87db0b12525c45988e491c7088c52588b31591088e04684c511ce15cc4b78999011a1314473896f069e02cc1f8857d0396053c22981551eaa15cc2a58147084e22c432488e3128a48742b480390a5a25dc31c938d0e4a20342c484fb0302140c1119049042235e24bbce5f12ee38d43f78d4892df16141a780b3083a15ac1f8857d0396053c22981551eaa15cc2a58147084e22c4324896f128a487401c84c10c6e14b442e87db0b1213ec0c08503044641241088d6a91cf239c4d445218a961f6c3d085209353076461148e783b2239c4d1c6f51835258ea0b86b1078a06941f684b912765172473c56b03b213142a588e7098218dc42d885d105e1f6c4438589177a521ca4b48e783b2306a262c08d1346258c4d489af15e2243c56786390ad20d3c059938d0f1a20ac392880d07e215f40e5814f11623d541e3854b0b12221c27d8a6b271600ac26288e6935f02344d489a3121e02341a780b3083a2b2a262c431098926a64d189af13521bd40be8a4a9353268c4d789bf135228724dfc1d5134629324b1c9a3113a27041a780b3137e2bdc51b8af111aa21143c68963159d26fe1a780b30ad610745648acd137e28a24e0c89d135e15ac4e08a31146a185c00149c18ad607545258a4f137f0efc37749a383be2ebc0ef81d9160e0d3c05989a3137b1bd45d349bb932e2eba4dcc705271526de1dc86ee936b08440fe90fe93672a7c16a8a909363026c20f49af946e075452849a983aa26a24d6ca4d1357075451949a9916628a24d3c56b085e1b524d2cbd50fde2ffa4d1cbaf083a2e0a4d0c1d903be2c1a4cfc6f10dea33da4ced39116e9266e30d93669333397437d8e60932f1bd43788e5a932b0f14056842328fe25124c9c3e90d5e517a3e1c5610251010e3e180429323299c2818c7a931f33ec9e88c30931b4a940db498b8ad215ac60049898f1a24324c3ccff27a230ca4c2c3bf130925661f9836912b243a42f88eb8930b0ee457c4983a992036a4c0ca6527a22bba4bfc6170c36) (ReplayFast.packedGroup 6 0x2014711486d98ea23b431c82c50cb5140e2a58e471c22167c6418ceb1c5615a4443850310dd0b8e26d854b00ae15ac43682e310f625e44bf85010b12201c40491d10f1a0e143888d5292ff355c4bf8cb702f6368c29592d90f02215c62a87c923a6186c9e8944d28ca36fa4bfc56b0a96130431b885b10ba20bc3ed88870b123154a4381ee92f3362c6dd87110d1a177c09988591a2e1c8c3b08f0d1b6521ee2b5854b10f614040ec858917b23d24403487b83b22f92171c86d0ad6136c2a5805710f609d44bc897f0a021624403880923a21e348e984c1070a32cc065889305c6053408389c692ff15ac4ef89ed196d25e613a856b1b76369c28089dd1976032c44982e3029a316421388052422373243dc56b0a9621ec6de850103b21624403880923a21e341c28be288ff0b2c23f487b83b22fa2436c56b0a96015c43d89f710da14042c48807101247443c6838512931c446b7486d80ae136c43d81d912fe27ec1f883c510da032c0bd889326be4a3c295925d243a0e8441b806d00de19e415886090e424b1432185e50e0a10d643a94af086a4c4c232486d93f627dc2b5854b1292274c436885d282e1d843ed80f10b12060c8438d7f1c1a25e469d49fb87e202b43c0894513f314ac9978f55106e072a4fbc56b0a96362c72189eb8a0210bc388497f8ad6152c4f5850112fd27ae02b8c0c90f7076426d856b0a96015c4f5827513da1a9443d89f70a021624403880923a21e34260838519a927de02b84db03b227ac4f682750d4a21b24fad3d119d121b62b5854b10da162440391d1129121ee43d8cf50a0215ac4ee8e1a93d727241e2856b0a96306c60685010b12201c40491d1244213045e3935f218e1c149088bbd012a27aa4f7d211282e258c051825f261a11cc481487b8ad6382c43d89dd19c927b606581cc93d7186c5ea88e7059609ba4e4c3ed27221f6226dc4db139127a60ef8b689393077c5d744db939214040ef84da93cf0e145a544db8ace152c5d38589100e20248e8878d17060e1635784670c6a480c9cf848509b60e143cc49c980ae27224f2c3f104aa273a4c2c9851229278e0ef81d9160127860e483a101b520c694e8d5a839b0fdc0e681c70a5620c24efcda313ba10740f780b3068d27762a584ea93b7076460649d98d1a085a4ebc50113ae137c63d87ef187d275e69780f91c0925fe217897e93ab308460380f917a9274e2a5856b1292215c42e91d30fb6162484393d11c91274663793d11c1d273e06590851125272e38889cb16452736598842f13973bb45c149c983be2e62418c275068e0534213883101b600e40dc49c79b564f4462849c5a7a231fa4e1cb83163a137c5d64991997a374c7768da892ff1c445ef49719dda35ba4a4c7e319cd24a631d8b828b07159c2c148e58e1e498240ec9711b351aee37a8dfa80af023455e8057004207640468bf684db07f413646a1955e1c045764693a46e00ac1e8920704f9145ea268e2082af51346d4408d811a15f40bd8056811b0234526808d03b6055c557805712ba1aec487415783b615b4046805702ae15ec1fe86a10d7601f40d2939107a61584a0b92110146207427d9491092e145c028823512521a7c9f7869308dd20765568a590c3602542a5858910121f24a268aa48d770f1c381935e8d4302344df808d00ae055c4e189690ada2bb44bf86a114ce1aec47284670ada068c2a58af315ae1ab40388845109a1fe43e684a127551aee402894882af076c04686bb02ae01f45598aad2722484452c80950c36227455241578d7602344e18af52422025402b808d02ae2bb430d889d1595055e1f593910ada152c5328a5d08ce4ee431a885b10ba3e5439287db016612142c4843713221a9440e821902ae01ec03949c3811a26aa35dc1db011a270c03e8ab3155a2ac44e28ab1155a521c55386bb1549271652c8071108a47449dc8aa49387015c1f7808d0fb226aa4e0c2cb03fa442a4dfc1db155d26dea268aca9347268c61146f18de21bfc5d849b1a6f6265a4cccc930dea32324cbc997133126be5dd861d183925de40487c912ed26b64028c20934b0fd4944499f879e02b48fd862513130f3c12a80ad1265260612a842292f3186c1da82d507ca152c23392d90e6e215c3c287c905e2099423d408d83c602324bbd44d17c5023604684e892b30314064801e85c70fd40d283cf04aa02b444d82e3126607fa3e1cd4b27a230fa378cb670de22da2348c92d1dfe1c0472e449b83be2d92072cbed100a2ed2046c05707de268491786ed265e076404687c32422025440e949701ca52bc306854b17fe15a434840e583b2015c4d08969011a1f0c40e949724220254a0b945707de48bc37683c5034a04940728693093520761f7932f0a2e0dd23e1c9a103b2015c1f7922f0e0a1a84a4b83ef245e25a4376895912911a863b08976811b015c4b483ef245e1bb4863808d24220254350949712c6517412e849b8ac21ac40d2854b0936159460d858910121f245de8bff0c365132350c05707de48bc863808d0f861a9410c815701920ad4158839f04ba1a841a8408d8dda1c143688955103a525c60389a501191a86350864292ef0fbc99781a5092e157c60586a5046a028c9fa80c9084a0ad24b4c255083e265240ec1a51039256e8638255132925665de894789be2ffa473c1fd1779)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xec35d821710b21c8c17f85190a9204c4271868d1acd04c60958133038e04c46af42ff8076085c42e87db0a0215ac2c442178e22359a0e7c223030e00ec1a3808b8ac248449c882e304ea27b40518963261a022c1918902830f15ac01d80570d16078c0ef81d9030e3654a4d8be116b236740e78d510e22177c099868d10b2343439187611e1a364a0e7c5011b3215ac1718d9301f2162468688070c1247442608cb0830f00ec345856b00ae0bfc0c381cf0d2a1d4c28084e71bbe35a42ef868d042e34943b08de689cf15342b589fb09ce1c4442a8c468ea737bc6b089fb07ca375c631939f240a01c234acdeb1aca1c442ef81330d1a216469087230ec23c346f141cf83be1a2c2b5936f16de27ac5a4418785fe00ec345856b00ae0d1c0c38def0a020b8c4f68ddf291e13ac6664187830e00ec17f83470d16073c280854d0ad627b427384c10d2a330c1de861905964752273c54d085d073e345856b00ae27244f68c630f62228c662418780ae00ec17f83470d1637ac6fe854d05c6272413a89ed1bb6378c6338cc901f23bb4690885706d20b6c0c391d3039d0bfe0ec803b0d1615ac02b82ff17e2139c5ed87110bbe04cc3468859179a1c8c3b08f0d17dd139e5fc8bf513922edc038884523a213042738bc08d2b27244f68c288d171bd44a0437d8e2204cc1be462d807638022ffc0f91bc916ae1e085fe8b0b00ec1a344e984b6007a1a3c1df16e9088e111803b83c600ec376834709d216ac2c290170d2116ae274849a8b0b00ec49784e9868e00ec3768e8700ae00ec2748585068e1bb42d2d38b0c59161601d81df0a0726f45d744e9868e00ec2c2803b0987077c229c453174d0d1e1a389a1098613a401d86ed09b70fcc9428336898700ec0ec88bc88a71bec5d64347807607644d142ed842243220c3c3cb242e16ac40b8427116206f4295818685c709d41a380c303ea116c028838f0152109c1ca849881cb16940724265879e02b42f2868a81cb130c726407d879e02b4476403b83c60b8c2a580570076077c03e92970166039413288bb16be1da42b38501164a2d6c2c488070f1a11d45b1426585c601f402b803b01ca099417685010ace136a176c57f07fe3d5494b854b18aa36fc061861d27a2368c426846709be1f3423d81ef012a116a132c1df16be2c3c5b3850109be2d6a072c2e300ae18b407285030c5615fc22985150c5a0ffc7aa92970d661da4061826508e62514054869d0f7a176404542658afe114c95b929707fe3a1c28085670d2a20143f6861b01aa4cbc8b7894520fa0994176911c8d2b275c648450381ca140402b82e30c5a077c4e140e580ae0b8c2bf81df01ca2e64229948c81cb0b8c3b480570c5a152c072872b0b110396404880d23a620bc4e289d10a0632044928e4480fb00ec34a807d01ca484404a805703b22f942808567176a152c5f4861b12ee1622072c05703b200ec34a8be50a02159c072469583b20b8c02b83f313b614043a989a10d2a159c4d68bbc8ea7015c1718753066e015c4ed85670a02076447d85010ace07644d648fb8a962efc5d9897917751d4e3dc88fa8d2b1c0c94245d9811e21ba19bc3c507e60694359870327a6505c908937b0f7e1a5495f930d0bb20ea419b93ee8c5b15fc1ff8f55256e4a5c0d386b3078e18b43df808f0ea500ee01d892705c6126c0ec8f51079202b40db80a117d5249e01d849b00ae521c9c894ab11fe18bc28a870f234d00ee171805707e600ec493897b0ec24e5c89a85150786107c056932f128a0c2449c88ab0b2208741d1497b83be152c4d08769252e02cc5cc85670a0216242b388070f1a2e9c598895b88ea2e0a493c1d912b64e5c4fd892692b7077c2a587b911f61da494b80b31732159c2808589100e20243c691d312f62e9c23a8b3926d2387a01dd0c703b2256c01d4979a70a4da24adc2e3272e0f0c1f9805712b602b49979487128a249c95b80a106820bb40f8818d0b2224e2493cc0d290e275201dc2e307860fcc0ef854b00ae1ee420688fb0afe1da494b92b71eaa02cc061814d072a0d0401581f1122e18c42c8831f0bde24e4966803b08ca13ec5cc85670b12201c3c6890d170523ee0ec81df0a96278c5828b090ace14049c2898491db4adc94b8863004e06da43dc6610fd71fac931486fa3d227c2436c0ad079e4adca438863131920b676a80310e1e31aa0fbc6b30792249c12b83f905b6069c76a8203040207dc1ca89f111f60cba34ec395256d1a2e7a88781036e14ac08288b113c11826065817b04ea224c2958537029a21f419145e5815a0f3c7a8869d036e09d429881050c9a249a171c1e305c5140e4fa8c2c89b7316c4028dd087db0fb4199805a886b05a4923437d8d1a4ef2171c05709b60b8c21a944b1b82373c2808dad0a96162440487c908ce0df462f861b100a5134a328dd486fb474c9c894871baa36dc48a849106f910d602b89a910da27ec21a85670a02152c72e858910121f244249211012a324c30d8516886b27ec1f883c51c8e3844641861b0a06032c0bd8893251e14ac92e921d106e0e8404a806d00de513433c82b10f9a1824390884d0c8618a49e885e5086a3932281ce471906186c7088ceb0a062494605882d012a1a2a436c9c904ea27b435285030ace140472e89ef0a961624406882f1012474c4c3886d124a) (ReplayFast.packedGroup 6 0x2112129ce511be60ba464242198af21b4436681f904a6074c10c4253815a193c2bc83df01b602cc12983b30c2e1bbc1d38cd284a70f7c67884db1c2d07e6368870b0d9a18ac6f981f884332e8c59683b30ddd08560fe910c803737140238ae71c9e006c35886d104a60a7410a835304320d6c1b0859717a10856368829d27222e841d881d30429094e00d939108fa0d4c35e8ba11d7a074c60a82531a8111f600d939117420ec44478e1485a34f1c70a42a387be51ba00dc01b1c9d094e1fb84b480371b44129801b05463c041688ebd064a3052168c2cf0dee0f7c20387a323a2085418a832527aa49a49e042158dee0b3c1ef8215080d006e28c801a84a71b4c1298c15059e1b4438682d11d7a11f2168c6f70da21d94a2385650166192430593af2315094e37b83df2422505ca0c945701fe025416887a7119a4b242cc93d504a60eb42c687a323a2169c2de42d197862ee45e883af0c36004c16894308da7074c368870d0d2e2e8200dc1d300351a4e32480e08ccb47447768e1288fb1bdc78083df0b1a1e8c8e885a719a61e94910801b190e186c23e460b8dee0f7c1638637115a4de41278c708b7b1c4470445998dee312c6548bdd075e186c3d393d50ed9146636882a3a79e506412842539876146464c42518e1a1a5210ac7a3042747442d38bfa8037006c58c941f16fd038631b82c7231500d6162863908ce185c2ab86ad034615dc1f3938d269a1f543ee837b04a2094c3e491d30f321d643bf93cb27563fac0e282a3006a16f433280e10426085438d4047808e3712299c3d104aa0a0c8fd83fd0d663b14101860b0c8218fc36985330b31011e57380470d261d043d88e4e8fa31e8c93a47b18c2e39523a0c7410f6209543e88c190faf0c941fd89ce8fa3095441381d317491ec672c8e5319e6240470c47418e82393a3b7c70f091d1d063b787690f6230521eec3b307ba4ec40e987408f631ec43b747bd87ba074c0098b3c8f63095441381d317410d6e1ad8bdc8edf1c3c2478c1514b61dba3bac55727611dbe1ee82cf1caa0ecc2ab93b10d7a074c5d080871a811d4e0e98ba28d77219ca1446938d76393a174c1a3049e0afc1ed85570d5a0ebc12394611152074c422884d173e1e5c3b882e9285e1a4c69f46bb808e1aea3a0c35b16a11aee6f9862b14b61c3c64382cd230d1a4e04a93fe8b1b20fc20382c7185d123e2bf83ff265907e61679186808f393c02381f91cad0a7644983fb019604ec0a0869283f307e43b48c150433074c10c41f995ce08642478cef053a39c41d882c703a6305470a8d410b664a5c0fc8e3f01661bb42b784751d7a20543ee429d99de0b9c96483b1058e074c60a8e151b0e16cc94b8e3f016615bc23a87d70fba1e443d5877f28560a72247cae71d6e0e260e98c1484334e445d04133817211d2023ce4f15ce3854023813303a6395c3b48c148267321c0238e5717420ff43b485612422505c8f593cf01e221cc60a81331a82025430d82cd0ede361a099c577019201e404a861b059a119c09e821900e610dc09993cb0aa238ba099c7c70fa21e343ba848502664862023c467071233cc64583af0c36123c5d285590136011c23d448f8c3648449e780951c624f5c2a889048713119c35d857f0b6622ec94b87650166030c7388741190e0ec42ac81a1252e02cc1ff85b30afe069c23386b101360b3430d93cb0f8e1f443e6878d0eea4f5c90c8ce3071215bc2c687fb271a336c24786310aba15144f891c308dd1d065ca8b19165a15bc166863912791aee6438cef08763052080c1010222007a34bc56123d64f3c34ad3d326621d02345d3411a850c5e18b86c5122519ee6a080fb1c5d18b63468a9e8bff093c15f943c8bb318742ec93d089c715e427145df9e9a4f422ecc923109915c61df85710ddd16362b7942c8a33186c1d7876c89cf139c34b8aac89cf0b1c1608a5889b718dc23384da89c718ec05c88ac83e715f40f9442d83424d5c248842c89b702e47ca443b8aee25b221cc70309b50e6e536868d14ed0dfe511868d14590df61e588b7020a109c0de4265828e09921a3c4190ead07e61ff92630cc2069c33d86d303f20dfa191c3d10d9e484c95c42ff9f1a4ae215dc675001609541cd86750b1a4e82152ceed1451088e49c839f12bd085e2ab84fe830f349437f8d0c81f300ec0f18d9b03b2057c07c811b0076015c1f9858517ee15fc03e92b702f63d5473188630ffe11cc0c341cf8bb2097a0afc0f90236015c11183ff0afe161443692b702f63d54731886302be028407481e3023600ec02b8d9b030f0ffc0d386b3078a25141d4825f260e21ba07cc11b0b0a03e408b80f90236161402b803b11760b8c6f68dff0bfe348a08bd2b704ea4a5c0a68427022e22c2099c631057503e601d80f903c6259207cc11b0b0a03e41fc8369265d03e62c2811b0076015c0f181d917e22f345f0833717f22fd407c8bef290e302c5db80950c3201c4423847e826310e421d871a823718b401d80570ad6061c0988133039e078c0ef8d951aa22d6428085df06fa505c68684910236364a0e7c03b026204cc0c3856b00ae078c0ef81d91b2a36645ac8be10a024844a2b83f727220b8c0518c4f296a0e542c481c71126201c0598cb10eee0a92099c6f9126904c60c3803b00ae088c0e78ded068e0fc428083c70ad6)) (q (ReplayFast.packedGroup 6 0x24573931107da1b4405d80ab04fe085412a83ef0506082c2c887211ced085613f80410156029437683d126220c8ca1d828b2486072c069940b0a561b3c3af8214895b0fac26d44999c9e37d46778c1509b6385213fc0410dda0f4498886d10c1a09fc02784990b5a02cc6c38df51c2a0f949bb8e4e893302ac05283230516490c069940b042b393c368873b0d4e49a4324847d042a1c5c83b4323895a393a0f4c5eb247e1174036819a826f157419140bb80820f440048ae726220fb4368939d09321bb402083d100122b9c988939108020fb436884b5038250ec02d835303d21d6c39e8e4f0e764f5436886a724d20704324847d042a1b54840885b0e4a0b1423e93d5198e2cb46698ca91932338c04b938d05aa3ccc09b80ba896b393c02083d1262212b66c38df519de305470a83e509b50fb61f68008893309541f7893f0eae003c36382e5240e12a20e4d4450d0e22c2077c28b0a5a14ac0e581c9072e031c45884ad01dd10d69c88040882347d40ca435b876a093c1ad42f3a99202c40898ee485a30314a27426f85c2040c24c4089849a0ac2020ce4f190e0b44020937b0dda0f1c947835301124c449fd82cb082235046c383b503fa0b5470a92d910ae48843c282f305e219c40789417174219ec0d7855d278a09ba208c2d107db1ee472b4303a5524c5406d4041990e33bc168808900820dbc20a86ed078e10341f891b30f7e395c6c38c1506064764a024041990e010467742158e76192419086a72311010616887b9078e350402094670c920c8410a40418dda0b4404483ed06da1ee43248321042a01042cc43ed81120b441e387bf2622103420a83f10dda321c677824f1cae18dc6a083b5096908260428513033905be46c81b081130b441e383ed01120fc43dc816f251e008444990c70d4e218c4e782f91cae49a46438e15059618d48bf91890e420aa4104913d0456444217cd301255e19e20b7c2d101120fc43dc83c7064205bc20986ed1cae321c6778d871c2a1f4c8ec8eec82df05bc16880890f720fb41f883c702aa0da420886ed190e395c38d8cee82df0b4404483ed07e20f1c2b085730ec2505c045837d020a112428a80c7248601bc7938465013e10340b494ae81135204168808907de0fb486387b9078e4a3c2b0941706fa52bc5738309019205a40ba809f1cae321c60a8d87059604bc03d86431c2a3df431a87b321a50226a4083ed05a20f1c35881a5282e48440448f9b295e102417c930e81130b4457383ed0ec2505c082856106fa10e41e38415081a1bb41cb8e8d0ec601ec324832102de02240368c87064210d421585f908ba1b4c5e182cb10a505be2de817f02de40aa2ded06102da435a21ac6651831106e1b482db296617f484e85e70b510fb664382d108360f1c9478375083610d40bd852b1126032c0d382d10f720f1c94786b104ea0fb40a6833d27ba096c00f86790e4249e4040842a896b1abc60a8d870346500c1f593ea886b5204168841b0f7210d425a8e56886b0104168937b0dda1ee472b843517a2347c1f585790c360b2c90644358f7237d430d82cb03fa443421a910a8837321c30582d10d7a106c16886bd07e20f1c4a8441b87e205540458cef078e16f420d871ba7aa220c42b885b244220bc6fa8597124a2dfa2decba51bf216f470c45998582093c7e48f7f1ef61c6c2cc874125b238523a0c85710b6264c4178d1f124a34aa2cccd0716a2358c6b683b50136186c2cc471b9a8636245d28df9076a0b542ac809b0c363f9a369c2c10532060482b46bd982a321c6778df50876385234ac99310ad19966798e19087637e2305c7b905a116f630d85970ab2026c3b987a1279516662ba876c8b2f0eeca04458d8776186c04d8475242a4f5a10ac2cb042908d624b8234864311f41908cf2896f12dc94b451984be4c3440c44b58c6a385223ec637275d0b461688dc487bb0f3445040b7849e006a032c7f300c902d605b80b519a50f4e35e8d4085a337d464382d11c9d0e9e2b082e304ea0df434a42d1874e186c16682d11cad0e9e1d384010012305445d83b183ba2e821d3c40103ae0022020c3d30ac24f6c02040cf810a033a16fc21f06a107fe1cb839f05be07fa1c0d35701f61d321adc63b07010ba6089819684e3093c15f87890f0a1dc43d282710f76024210cc3f70c79084e32491b483f30954413404787660d5413594c080371d94a23856512e500266fa8ae7008e1b4400d86cd0012370c6e381f9122a21148e8821317ce3ec43778cb9062a0c946dc87111ab1084e02386d100361b340048dc71b862b9c0fc86170aae3d9c01e41f987720efc1de8d1516c2021c62b4009808e1b4400d870b0d9a2b9c0fc8009042639446098557062a0c941298e3d1b0a37cc48e8710842708641298c170aae13fc1098844853b143c0cb425384aa1f5a10cc62b1be608642ab84ff108a47442d39187059a31c210ccc89059a4f1c70b40099c9e011c368801b0e161b3410c85570c2e13fc42291d10b4e334c36882c701c200248c342198da21a4c67840af815a22c42578141015d07e6023801b15ce086472786d10e161b340fc8255104e1d4c2ab861709fe013c42887ab0f7a0b3c1e48f8b134a0f720dcc10b0371086602386d100361b3457382191ca233b4129829d03a62e7a14ed487010e38b469f880f0cca) (ReplayFast.packedGroup 6 0xa62293c14707da1d8449b9135085e221227fca5907d22ab4273830c89b7137c55244c189822e0226cc4c1174d000e01480030716122c25ac11b155d122e1e686ed24590e2e37686570d99000e2a7838b0916077c001449988ce1262001c56915ea3bb442e87db00ae1624981913524261834001448b8052122a24cd453092b134c242448b83be122c55744938ad21622245c3f108d70f0440d43f78e222a5a1c5c1df15950b6608d890e830f186c39b4029830e00a464e418780520e2c16c929701660f6c20081e108d61bb437f92630c62061c5a088bb015e34c4620856908ce0fda0c3c18711762cda235c1e1256e04ec1ff857f1eaa16cc6918d2f168234ec45d80af084e352c61f943309be13f469b42d980520b641c5802903c234bc2b4846b09162d046a68d231a764f3c776854b0e6a34da245cd2f09163bb442b8b411a46474c05787c2891711ac2b48b451a4e34f46a780af1886201412384fb09fa0d4c69c810f09e511f63e98d0288d71e9ca228b45166e02cc20e40af874a1e0433580ff0a5e02ba234cd2500762a4a0afc15f15210fde15f893c871700a40f18a9086f7046c548430d8ad618dc30d920c85b31be46a642d78a1e07220a8c0c702a100a601482d901de0b5a16cca7d0076332a16bc1e11661039e2a580e6853f045c239857f07fe3d5495b88630ffe4a5c1e587612926073c756429b87ee0b6c1b5863c826315ac2b48b8680530f6c14d83ff0afe0c3445d847d0b663adc94b92b71eaa02cc061812b02760404145848f0dda00a4015820105860c5c1a981e116ea2e9c5c18b53017a0a7c1bd87d0805300a405982c303c252b41d383db163a2e9c4618b9917062d4c12786390ef24d343be877b0eee1494293846908d61f3c415838b091646fc32d82d705b216c4098447d861a22ec488430d88021dbc200870f12ea498c07c863115da2bcc1868abc87db159c30143a78ace1caa14dc40105361a441d3939107da0e9c9c884010ad611f40f0870d174e200c260891f171e21743ed858909f613f40e48b9888fb4e44231c1e1086b03e451943a7874e50641f694190ad607845d38b750cd22c721f6c1e1175d0e9e2008691074e0ec607c8af4874f10040f0870d10060ec40a383a701f22b8489a8515153e1a9c34691a88763078c519429b88021b340f0829b01de2ebc07784010e161a4c5d3434396de2dac5a489d916d90cae6c58b97171a27645c0429b83c2078c14d826514650a9641e8e20853710040f181e105361be437f86f101de2bda14dc1e1054a03bc5d782a501de078414d8b1c8647163c3e28b6e8537093c15f81e1054a15ac0778ad107b61004191870917322e0c776863b10b6217c00d88ad0ef61eac5a986a7054249d4346900f05350c8e0779445016650f45c142a583c2078c1528a6b15ee28dc0a3876115ca2b6c56084fd09be2b3a152c1e103c615ac191854d054a287c0a3876114c2297c27e84eb14b90a962a6856b03c6015c152876106563bb442b885d23a61f6c9e88ab90e3e2ada195c0570ad62ad45628ac309fa2012152c1e103c6289c9e8884523a20a92191c56b146a051c3b0948f295213ac56640efa3d64ffc05480a301dd07260e481110392051403f8196860b1a34388934b0cdd0bfe590871116190bae9c284fe85bb00fc355427d8282490a0e7c6b3034e20840e783a884f71acc1f881a7066a0d0420583a9011e27c2139c21b04d718ac8854109834e1acc1ff92630cc24a5c08492b68457156c35683b5013608ac9e88845109e1e5c39393e284931ff4117824920f508ae30e809b04e64f4210dc3c51af5064603f81910e7d085695f8591241d0486059881e819b033481c9123046e43ea08ec26b0f4904260478342819b03341158243209503368a8822920e1025e5dc81fd17a1010600684d88073020403d801e801301041e886b1012e0ec40d3800904aa027406583fb113e39bc13e82b11d8a02ac01585f100da21a406682ff0a5652fa004c3b1034e025c004804107a208541f8938b081a1c0c32490c71b0e1b5c01c84ab021219f490982eb06320e7c16e82810156180445886a724da33bc8c49159052a427a084c4ab0dae19247358165215205dc0bc90492296174c28a403980820f4410a83b107e2103404b90c700124e2c3819391034e1ac4182830904ae00e49098109023a09ec45885a101b60e8492140398dae19240b2812104360c8c73590f9047a08ec8a790490072118c8a585a11d5d0c8e36b86491cd644e213fc0ab185507b60f682cf058633b20f6ccb9058a370a04bc041012e0ec404cc255034e0274065889f0ed2224c903831b25a5025e6a08097008208549c8800907a21e7c04c89530645026613f8097001233bc6c38e4f1cae38fc16a86370655025e6778d4104fe0ec40aa8e4f1bea002402082151cae4f549c586ed1106216c417872527222e841db83e903421abc42b81ed0e9618dc07a85590362026404b8e151c7e0b142338611241a1e6424286150926125409843b180824e44004832382ca520208fc00b023d09fe0209397042b37140048435076102ee35386670a1e17cc45f4009808200241f683d115ce4c4405d938b272a1b443248d871c9e33bc60a8e1508fa0b1410880b92272502c84740bb80122b9c1f686ed01764fec8ff83d707e2126205dc04107a2))) (q (q (ReplayFast.packedGroup 6 0x46c1b48057226a14540af80e486d30fbc1b483dd0b5511f60ec81d5146604342d84397975e0a845a9410d83b6076408683e7072e0434a5083e785ce1efc381836f26f6046a150c1350609043608681db03b20a841cbd419155d0a86a50810d83b20704173810d023616942b08761218e11f41be815d0d4e44d428a80c915c216fc87081c3212d04361b78397283207545c782e727f6073c30894190c16075408684d910b2216c391877b174e093c1f381d50ada0b0431b88ad03860a84337820f0d121a342d48b52821b5064086461185ce4fec05c460b83b2299c0ea941916390e5e396839700b50dae1ce8ff2827b0dac09e46039b9e01c46ea460189162e62274cc7f09fa31ea1eed1ef0e11019e03391e6879b224c0a0813b064a032c1fd807f09d103ce44980cb07f6036c27482f9018203ca0bac3cd0e1a0f7436585c902ea18a211bd13b20b208dc8be415f8d4e05742df815f153d17ce55c8ae327a229822f7ca4509fa291a259c6410d3612ca2f6c54f0a96289a2c1c56b0b051156902845487ef0fdc55945d389a21a9c2df85cf8a2a44d48d445bf8c5a2bd2274c4e920fd0ade12e82b68a8745dc45a918e81834ba406082b488330e7c20c40c18562481c39085ef0181140612a83c90a850bb60378200823702e4234800302350bae23981b682d71bfc175411b85da431c08d816b03aa13440ae8a3309a21d845768a9f026a0b142e742ed82d6076c08d8aae82d7293408dc11b0bda0fcc28081df03b2134407c86ed117a16fc79085d3250a05740b5851505da2bea2f6c1e303b200ec5f045d38e06200a27fcaa309fe2aca2e7d1350a2a43322d0cc1b0e022faa271c4e303b2075451644e3948e077c58040e581ca03e457040b9811a02e42348003181a07640ea84e315c2021c5cc44e3981a07642d094df181a07640ea85a106de50643df8b17172e140c5ce824f0582138c5be45a194c22b7c55c843b1589023605c8469000602342d0410d83aa2eba046c5d303aa173c046836f021a140c5d788b31705174e046836f0782174c20a94db0819174e046836f0a960f043df89a3262210341eb898b0ab21924611831110ba1f6c2c484fb070e306c1d38bde8b9f4ab404645bd87d20c322d0c0b90b42015c0ea8b7506de04322d8c36f1ed50436343810d27fe028c0548427118e01e40ca45a583b226aa2d0c00317ed166632f80708ab3156431d8639183d15662ac8c008ae7093c16087df00e1156631b8bfc8a4f03e455c44f381f22b7a276c07f003d02e600180b903b6303405c81e103b613b458340b989e636f201ac0b90069149616288ea89e72fac0ea8b6509db015c288839c89832fac0ea8b6487770eec30d809b11c5126e07c8aa888fb506402b4469839e3272208c6fb100904f616d83cb021a4ffc09e8410839f073c001846908fa0dbc5e3856d03aa2cc408680870936332c618880509f613ca24dc6ed0a0d125628884f288fb000c5e381db197911a60e7800319f650645e381d51661073e00188da82bf04d4870402996160b3459740038052000c0af81cf193910ce9c288d4839f3ee465e415f800600a40e7805702be101447e82c981f229f20e7ca6f007632c20afc11b14f9000e014800305920ffc2bf815f0b663adc94b92b71eaa0804061813b051601fc68c848f0e06073c1e1802b081a0c7c0c784650093012421941cfa52e02cc75b8d451a5e073c6928d0b09da31020e7c5e3187d057e1648003039e015c0af8469080b1c0c2d2415f880a1bec0af4405951e00ec69042d78df6352a164c0031a9a073c16b873b07e2000c0808405015e0f0c988840d16820d4c2a782c8880b10146a28c3f1dda216c3bd863b07d2093c18682c1003611f2202c3e91a5a30dc1868d1c874f0b1476042c99a7634bc31d856b07d20b2436c885b0e4a21643c88d231a12119c46084eb09ae121218bc85710b60c5ca29437b8f8a3bb218bc72509290b5e001837a85931a34684429f8cda0b920e7c00300523462080cd4d0dea3512001c02900060ffc0e791ff0201080616492b313e1040695b929701860a2c03f83ff0afe3d54080813b05363a74a1f83a7079200ac100949d05ae0a7c18b8ee1063e41a42188ff2874f4a5c1ff80b3053650fc07786b3034e126c3b783cd07520b4c62d83a71b52372c5b28d5b049e0eec31c82c103420f84202449ba52e15fc1ff8c39011e470c4f8429f87921c3c16b4265974e2e0c58e85e31759073e0018029039e015c132938b0dda1c0c863807d053e28cc5798acb15da0efc31c82c510722af218fc57f07fe3cc418f89f0853f4e2c37680f884cb2abc0e782650935073e02b81cf053e2aba25aca29143e28c42f18a34853f015c14f81cf8782431c94b80c307fe15fc7aa92b710c6073c05087ff21190a7e02b849b11764a5c06183ff0afe3d5414f4405a69a149499a431f863e4b5216bc3ff034e498c33084050bda09642e7420d8a022aba001c02900063ee46e9870d125a0a6c32482d70d4e20c48de863b04190b5e49680ef03920b5c27d89210ad613ac6d4430d85820c32245c4fd171d111677684c0871720c4222408b900e20248e891d30e22259c6a840038052000c25a808b09160e2a045c08b023628ca14cc68d16a5022e25a811b15ea046c0a387610a4e022c2b08515226a12ac1be8649018e) (ReplayFast.packedGroup 6 0x529a09ec029294a2db45c981e5027a2e220f2d445062a02cc594841d16f504f609e8b7a83670afc0b0c355054504f6245856b09d616245948807064a474409e4029a94a01a401481e102c21cec2c181e506560e8418884fb07ba06cc39d84e919ce16f472141b38e760fc40cec1a7079a05ec44980cb064a14e40a0813b01b606cc079819c87bb1cec6f643118e760c441ee858910121d2c9ab8c6f09d630b21eeccc509d6375a1d0c73b0b06320c6f893570e96202482e8588865701a439d8d3a83cb1cec2c184fd03ca0c4419583438d5e03ec24884fd0342162440388090ff21d2c3f08555096211c466584eb1bb90cae0f284fd0e76160c25f874b1c024d5c6494311879a032c06d80950b12488c2aa41e5892213f439d858300d2000c44983250256162440481e5060a514c68284671a0507960348d4c82c307946e986af0ad60d0c0b082ada88e05540598d95196e10746d1416180d20cac0d083a1055a314462a8161184d0ab647986af26ae1d248e8831111ea354c1568cb2874336446a88c4f19620dfe34a8eec868701a419581a1062a365462a8da301364d5c23387490e9e1d2c3fc87cd1012499425085888657000c18a8d1283cb374c195806903ca1abc27e85670686162427588091b2231443a59356868732c4613842d19650cae03481e50d5e159c449832502560c146a88d53085a31120f2c003064a343c4ec8d0080535294014873b03ca0caca2380b307ba04c41a1432ba94a00a40f2873b06fe2d3c5ce8b6f162e2cac1f2830d06550dfe09884fd06fe2eba0f2c13111260c9409581e50e762e620f2c4fd0b12201c3f4866f05322eba014d4a503ca00a4a23815501660e841eecb9d16de2cac20e8b7c87431d942b2834386862eba1cec24f0c76107400d82bf16b10d0e27e89cc805352940f2802882c3058420e428986aa0a2404841e580d20e7418a832503ca2e745af8b6f162e2df4a0e832a83cb13f409894a50b12201c404881323a21e343d581e507420cac38889e706850e865ab8b6917560d541ec883e873b000c5a28315064a2cec59c89d916690dfe21789ca86d317d428f88a486333924407884523a21f8a183c1fd042243e217fc4fd0bed0bee12782bf1252006a161c4fd11490a263d4858883c7159c34c411583fa2c2a014c00300522dec5c68b1516ba2e4c5a68b291dda0b341d7909506aa477a014c13100522c3c5ad8b6916c62c94275824f0c6a0b0427e88ad02c22d7a014c003075a425408a802902d6217c3d58361080d05ae2228289164d00a61618028822b19245c38b2117562d5c5998639049e0af47bf8f7b26f901a6034854f0a92152c08a816a82eb1694845416b81f2289c3b08ab6822b01a42a391eb123d03960ed949e8117118c557406980d203e40728a4d00d2015c07c82e7023600643b483ed0e1a022c304810d0b1244d44018115041a126a086c0f900ae0fb4403880923a21e34086849b155a2a8c5598385154904360f08a29146e169c518408b80321c34034805701f2022c3b085d315c1022e00c870d00d2015c0868803022a126c106808a822b07840f18a1f145228dc51a94211461043635385cf021a202c41889e90ba504360f081e306fe28da045c5830b1220240ba91d30c06022c1b48dbe80d30b9c086800302f614e4295853501960f3407783fb287e069c00c816b09f601a40f08601022a478426482fb060e0ea412d82f301b501a627d82e7000605ec29c852b0a6a0f341fd943f034e3fcc08a91e1098e132417d8431060e0ea412d806882eb201c8e8817503c2079617f8b1682eb317c0458c5482d70b9c08680030ed20c941fd943f02f614ac2c180cb01de00640ba81e502d620146cd81e116d62de4a108b7282d7316c0f0816b1621079631586a7063237440f08b9b17620a640f2899b16ed05ae0f0816b16350c6658f81e118b9043607283190ec2043427d839d294504360868319283203946108bf701ca251a1b5c11504110c660728019293d097658281e117d1020e0888083033900962378eb280330b9c1e0802502360dac3b48021251e224c86380190ec244d428a80f905f20e8200cc2e7004a046c86383ef06d6273c12e802111261da40bd852b0a6a032c1e0935f251e069c17c870500320c6407c83a18d4e2bd457085bf07ba2bb218cd13510d6484a00cc41910c6145433e921300320c641d0898329e10f768ba91a10caa269a1b5c02501ca076607c8a4c839f15ac217815fa5b22ffa012cfb9004904f63888b4c804b039460d80e5004a2ef41b782e727f602e409e856710a900967dc80e5004a0f9c610402581ca0dbc17393fb0172009409ec4d109f6528c04291e0804b0b9c9fd80b90ace073c0728c23004a306a086cbbd01cb07540ec81db021a03940af8a59144a2ac43b08057027a2a8a1b4cdbb082236520afc1db01ca057c3b0836906d60f746cd84df1b510dae27d836a87bb076c0728c5a86d3039408681db1ba1057ea5080e5821a07640e080e50b4a1d84863862b00ae44d428a815d15e6299c0af8a9d157613cc30e813521b9057e30c82cb22dd039695680e4827b52ac26d40e581ca076c0ec8aaf021a03940af83690ec2076c6e88db5027a076c62d8d5b0542366c6de8da9073a13ec26f436981ca076c6e9415fa9420396086847d0ec207640e082e70b62)) (q (ReplayFast.packedGroup 6 0x6c0a280bb022a083c0798247052b05841568dc0848f35846c18c49194e0fa41868d7c81e70c946c080f31aad045605d801b028a159c08a820f048e153c14b8295288e09d40a18161018609bc089801f00fe065c27d8589100e47446d48eed19790a566b38c4d052a32b214bc3251ab603cc6c64247841e045405d801b028a13841238297288e05845ad80b3161e0e74592429796462c345a4829587d20c346c54247864a2d540798b46841f045405d81e10367006c27081b3163a2cc417d8b5283670c945a941158176006c08a8d8f02c3511c13a814306da030c13784ed106904561878dd28177006c0a284e1022a02ec1f2816103c206cc6f6801b028a31fc673830d1c8506ce18e8dbd01e639220b0c3e5041e2c5c5b78b2b061a2e5a05dc115063a006c0a280bb036639346418df11b8203cc2cf8e4702c2221c4198596828b511406380c302260512107c021173106ce08a831d0036078405d4145828a143c46e40bb89c2069c5ce8bb10afa50fc0a28497288a1ac42ae850d071a151406180bb286e1b3a08ac295022a06cc2a7871110b61c9442b8567041e31a463982991861083e001854f03421f244c98cd51996119c04d847b0c3633d20d9c1150a9e0a54388885d0fb6216c39288570366159c268831d0036138403483fb02f6224c06583cd0a6a14ac095820f01e6036c2c484fb1bfe0bcc70f82d10c620a22107c1a10e22215c34683e50d5e159c68c82d5076e1c64198824d041e0ac208ac2950366134400d84e1052e2eb400d84e103662d94001831d09a21a9c034855d078e192425593dd048e045214bc31d16ca03cc5d6429583660a546e98e6100060c7400d80690aba0f1c3248cfd09564f740e3429589a20c746e98e6101e7224c09d8141079a0f1c947818f01e506ce00d84e100d20f64187868d0e22216442d81e10f221c9418a800305aa0d5419481b316160eb41518297052a2c4c4868b1083670ebc0d98b30862b07843468893025620045a0430f83c20c1e00d84e1175d0a6631d84eb0513159c24c427d9732383463f81a106fd098e0f08b4e848f1c4442b82630342264c1238c8c84c72e9c123c68d0c6e08448ac41c799260a94183416199821cec6754115964e2cbc14c81150c6a44b2083cb2b03c232da014c3ad02c1006e083802900364adc09d83ff0afe3d5494b88bb1162109c08589450edd041e3b4801b80521e9c2c181b90036071c123826319be041c6f28c7b1c6e0dec702410787e20f141879457020e22c413e42639fe652d465a84eb1b41091e71c81c7805206e400187a7038e091c131831904c600a400d81c7048e01a431785490f4e160c27e84eb0372000c0348c731c3e36a433983c51af62312131c1c700521e9c82e8e2103721064001424783721e9c67381b907ba000a0e3c549003600a43d38583282e515c90880ff01462334458828b038e490c1eb8ff30716374a00dc0290372000c3d385830036337c1d0948f048e098c27484eb18d9098e713824f057e0cac702842f1aed091e71d8c7d1c0e37a482e84de803700a40dc80030f4e160c1f3801b09d20e8418b8c7280370f9c01481b900061e9c2c18069057e093c1d0862f048e0c541318e0d0c76006c6bf4263a0ba10b2123c4010e12093c15f83db0a9213f4144842d088a13ac70f8673048e1764454900b04c511166b38ddd085f18ec00d442d9c4210663f78e6087cf00a40dc80030f4e0e8467383dd89fa33543f78cfa87431004014806904a10cae15f83ad06aa058471d82471bd10c5e2a484eb0fde325218ac2bf06aa51b40488e4d0a3a383a144c4fd0a920a22138c24f057e0eb41aa82710122232c3d2867124423bec43a41b982f6224c065852b0a6e050409d842710fa06e400f41e580d230fa0cec3db07be2cca0b7cb690e222d1a05ec35516a5017602e9356805300a43b48eb70b66000c0b780bd034207846f2819d1ae631dc6d78cd907c212dc127822b1c5106760018de503423adc2b3819d096e38dc0f284e919be35dc188c24f07c208aa0f2ce0509be31ea0ced2970166314c65a8da10b1a36ca05ec16f00521da42d98eb716da2c545948b4d16f602f45ae84b71722180426f40bd87c2093c94b80b3057e02f45c6416f80524a5c0598769000616cca52816f03c206746f681e5096e39249fc8c6f09d21fba0f2cc55196e368c2b4858d1b7506763b4800301f64adc94b812b0166159c27e84910bea067409e8da9096e387a0cec00301f613f424885f51b3612dc6ff416f80521da42d98eb7294a078c0b78b2b169e2dbc58b8b7d033a2d7c25b8b9b0c0220120cec3e1049e4a5c05982bf017a2e5a0b7c1e3256e04ac94b80b316ea2e0c09ec4fd08ce1624403878d0fd21224779866e805300a409e81e102de06740f2873b1c4d07966c98daf288a0c540598cb5083a36820cecdb70e7638aa0b7c13d03c200a4a5280691c7237940b781e5033a38140f2856708ce337c776863b062d067627d83f109a206720f2c1e5062231b466783bb1c050c462b384eb0b12201c40491d10f1a0e1466e41e58ace0c942c48807101247443c687111ad60e146ba416f834201a46888c53013636840f284fb010a05bc65a841d06b602cca238d5482df0edc44983250256355416a87111e66215c1a9874b02dd07962b384eb0b1232d4403832523a2) (q (ReplayFast.packedGroup 6 0x4540ea8079021e06c408a83c700d22e9c0848baf29a21c0c9bd94670dc60662084c3eb059604240c38b82822b006c60381bb022a043c00d8c2127f22fda0ddc01b180e01e41e38115034206c4087801b183608ac3df8c230ad606ea115c3b506a60db45ef88e705aa0e045fb41bb876a4a3c0678bc7029617ec16a8bde836306c402e81d50c0106c602e801b294501760d8805d00d201e4317801b037618ac10d822b04ca15b413e8dfb1c661874131427d8c3210446f2826383fa098a132cc1b11ce301c30c82638ce6449a115c069003635145ea8d230ada098a0ddc1b10036043c0dd822b03aa2e3a115c56d114906ee60d8b07180e03ec2fa851f10c1043e00d8069021d06c6034805d1a9606c403480791cb606ce6ff861b04e506c600d805d037630820c8d3850d7d055e1da868316a6064490586be82931874132410f821e2f5202ec0790f720172084c1d516e90176084815300b904260848247021215b4a5281d5175e162440391d10365042602e815300f2006c084870326f62fdc5838c1b07762f1a084c01b00d22f540848c230ad606c202ec14902ae09f42b6805d100a396a02ec14900ba08ac0ab861b00f201a4139c1fd059609ca13ec14902ae006c4d68567181908ae0a48157003601a4115856d1a8a098e2088d4a80bb05240ab801b00d2098c02e856d03aa09f42088bac84fb20145d4405d80ba159c5808c0327f2303a02ec05d160a1044584405d8a9609f402e8c0884fb4fe42088c0484c708ac2b681d51686104459f422b979e159c5eb841117a50526034801b00f2055c0a48263066e304413e822b1c8601e403483371cba38cc150940f1b1509f66a29417242221cc04a83370a96186c290858910ba20243e4944d1a52353469b82a10e5e228c684868908d20db41a6426397aa306c115d211012a186c290877308fd0526034822b021e0524123c1d5174d05260ab81d500f20f1c034814907e61efc381836d26f6519c7908198829305245d7836d07d60c349478b308457055c00d806917aa30342b381b18a962c1c02e8c0682af055c0d880691a4637942b688a51bfd06c60ab801b00d22f345f78bf917e2159c452415782ae006c03c8bf7281e37b46f2807900d20cdc70082a11acd055e0ab801b00d206c40ea815700d2006c0d8810f037615b44528b8e837707545d641b197aa301c6068b07184203ec17f415780f20f1c0348109021e055c1f987bf0e060db49bd94671e4207540cccb53136a2cc20abc1d5262205265c783971731043e0ea8b408213006c5fb40798292316c0a4810900d206ec35c822b0c3a043c03c862f11fe0662087c01b029206ec11581b127a221343e6861d0212091c7f9810f25ae02540ab42478822372a0ddc1491ba206ec0a98108845705246cd41bb8292366c6e8801b029204249e79211012a3fcc0d8854b0b1220243e4854b1b96186c9e58da88363159c2b68be483230ed40fe82468293076c0a481b080f3043c412807925ae10c405188c68293076c08482630036052403c8c0704fa01a40848263029201e4317801b052e064430e81ba829301a400d810904c60a5c13e81910c3a04fc0a48427286618bc60381bb80d223440ccc62b0e1e46e20c8c27d045501e6087850f092e06ec96b8199032e0e3c0518079032109f6084826302a7505c908887300f24f3c224851111be11040a9846484c7076c00d8297052a042413e810f25ae02541318c20852f006c0ed8bf6852b04249e7827d83b6006c5fb94a3181a09f400d8567135909f600d88e1021201a4908809517aa159c2c488092442306c30d847e84df0f64a6942658c3237ea131d3d10c3a21343e6944d17fd091e1ab86dc8457006c6104195833606542898126841f0fac47441b3a7722e0a0d8c01b177905861fc83508287006c0348bd48213042400d84c0822b006c583410980360392079c70f021102de16a83551e65006e00d80b7256e4a5c061828b00fe051417687691d6e144c18f891a8177099459840b78036051427080bb01e602dc08a814300060a546b08d8318922d3c67381a107d206c20a1c3251afd045605b80f30176006c0a284e104c60c940f0822a816f03cc05d801b0ace04540d9820f048e02dc13e944704ea050c0b080c304de044c00f807f032e13ec4028c5a84fb31349e8861d0136211442691d10f9a25c4a268ca2816f006c0798115041e091c6b381611b2232c4627863b057a02da123cd8f02c2374a107c1e1036702ec08a80f30036138418381b3041e13845b281611395045607980bb064a04546b38c4d27a2187404d884d0f9a51346b74115864a03cc00d84e116a503ce05d801b028a13840798115000608ac123827d19cd091e0d08c831be20c44675422b962e0c8c595411581e602ec00d814501960f3406d809518fe37b42218e0c81e702ec2a686b90d5a006c270856701e6000c16a83b904560f94388885710b6474c392811503421c64123898f27a20a6463942479996093c634422b817603cc0018cfd060e380464983e1049e068411541b1849e08aa079c5670176153400d84e102f6032c1e685350a5603cc388885710ba1d2c8e987db048e0efc8f1867101b602540d8858901e220ea123c711041f215c8e9811596ea4f4458e40f3879a032c05d80db012a3804649861d27a221343e685168177) (ReplayFast.packedGroup 6 0x4adc2d98eb70ad202cc06180c7025636f40898d9b027a36d20b5c0130a9e05ac0838dd317d626446d4885710b6217431d87250fb6124c6cd841d051202cca228dbc831f15a415c416b8026078465e404987860fcc20687b929b2021494b92b70b66030c18f828b05da063c23280ab0091044e089837104110506095804a827723545fb40bd85ce00fc05e4137807e2f52098c01300360754129854f039d042612980bd0025041e0f08012817b0754a62404b8a260ba2009c01b00260f0c05e8107174e02f4009801b0786012c083c64f015a021c0db879b01b603fc072870507e64cbc0c988270c9a01ac47c89391156497c14240e5a45e0e64413404b81ca012c05e8b75175a2cc41dc82c5107218e45c140e5817a004ca6f8b4080970394025856d0346006c00983c3017a4aec0fc93fb04aa4dbc5c18bad0d5a1f945ba861726d22114426884f0f9a1f6ca268493012a13ec23b85b7171d012e00d81f90095039600d801303f24fec5a040bd80364e445d3801b0026039405e87b9272204240838b308213267400d4107970612b45d740e5802602f4072801b25760d4c9c887b929b2041c5ba40c584aa0fbc9ca93fb0f7253642ae81370c1a1b1402787570b5a03b406280c90212044c9da8580820f2e0c5a98baf25b2119c1f182d510b2083c3c880b303864c9c19c40e580364fec9c88b40817b006c00980bd27222dd4583801b00264e443dc8b3117060394059805da48601740a0813b0055039620e8bae817b4e44a6c89e5160d012e1298b068027004c02580bd020e372c2b681a300364e44056808703f248ec3c08547079e06dc07280f11b3604c46e89369108a1e340998da8826332fc65a86ad0c2e4da41b48845109a1f3423b8cb2820f004c05e8bea81cb34345e58d1b1a2e34442348d0f0c2e15b40d1846702661f543e491d3094a225a05ec04b0026076c60d801b272207e40ed8bf7178e30844808bfe8097012c5b240798d660ff409f8ec50a662564306862303fe013c8f6405d810a036a025c0e50027006c0578b65003602bc5d3801b015e004c2d9929701663adc129803f0096078c05e83ad16620b1c93a87a30f1a256a025c01b015e01e2009c01b015e094c01f813100262e045d58b2f16e6119c0b5863b083a152c42c885b016613ac3c88725288e51142428d8b172e135c26a88008027006c12980af033a00fc025805d042e21443d5801280bb006c0578b748097006c12980af0c9200fc03c870d00ba012c08381451731041e00d80af0262152c2c48253033a18045c1944501660e4c083405d8e1a152c00d80af0262094c02e858909162eb45d78b3107a215749aa405d803602bc0988253007e201c02e91d10f1a511c0b580b3170e11d4599410796664ddc593404b8262201c02591d102aa163c083419780ae126a0c3c3c10835038637b80e080fb02bc03e409f802a027a0b7c0570a4d05a637d86f282af52347574153837227b20a1c6911f4904fe055850082531b245734125821e17b2046c4d10119046e192829a823324dc573411585ce046a05cc2e7017103b6076829e81f3059407c410f82ca1612084c6b10c41033e4778124818314ac27740bb835221c204fc01d10f901e65ba81e11b35012e40987ab100e4744025816b11062c92025c04b16d1017640987ab100e47440b789cb00970eb45998b57058e09ba01fc2530005006e025801b007e07545de403f809601e401f843d1639012e02e81d5007e01e421e8ba7013e01c442787db109a1f34422861900f200fc35c854d0d5a01742b681a30b1210f43c680850a262dd45c180bb08ce51349d587f9012a10a406d80b301920314243811309a6082426581971732081c025409f80f200fc21e80c1175a01e404f803e818301e401f843d01822e9c02e8079007e10f40428b750c362e0c1f59377113a02cc93740c1887a2eba04fc3f3078e1574381935f20420464094922702d24afc92486e480bb006c60d8069007e01e4060805d0f72050c00d809e818308149a385130e89027e610861900df18ac4e0405d8036306c037801b0e0a308c03c8ea500360172037c079078e006c9888c23183601765ef82cb07ca2ffc0c38bf6807f00fc63d803f191a01bc060805d0ada068c01f809f0a92324463486ad101e185c422884d0f9a11dc639409f914a3242037c03f191a01a403c809f019e13ec03740cf819e027c03c9417078a01742b68549007e01a42c4880700de47440c98883251e30c2067c09f00f201a419b803f1925030601f81e4813f01740ea803f1639017600d8bbd007f017427d807900d200fc037948f013e0d4c1b680c11b1638cc6fd8d451cb60ed416a86730c3a07f436140c1807e01a403c805d09f601bc03480790436021406081b30c3209ca060c62b00d217546a582cb0b324154121910a813f01e401f83c52822017427d8079010a066c01f83c5251e01a403787052042086c9f3882280df02141e281a50d620cdca0b94572422112434b815301fe028c213806f06da06242048301075214644ac80c108ca01cc2f5809e80df505c07f9211084e1124042819b00de119404f80df289221d201fc11503aa2e3c08a81b1021e01e40348549021207542b68bad174e01c44228755007e0db40ab403f810a033c24a812b027e052c0938b53007e0f8ca1380da8213))))) (q (q (q (ReplayFast.packedGroup 6 0x3e40098abd0026006c01f805d002603e4014801b0ada015c0328067017a0b24533857308220254605913480cf01941dc801301f200fc08c801b0ada015ca439135112a0642032c01301f200fc579405d83aa03e42b6817d144228d45139369108a1e340998a288033107c00c40498036075402e403f80521ee400980f915ea004c00d803f272203e455e801b07d6004c07c80bd14ce186c1658737159500fe0ea84348053004c07c89bf003700a4033801b002607640098057007e05ec44981530a562794431925d00d24a9201fc01301f2015c1f683f102520454024803f00ca4a5c95b80b3018e04ac89a85891012474c038809f0be501c63e583a513f6038c1a080c513e1019600983f1022a212401fc3c50d62505c9c8945d127602ec30289028037019c00980f9005204a402b801b1482291c2f78a1d0ace292c01f8589149e201c40487b923a21e3452883851485006e03380290026069c1f8801b0006032c449808d0026015c07c810700d22a4200dc0130036023400d889301961da4173801300ae0fc404c91350a2a016c1ba833d06060be41d1401b8026015c07c83ed07e2006c3dc9297256e02cc06180c702560194038809f14ee28b456f816f158a1634530407187e2069c1e18ed510421032032c5630afe1acc0d3846f004a108407580650939019e00980f9149a00a4009805701021da40bd80cb112614ac0958067039a1e044318069254a505c038805701f22a245458a95060a2a0a033c17b0aca1da400980f90252015c033810d0b110206014801300ae03e4024808b01024a5c95b88bb0166031c0958109013e298453b8ae315be178c562409f81f2015c1f6812901ce027c05b84fd15aa29d456185e314bd042645d83a501c6031401840e781f22adc1618abe818b109c1d283cf122e1504485409f959a04f456c40818026045407c80490102027a05bc8a5100a297a04fc05701f244d428a87090c5e250c8d34081802604549c8825080cf05ac0f784fd03c228aa014c0130052019c0ec8013010202363b4870527da0232040c89301961da40d383ef0026015c083805b00d20202046c89301961da41f7870500b64d7c01b837481030dd43b48893002603e41f7805b017a015c0d380cb020e0f1c0bd85390a560ccc19e93dd05f2096c1ca80810856299a033c029027603e40098769112604ac033808b290e1d841718071151e29545498a95150e508454240718c561c2c02b80f90226042404680710c3221148c391d1059a04c2046cadf155a2bc405b8d8a80cf05ec29b852b1126032c1fd8769034e004c02b81070116027ca0b805100ce1c349e440298026076400980f9009200a41f8808d265e0b8c009811506e90236014801301f22af400980f900ae006c3dc8a33076e068404680bd256e4a5c06380b30d660fc40d3811501ce0f0c2068821075209340628af30d5a4da454f89b31fb62112062d297018e030c059857f256e0fc40d38065029a03141ca40e780ae03e41f684b5026e026c2c68573159903163dc8013024a015c07c83ed022a0f0c015840d10420d045198ed503e2191c2c885410d0224e448592cd099613ec2c4803f100e1b6c56640bd802603e4576408d80260b22014c01300ae00a435992970afe0ffc06180c7011a157c45d82e308b610848d68030811b4a5c05980f9018a210407c805702d6057c1f688f1154a083407340298026022ca4382e302820234385818f01f219240148ac115e22a044488af6805303e405e84e701c200a205ec0f9017a29c20a0c013290e063c171805701f24844a0b809501e2050453b8a6104e22a620a0c01305c6045402b80f90281063e07c84ff14dd00a60148a9c82d72aa40f08a2c82bf289c0f08aa282831c341b988890b7e466209dc01303b104de07c8a6682630fdc0cb411395422bdc55880b715c504265358a6114b202dc52b410784aa0c6c1a3408b802603e404540c59442078453740bd80ae03e45378a7f14a60e6c22a93d0811b015c07c8a7715522984571816f0e522a64127861d057e011a00dc01300ba049402b80f907620b24570805701f20fb455e801b159501760098434803718ec275801b1dd9012608a8003147900fe2a784328037215c42d87250511004e024801b007e094c12a80130a9e01741e194d925764fec1a98bff18362f7c09b8bf708ce02f461087e50276185c3c5884d011a301a05ec01b007e094c02e8bff17ee119c00993fb026e0edca6c8bdf05aa306c8e392bb06a6153c0d087b9018a308c60386af02be04c407d88570f0a1e6425182f4811b144c9a185b680bb006c084803f807e01260ea8012807f004c2a7801b017a012401f8469026e471c5ff91ff06de02341f9836b1846528c2754049803602f400983b700ba01243dc8bc717fe2fdc60d85251841017600983b7003602f4a6c80850a9e06840c7810700ba2ffc5ef8bf71846156460d82d507c213ac23386af1dda107427d885710b602cc3e487190e4a20bc06d8291090a197404a84370bf2184c23c405d8c92006ca6c805d095602cc0a081131c3621fc6b741419b1e397415283a6822710746fd887f1acd041e0c7801b017a53641e180850026153c67e8bc7195a1cec1f8805d05aa339c20680c3018e0d0c1a98cdf02823cca05ec013003602f40b580130a9e041c5f58da9252e) (ReplayFast.packedGroup 6 0x5dc82a415382ae0752067c3f1078a039c0d282e304ea054c0db81bd0a561d947e681cb0186009c0a684730f963a1c02285150666080413d88ab019d06960d2929706663a1a0d2c0d507e20f140db89f90379054e13a815307e202a421380ad01460e5434e81a505c2097c2d1859b0d460b7a199c0e70e0906961f883c5034a0ccc7e681cb01d200141d4853124b90cce1f883c50a5614e449d925c85f70b5407a93ba839b075405ac05706c601a40b282fb03ba075c201810100e217940a98117039a020409e8067016a004a198c0e70e1d0cae1fe8255015a0f3c0878e76863b0f241d487f5110202ac18e4329827608340e982bc864f25d438782ff01710c9602b810702010c8e07582c500cd05d60ba8617031d004628984cb0022012a190c20b0e250c761c78f38816b02cc2ba85fe8007000c05a431b80061a2a177c00305dd0c660019480862f000c36b431580060c820f6c00303d90c460018866861f000c2da430d80062922183c00328e90c160018df28603000c9b842ff80064b2217dc0031d510be60018f2e85eb000c73842f38006298a174c003185d0b9e0018bc285b3000c53c42d7800633c2164c0031ca10b0e00189f2857f000c6fb42bd80062e8a15cc0031bb10ab60018df4854b000c28242a380061422150c0030a150a7e0018ca88537000c5a842998006341a14bc0031ac50a560018d588523000c6c4428b80063782144c00315a509f60018db084e7000c66d4271800638c2137c0031c1109960018b9484c7000c6dc425d800638fa128c0031c79091e0018e4083cf000c0f3423380062c0a118c00317e508ae0018bd08433000c5f3420f80062aaa106c0031b8d08260018d96840f000c61d42058006347a0ffc003151907c60018d3483df000c68a41e58006350a0f1c00315b907860018a9a83bf000c57541db800628ba0ecc00315d107560018ae6839f000c62541c7800631c20ddc00318c906e60018c568367000c5b041b180062e920cec00316e1066e0018b3c8333000c70b419780062dfa0c8c0031ad9063e0018cc682fb000c5964175800633b20b7c00319a505ae0018cb882bf000c716415b80062b1a0a1c00317f505060018d2a827b000c70a413b8006305a09bc0031b9104ce0018c188263000c6fc412980063962092c00319e504660018c8a822b002c00b85dc8227000c0ee8ae6821f0954a1a91fa80471ad435b8022821b44dc82a823322c103e60048056816f084483c81af2149022e09a87550f1e022a004c00301f200245d0810d0006002472a8e5707be393c05b848c81f3000c07c80e71742395c086c38902131da43b740f981ce03ac08080030da21c1c0838c8704a603e4677410780060e22080c003174103e632480e081d7000c72740e780060022062d39f10be1eac41f40bd8006219c3179162812f070c04b40bb800630ec64484f518f102e6001862f10ce465a04bc003012d02de00183d2814f19ac1e791c1036e029c39c409f800634546e38d5907720b54361409980061aea046c0031b0d022ea42935b064d02060018c8680e3000c60a406980063502033c00319dd0196001928280bb000c717405780063712024c0031c3100fe0018da48053000c72a40139cae000e00180128037018c0ad401986ea1052001c6ed00060064014801b0202006c00c80030dda00fc0148049152210e4087403f80320fcc00d86ed281a1ee40244029a7da02e200dc01b2826006200dc2e700520dd416c801b0032000c376926108721014271401b8dda265c930801a80531bb401f80290032015c39d87b91346075428140578032000c3dc8876807f0064376899707e648bc229801b0e7600fa00dc00309ca000c72440198286015c38080031c8625d437680190b6600a400d40578032000c6de85b3003225d437684c100534e4434b401b83b60972001c6ed0006006c4d881428037006c00180290ed2000c376937b007d006e001802900361bb49bd84528053000c00d876900521c04260402980061da42d0801b048d000e014801b0a06000c0ef890e80930b5c6a24029800600a400d84d1009210140ba404989862572001c02900361bb402b800320420db41c783c704320122001c0570dda00a400185070201000e02b80030dea1bb40148d8f132e006c281805d05ce0f1c67e938b09561924a3381c680af00a4376848f00361ee4229803f83aa22f2001c03f00521bb40019021078e265a001c03f0036140c02b800300b9015e01f801b0a06015c02ec1d51345015e01f8cf51b1600a400d850303421bb49c58e1b13320d6c72e40499376075445c403f8dda00fc0ea848f183500fe00d8ba68053006c01480490e0200fc5b240498052006c6e58ba703ba1a8201fc1df0d4100a600d85670dda161c01f87010df207840ed825d1756000c3309263252e4adc75b86890c6202cc0958b811b1600a4400403f80361304376848f028500ee85e90bb04624302014c7930f2a1c943f885228037006c01d843900520b6201dc0190053006c9c886ed0d2d006e4cb86ed26a624ba00cc81d00761a82009c0f900260174024801b1522004c07c803f02320064014401b81f2004c55e80290092004c07c801b0ada015c032806700d2185c9b4884d14ce1f342089135181602544db406994ca4c0c26f8ac880bb004c07c81151522)) (q (ReplayFast.packedGroup 6 0x2de28881c8815f009c00c8023004209fc0578342816b1bbc2ba803e815f009c010836b04fe008401380b5076601f4740801901ce008c36683db03ba05540ce82e10535027e0b58209026e098c2b881b280fb009c00c80e700461b343858021062e19248c58065068d01261e4828504460a02013c0af074a1e04056852b009217940a38f51020a278401384ae809300640108023015e521c0ea80e70d9a1c2c0e680b906e6055428a8157062e19248d240238032039c0d386b307fe012401192b700fa0f3c056809f029e051c49c89090061008e00c80e7004604240ea40b582ca0cda011c27f0042008c0b2804905ea00640e683371d021bf41d993b10c2e07740ce404980460ffc010827f0032039c0d38eb703aa012405a808f07920b6c41640b582a24adc1d283cf015a0534485408f83ba023a04fc35b0749023e37e83b31d0205f40ce819b058e0f6c30b83632761008e01180498032039c01880e70a82008495f4023803208240118095015a06cc024827f0aae00641ab811b007d012600c802102d60a5474e8211003209fc1048617004207b489b402384fe00641048617004205ac1428023003200840b5808f041e012431c803e811f02bc07c404984fe00640f783b9050a07ec10485570c2e039c024829506b2027c339827d290e06cc17d8787109625d446a404984fe0064104835726d221143c68019252e055401f80b305c6098a011c1f703da0a5474e896e804300840408769004609fc129817b009101661b081fe8093044c0cb81b10b4e215c8e982170339008e010801901ce1da4366827f026e06e40bd81b300460a5401f92d910ae474c46a82088047006401081b902c60fec12a88cf0be209fc0bd81b30ab6094c10780e70ed21b3438581a7007e1c8492380230ea207bc1b280f50412185c08d91952172025432540218032039c3b486cd019609fc0108049026e00fc131808f00b20a544f681b30136082202cc27f00320162047d447052a01662ef820880931da413f8619077a098400c80e70d9a032c166804900b206c404786c110a21eac05a944701de0c0418d8406816b006407387690d9a09fc4f68350811f155c0984059859a1da413f83bd0032039c36683df00b2023c0ad80b710a21eac05a8406816f085c15c408f87be031202cc049059a09fc00c80e70ed21b3438580cb051a07040b281e70eb61cf4a1080bf21210126010801901ce1da436680cb04fe07743d6884523a201242d3815b04de511c4a440498ed2006407386cd04fe012404d81308033039c0148019011e192418b816900b2039c38282cb2315023e047801906a9023e00c80b7011e0a7a05bc0590032033c010810d016e06c4132829b0bbe067205bc10d0032016405b813c821b00640b440b78f5a21148e8809b052e4b64098409b8ab6026c08d4037819600dc44940598032020407389b880330dfc94b92b70ed215fc1f880b700b2044408683c303e61034176801913e219dc1a08375063e021447b826680330064376837f058a039c0e08631040200a449582ac8223490425e86ea821b090402c837f058a4a5c06192b701ce04440a68039060a0432120c019256e4a5c13d8111869e020200cc0b70c3e044400c40598ed2039c02c938b042a498a02cc0b7256e1da42bf83f101ce09343f38059042a4f9475c89f104ea235c1204275a52e4adc205827b12a61aa2126c0b706fe0fc42bf92b70ed2039c0d383c312a6103427b88d7049a0cd413c83690bad09363b4857f04ea0dd205bc37f058a4a5c06180b307e215fc7aa86b301ce07040d390c7069e02049c5831d0dda093405b860d040200a409e808d090218e41f0833a816f0fc41e0857f0ed24adc94b837f218e3a741a78081081a0b147aa81c1034e07cc18f883704ce234c10080b70119099e13385d686ff1da4033434f8ed2019c13f929701660d3c09e86390582146a14fc6b90e0a033c9c5829f0362065c58e817d0aea16e214fd38b077e0a7c0e3811905d215d437781ba853f192418b813d0f5a21148e8829f0582462a14fc29f25b20492047c6ed02d2023c43d426d859609b21bdc5790ddd046e30b93f711a9019607389750e1e046c08486a7062e192403291bc8127095c052809308da252a1b5c1dd02f90b3e16782cb03710cce19981b9058e0ba21b4c0d7252d0d6e02280a084ff039c01441f3a52e030c1ff827f03e50d5e37680e70c3e25d21a7c6ed0cc2023c3b487ea811f1ab42bf83ff0dda1ba431886b301ce07040d3926112ea0804046876927160d3c0d083bf00ce0204059808f0582093c1f0933505a60b541d483c100d10d5644980cb07e2039c01bc70500b600dc209435183be046409b82df05210d36073846a81c3462c19980e0868f039c19b820d068706cc09b803f02d60efc2ba86ef04110cde163817d03ba0b62070c2e9023203840dc433385820b340b541118ed2123a085d2970186111c088810b01f10b8e2b7938c82f705ec2958780818b073406242df8c320ef41ec82cd05bd0b8630b82df86ba4ec213fc3c304fe254a13ac3ff0a824afc4f891c31cd21892134c08d06ae01a212fc08103fa01a2100c071019e04020e5c55b0d8506f64be8bb70c322fe20b9c9af17e9014e38e81730016014a0b9c71d054e09a40b940cf87e2033c39d8155028e0dd499741a5a15e) (ReplayFast.packedGroup 6 0xa144ab85c90b961194289802586220332001c00f01d60064a6c80e700ee0f0c00180db0082082c499804104ae03440358017054e1d7c99280eb004a144c47c40258622049c11b88c9058a09240d7817c8007003ca6c9325259a03ac00c801301ce1c14a7b840900ee0f0c05580a50b16253c13b820b0b2a16442c98e99004a14d4295853b0af60ea417282fd01d2005c26680d1246a0c4411b8003058a0b9a001c19f046e000c0e190eb0d1e436a012c6eb0d5214fc463802505ca014c1d44025835224ec14e8024801f004c073870529ee1024a6c80770786095403c807f001e0a1c95c931904aa02ac049801701aa41fa049c2550416164473b80eb01ce242415d804f11f2144c1888fef0cb23e0a007c3c30c1a4e642e6804f001e1a148e682e480ff0954073870529ee0a0414180a50c1a4cec2a0804f1cee1a14370863f0f3a03b401289090b96040c28984ca80f30954a6c807e80ef004c1e1879b01ce1e0432781f9015a5364043852d0a5606dc06d80ff00ee10240c98189104e0964326806b09e21c141908e991cd21baa03bc0e70026536c997401381ca0f0c9af80670786408404683c308260e6420a836f06a64e2ca0080e726be40840808013027a01c403480290f1618ec313821100ba0974287838701d605a443c4031827e1acc1fe8ec512b2095415880790792024c057806d065e48dc08780950c7e267c0188077007e0ca474080fd01d625d408d403f807e074c0a14077a7f601da050c1d100e100c6075813f0d660ff4762895904aa0ac403c83c9012602bc036832f006248dc08780950c7e267c0cb819d057a0a6c11985570c2e0f8c02793cb0d0a1f1c3e682d3109a085c0d993fb05f2076c09780a0815f19d418e40a18eaa1e3c99580b3038a15dc0cb409f80ae044c080409d825e023204dc30504d501fe78e807f01a624fa047d09d09510196850816d203d00de01b80e707de1f64080803706aa00dc07387051d4a01da02dc16901d500de01b83ef245e1da47528318806f00dc34f876904fe039c86386df00ca0cfc1b6840b09520ad403b80c90202016c0fa81d5060a3514128812d02bd019601b86df07de10341c882b3068a0e3c8cf92bb05a21da403280e7218e023c0488085009602f2048c0eb05960202047c3ef265e0c6203ec149010101961f78353082a1bb495d932f04fe020408080eb00bf04f404d82ac808f01a41b281d4806f039c014804700be019435c83f5006e0db403b402380463e1c11281be80ef06b418c40658ed2017c0d6804706da0c62030c6190101017e86380eb0202016e35c896904360c143158081138201a2023c3f5265e0404075813d25760204023928f07560f1c1fa838f06960e4404e935d00b6105409580b3005201c42bb86ed0c321eb4422884d0eaa1dc40e2838304d9016e863806880a307440ea4047a18e0fd4947838f06920abc1e183c70c564cbc02d876906060c1411c8085063100c61fa93a2805b083416481d7004204ea013c0f703e1008e322913e80430064011802101ce00b494b8026805b0064018803f0166011c00c8021006205ac01181b9005a09fc0738975028e05540d984c50529011e06380c300620064016804703660f2c06a82ea808f00c400c803f04c615bc059802102d6008c0dc858d041100c613f86fd00a2017c1ed8031008e1eb40ee884523a201840f18f1503be4a5c090815a80c30064016805100420192018c101005a09fc3b080310aa6155c1454031805a03bc0ea827f0046006401083330dfa017c1ed803100c20b7c14b8901032101861d980e7163a073c07781d5060a06ec1ae8774806309fc37e802d0046008400c80e700622c7408b83050c560182018c07704fe186437e80e7003200c401080230666085445340618e160c5c109405f8042019a028c051005a051c0ee810080a309fc0238619005a02dc0a386fd0766006401080230666076c16c855b07b607349d8404780460202016c0190042008c19980e7005a25d4048804705e60ba40dc820707b60d8c0ee80bb163a018406180c7060a18ac013805100be42ba023c01901ce00b44ba802104fe1ab41de861900fa05ac0f7824f008e06cc0d08481108a4d640aa8294808f006403e81ef008e039c016897504fe055414a835f0dce09f203ec04704fe186400c80e7005a25d401080230666023c0aa807d05320b7c2a986e703e101f60aa82f506c601f427a86e704e5011e13f861901220064073802d12ea00840118333041e0b640ff815507b6093c02381e0812300b401180210032039c2d98026811f18640ee817d03360d8c03ec3db049e047404840778032008401180e7004d00b600c802100460ccc07383050c5600b438586cd230d00b6011801901ce008419983050c5600b403b83d501e501de0b280e7256e017c85780a110c60d5c453405fa52e030c1ff857f1eaa039c07881a501a6116c3878975013100b607380230c560c1400c8021066607040ea808501f241540d681e70eba1cc401383ff0afe3adc08592b705da3d5441490af22d244dc016805f00ed009e38586cd062e19240704023804209fc00c8023004e01f4057809f0012023c0ea40af80fa09fc01380190046008405781d5011e05ac104813703de0ee405a40af81ce1b343858145062e1924188862f237501f603e80af03aa))) (q (q (ReplayFast.packedGroup 6 0x39c05580828007021400480110bd6000c8d9940f06da087c75c801700160652001c331002242dc042800902ca17ac03980eb08a23ae42fe81ed21aa1714001905b22d6459c11f802f22ca0cfc8c740098012023c073870507e647fc00890b7001e17442f580771ce61edc06f925101b60054005806d060a02c421e8311224e439c04b909a811f002400780110ba217ac9a78e730f6e03744c14009801201cc07380ab01be0cc4041c305230d01d619891868013006400885eb01ce00249a7832b00e9002600c80110ba217ac073808304aa07e41fe80311ce6133c3db908500160a9c004808f064d002617f80770012086414a8263026a16ec8124083802217440f4401188c20042035c073066207341bb9164806b0b1401a405b866201cc4b581ed02a618ca011c0e729ba4802008c083004603ac162807301ce029c0089075208e1c14198822d044a0fcc82f903722aa171c80f9279259e3cec8c285350a564974080845708ba06bc04d84c7202a253c0a94011814e03ac03b80e7060a016c44d8011055a185c194401184aa0f0c00884a90506080c93c405b81ce01aa011c08300e603ac0738245047608bc05380930ca20c1402d802321f20a14198927901aa0ce474c405b80e6171c93c914522b6455422e83312152016c00781d48127029c0399157228643dc1989155214e05dc0ea800f06de409a041c0730106008c198801b01261d9c20580eb00ee039c053845d206602d482a8305115602b4007810103aa074409d8617046102d60738229030244dc0ea800f0609029e073854125f5024e113823f2079020e22e80e70b8e17f42a0927900e6024c0ea80a7204e08841828083230e0dbc198409381d602d40499155013605e480e40a78b8e17f42f485e701ce150403980eb001e0cc415687330a8645540538617230d029e007807701ce0ca40538246812702d40c0817722aa42b2047c57b126100f60808077020d006613f8057076601dc07380eb00e61c2c0478093062a0b1c09282e7003205d401e408f81ce1c2c13f8057011e01dc063807100e603ac07381d3020207e406586190c56461a065c119019a071a063c0eb00ae023c03b82cd018e032c09940c780ee01c402b80eb059a01cc047827f019a031c0e340cd8766219442b91d3122a074c08081f90375032e08c80c783a607e408040bf81ce1c2c05f40c580ee064409781428187039c31583052329023e03b808e817f07b4049c649012502f60a592a4817707440804075806201d205cc5631231009e188851502a6009a03ac07506e102de0188010816b02d48ae8181209d02d60bf818320a102ce8498171210502be86c8171233902ae16780ea814b039c182409ba0a241ac328906c812701cc18b918a80d3415480c9023038601a2032c06502ee059c8144075813e3adc1924021804202740384055815a22aa013c62f004e048c859403584be006e00d902f006a440402a824b2211015602a844d2209015600d902f0126441c02a818103a9007e0718f7d00da0cf427b87b320e6007c12d88988037006c8808093220e02140c181d4803702142278093220e01ec07380d701b20754075802102e205e485e90a301c6006c91e8039068214f44a6809a80ab029488184570126441c02a84d7217a02ac03a92411ef90156052910300aa0594049910708ae44242ed82a325ee10fa055c165012602ac88340a5812610dc03a842908ca059488380a50f5e1ed493887f7108644442f39251221e129c15040ab861e4442052c093086e01d42148465220e4af488781650b86024c88385fd25a2167488884d510861f043fb82a5093e039c33f409388be40bc22e91090496440401ac0e700e603ac88980210e0a0b0c0148071027a0ab43878617006a442c033862b006e003c01883748007000c073870f2225011615f80450275023e02b807103ae0752045c9590e2901fe1e7811480131004004407d8aa211da03cc017023d00b601681d880e7000c075406f8aea050a034c1bd02e5011621d8198800f011400382dc80b705dc0bc906c808301040c081712055010686f816d20d900ae0158960800f02ac00380408007039c001897480a3057418690e28027057418690d08007039c01486ed00b60fcc917802100e204040018ea500a1000e010807100e601a41dc83f3245e040418380e704d202341f182d503a20754001808100fa097c209801303960e44033831100de0974045876b0f0611fc0d782f080df143c189806e80e70fcc9178021281a0c6202dc0e700b600a202cc07300b2083a03bc02101d501ce1b3836503dd009e01381db03fe03ec144402785de009c0cd405388de181c15b4025804253b200cc557031d004e16283b90d5a093c0fe93e880230f0c98c92ff0b82023a007c003001e47fa001c0032402003e1f980e70e0a004a001c085001e03ac00c801301ce1024a6c80770dda0f0c0018053012a029406a8025261a01e4971845d269e115c22685290622132c008818900e501e60758079275200a4740807f02fa05bc08d818e80ff03ac162807f0c7204f203fd10d20ae090c8bd407981d622bc2eb806b82ea0b5a025c55b02350096a7b80e705061f943068541009e087497d83a9004a012c00b93868097029401580e900950096073802480a7039c14080db04ae502c068806b1272) (ReplayFast.packedGroup 5 0x28c00d86a50abe08d406480528037009c05480950022003c25980e70c560fbc99780a5001603ac04080910036151c0da802d215e0694426816701a61dc4868881124aa022200dc0a50006039c007862b22f200441f7932f00ee49749c1918306220df418480c9003601ec00f824300d1009e007801107de4cbc4a28c0b243a0d4c013813c805b0294039802d0d81009e2a380a500e600b43609349004d00b61de8080804f01cc2a380a50d82212c3a388450f1e14bc078857b01ce18ac00880370d5a002c03b8027005a1a2403882ad011a01740d18577025e0cb4868822f00fa0612016c52d0016059403b80c1089613e2013c00b02ca01dc955890701c6022c01c80da801f003c02b402587de0d3200bc1d100150046040801101d60b04033401180ce0204075807701ce0114040813d077a01cc075863910720ab2007c07700e2075c005c1d5001e000c03980eb01ce004400583050c560cc48c391b50caa46ba005c0110016003c0439487000601cc07580e706620c443178099236219548dd40118016039c00881f9010e0f3c05689170cd63a642cd83208023003c03980e7060a18ac0558074801f075407394df01ce002c0ea800f0c560c1421e83c5000618bc1889183235635ec11e912680170754080800900e6003c04080eb01ce017c0144009807a015a001c0090022039c00b8705004a4d3c05b80110bd600943db806d00160054739934f0ba2002407380170e0a0fcca7b92fb0006009c15480db03aa0c14058804f00ca222c20b402781ce00442f580250f6e01b42678e730ba24bec00180eb03aa0c1422e80af0166010424180c5038e0b2c8684025802242dc00480eb006e061c0338035002217ac0048037216e0f0c0c68009030e004485b80e70786015400185eb0bfa00dc10f8079002e1c142e2925112aa009c22e84ca802f00442f592fb216e002415580110bd64bec03980e7010600442f58003001242dc92892fb002e03ac1628025030e0f049af934e804b0dd401b8066802f01cca5e840f008e030a004c003002217ac0398009002e016401285fd0662459404f898901550096001801700b2002403981ed0662459200bc009000600442f58073039a17f41989165052602aa004c0170012004419880e7000600b42f590b725f600948e580aa804b01cc0758025230e26040304017802217ac92a94cf0662039c001802d00e603ac10f845103da4bb4026916b231a43548c790b70bfa4bec2f0866309ba006c2d79187087e07ac307804280130de4001c0110bd601cc07580770012000c01b85fd25f6005c0fc895702020254156803f009609fa00bc33100e6)) (q (ReplayFast.packedGroup 4 0xfcc9008001001605941ba400180160594009800103da01ac00280030002004c008800b02ca039c472805a800b000400980be80070024000c00b02ca01dc18c801901ce0004235839900220f2405681b70612108a000c011001601dc03880150006002c0b28077218e4aac000801101ce006c0248005247a018c06d401b80224e7403b83f30006431c011800b02ca05742bd92ab03161acc00080130792039c101830906160bdc4a28ed50ca64a8c212813901b63cf422c80b8800701dc00880710016000c00ac0ad0175000e1f98077002201c400983c90016431c011800d036e1e04184852b25ba0274001803b0646000c019400d8202002c03b80a08003004c00883c90016059403b800d002a00740d582570056000400d84b902b2007c3248317001601cc07580e70e0a0084876401f8036005400e80110792003401581ab04ae0fcc14792008037004412b83c90356004c005816503da02fc97c806a8033008c0084013802200c400c801100620092008c00b02ca01dc18c80e70052029402780110016059400180eb00ee039c007803701ba18ac00d830d02ba004c0288f1f0caa439438286e1003e1a942af8c0b00f649748d690290976060486e401f801605940ab851521b9006e073800f00220374382800f00220fbc052804f004e) (q (ReplayFast.packedGroup 3 0xc03980eb00ee039c000813b02520afc25681988003003c0018011001601cc0758005000e04044e4948700020ee4004837b05220d7c1384009801601cc446400180060004002807301d608140f284ad0281001e00b8005800601dc00080eb026608ac11883b900de1bba001c00d00060fe400080110016059403b80e7079e02b40028037265e2514033899500fe521c9c1839f00121a7c4aa874302c2001c05e400981ce0004188800b02ca03ac28a8157058a45ca002c0030002002c0b2807301ce0cc447280050c5e0c4428a8157234d0016a43801080070004008800b02ca039c0018373064e521c04f40038022) (ReplayFast.packedGroup 0 0x3c00080030022039c9df400180ce)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30751 : (runProg 6 (evenMask 217) (s30751,get4 s30751 0) p30751).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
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
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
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
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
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
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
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
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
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
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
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
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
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
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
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
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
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
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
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
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 54] [12] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [12] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 63] [12] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [58, 63] [12] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h16 h20 h60 h72 h80 h88 h100 h103 h104 h120 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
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
  have u84 := (R u20 Z989 20)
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
  have good : Claims4 f s30751 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3739,Z6684,(R u1 Z3 1)⟩,⟨Z926,(R (R (R Z4710 u60 60) u120 120) u124 124),Z926,Z926⟩,⟨Z1606,(R Z5291 u103 103),Z1606,Z1606⟩,⟨(R u113 Z2708 113),(R (R (R Z5815 u60 60) u102 102) u124 124),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u100 (R u72 Z180 72) 100),(R Z4092 u103 103),Z7032,(R u100 (R u72 Z180 72) 100)⟩,⟨(R Z1142 u88 88),Z4978,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1994,Z5497,Z1994,Z1994⟩,⟨(R Z2994 u124 124),Z5990,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z488,Z4314,(R Z7501 u88 88),Z488⟩,⟨Z1343,Z5067,Z1343,Z1343⟩,⟨Z2249,Z5587,Z2249,Z2249⟩,⟨Z3284,Z6222,Z3284,Z3284⟩⟩,⟨⟨(R u16 Z583 16),Z4510,(R Z7677 u88 88),(R u16 Z583 16)⟩,⟨(R u29 Z1473 29),(R (R Z5168 u103 103) u120 120),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R Z2433 u103 103) u112 112),Z5696,(R (R Z2433 u103 103) u112 112),(R (R Z2433 u103 103) u112 112)⟩,⟨Z3551,(R Z6480 u88 88),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3810,Z6766,(R u65 Z30 65)⟩,⟨(R Z986 u84 84),Z4907,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5310 u60 60) u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2769,(R (R (R Z5836 u60 60) u103 103) u124 124),Z2769,Z2769⟩⟩,⟨⟨(R Z270 u8 8),Z4130,Z7183,(R Z270 u8 8)⟩,⟨Z1170,Z5000,Z1170,Z1170⟩,⟨Z2138,Z5521,Z2138,Z2138⟩,⟨Z3045,Z6022,Z3045,Z3045⟩⟩,⟨⟨Z507,Z4347,Z7553,Z507⟩,⟨Z1369,Z5101,Z1369,Z1369⟩,⟨(R u45 Z2303 45),(R (R Z5621 u102 102) u120 120),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3331,Z6278,Z3331,Z3331⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4548,Z7821,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1494 93),(R (R (R Z5184 u60 60) u112 112) u124 124),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2514 113),(R Z5725 u103 103),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3613,Z6532,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3866,Z6809,(R u65 Z67 65)⟩,⟨(R u20 Z1004 20),(R Z4928 u102 102),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u100 Z1800 100),Z5441,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2831,(R Z5855 u112 112),Z2831,Z2831⟩⟩,⟨⟨(R Z325 u8 8),(R Z4176 u120 120),Z7314,(R Z325 u8 8)⟩,⟨Z1205,(R Z5028 u102 102),Z1205,Z1205⟩,⟨Z2178,Z5541,Z2178,Z2178⟩,⟨Z3182,Z6082,Z3182,Z3182⟩⟩,⟨⟨Z543,(R Z4387 u102 102),Z7582,Z543⟩,⟨Z1396,(R (R Z5124 u60 60) u124 124),Z1396,Z1396⟩,⟨(R u109 Z2324 109),(R (R (R Z5644 u60 60) u112 112) u124 124),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3413,Z6406,Z3413,Z3413⟩⟩,⟨⟨Z724,(R Z4628 u103 103),Z724,Z724⟩,⟨(R u93 Z1527 93),(R Z5226 u102 102),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2549 113),Z5742,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3647,Z6564,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3958 u120 120),Z6835,(R u65 Z115 65)⟩,⟨Z1095,Z4960,Z1095,Z1095⟩,⟨(R u104 (R u100 Z1863 100) 104),(R (R Z5473 u102 102) u103 103),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨Z2893,(R (R Z5872 u60 60) u124 124),Z2893,Z2893⟩⟩,⟨⟨(R u1 Z421 1),(R Z4220 u102 102),Z7381,(R u1 Z421 1)⟩,⟨(R u93 Z1292 93),(R (R Z5044 u60 60) u124 124),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2211,Z5571,Z2211,Z2211⟩,⟨Z3245,Z6182,Z3245,Z3245⟩⟩,⟨⟨Z563,(R Z4439 u103 103),(R Z7638 u88 88),Z563⟩,⟨(R u20 Z1424 20),(R Z5143 u112 112),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u109 Z2365 109),(R Z5674 u102 102),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3495,Z6448,Z3495,Z3495⟩⟩,⟨⟨(R u16 Z793 16),Z4667,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u29 Z1564 29),(R Z5259 u102 102),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2589 49),(R (R Z5797 u102 102) u112 112),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3708,Z6644,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3759,Z6704,(R u1 Z18 1)⟩,⟨(R Z932 u84 84),(R Z4716 u120 120),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1639,Z5296,Z1639,Z1639⟩,⟨(R u113 Z2720 113),(R (R Z5823 u103 103) u112 112),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4102 u112 112),Z7101,(R u65 Z221 65)⟩,⟨Z1146,Z4984,Z1146,Z1146⟩,⟨(R Z2001 u40 40),(R Z5501 u112 112),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2999,Z5996,Z2999,Z2999⟩⟩,⟨⟨Z495,Z4322,(R Z7506 u88 88),Z495⟩,⟨Z1347,Z5071,Z1347,Z1347⟩,⟨(R (R Z2267 u36 36) u60 60),(R (R Z5595 u60 60) u124 124),(R (R Z2267 u36 36) u60 60),(R (R Z2267 u36 36) u60 60)⟩,⟨(R (R Z3313 u112 112) u124 124),Z6242,(R (R Z3313 u112 112) u124 124),(R (R Z3313 u112 112) u124 124)⟩⟩,⟨⟨Z594,(R Z4523 u103 103),(R Z7683 u88 88),Z594⟩,⟨(R u29 Z1481 29),Z5172,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R Z2456 u40 40),(R Z5701 u112 112),(R Z2456 u40 40),(R Z2456 u40 40)⟩,⟨Z3568,(R Z6488 u88 88),Z3568,Z3568⟩⟩⟩,⟨⟨⟨Z35,Z3823,Z6774,Z35⟩,⟨(R u20 Z992 20),(R Z4913 u103 103),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1712,(R Z5422 u102 102),Z1712,Z1712⟩,⟨(R (R Z2783 u102 102) u120 120),Z5841,(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨(R u72 Z284 72),Z4146,Z7223,(R u72 Z284 72)⟩,⟨Z1187,Z5006,Z1187,Z1187⟩,⟨Z2151,(R Z5527 u112 112),Z2151,Z2151⟩,⟨(R Z3049 u124 124),Z6030,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z511,(R Z4354 u120 120),Z7559,Z511⟩,⟨Z1382,Z5108,Z1382,Z1382⟩,⟨(R u45 Z2312 45),(R Z5626 u103 103),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3339,Z6352,Z3339,Z3339⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4595 u102 102),Z7832,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1499 93),(R Z5188 u120 120),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2518 113),(R (R (R Z5729 u60 60) u103 103) u124 124),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3618,Z6536,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3875,Z6814,(R u65 Z71 65)⟩,⟨(R u20 Z1008 20),(R Z4932 u112 112),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R u100 Z1848 100),Z5448,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R (R Z2837 u103 103) u120 120),(R (R Z5860 u60 60) u124 124),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R u72 Z332 72),(R (R Z4180 u60 60) u124 124),Z7325,(R u72 Z332 72)⟩,⟨(R u20 Z1212 20),(R (R Z5032 u103 103) u120 120),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z2185,(R (R Z5555 u102 102) u120 120),Z2185,Z2185⟩,⟨Z3206,Z6118,Z3206,Z3206⟩⟩,⟨⟨Z547,(R Z4403 u112 112),Z7612,Z547⟩,⟨Z1408,(R Z5129 u102 102),Z1408,Z1408⟩,⟨(R u45 Z2330 45),(R Z5649 u120 120),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3451,Z6414,Z3451,Z3451⟩⟩,⟨⟨(R Z772 u80 80),(R (R (R Z4639 u60 60) u103 103) u124 124),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1531 93),Z5234,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2553 113),(R Z5746 u112 112),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3672,Z6578,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4055,Z6863,(R u65 Z126 65)⟩,⟨Z1111,Z4964,Z1111,Z1111⟩,⟨(R u45 Z1885 45),(R (R (R Z5478 u60 60) u102 102) u124 124),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u113 Z2928 113),Z5958,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4228,Z7390,(R u65 Z446 65)⟩,⟨Z1309,(R Z5049 u112 112),Z1309,Z1309⟩,⟨Z2225,Z5575,Z2225,Z2225⟩,⟨Z3261,Z6192,Z3261,Z3261⟩⟩,⟨⟨Z567,(R (R Z4460 u60 60) u124 124),(R Z7655 u88 88),Z567⟩,⟨Z1440,Z5147,Z1440,Z1440⟩,⟨(R u45 Z2384 45),(R Z5678 u102 102),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3506,(R Z6456 u88 88),Z3506,Z3506⟩⟩,⟨⟨(R u16 (R Z802 u8 8) 16),(R (R Z4683 u60 60) u124 124),(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R u29 Z1568 29),(R Z5264 u120 120),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2604 113),(R Z5801 u102 102),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3716,Z6656,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3763,Z6718,(R u65 Z22 65)⟩,⟨(R u20 Z941 20),(R (R Z4723 u60 60) u124 124),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R Z1655 u80 80),Z5302,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2737,(R Z5827 u103 103),Z2737,Z2737⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4111 u60 60) u124 124),(R Z7117 u88 88),(R u65 Z233 65)⟩,⟨Z1151,(R (R Z4988 u60 60) u124 124),Z1151,Z1151⟩,⟨(R u45 Z2084 45),(R (R Z5506 u60 60) u124 124),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z3023 u60 60),Z6006,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z499,Z4328,(R Z7510 u88 88),Z499⟩,⟨Z1354,(R Z5093 u102 102),Z1354,Z1354⟩,⟨(R u100 Z2277 100),Z5601,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨Z3317,Z6252,Z3317,Z3317⟩⟩,⟨⟨Z605,(R Z4535 u112 112),Z7715,Z605⟩,⟨(R u93 Z1486 93),Z5176,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2506 113),(R (R Z5717 u102 102) u103 103),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3575,Z6500,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3830,Z6795,(R u1 Z40 1)⟩,⟨(R u20 Z996 20),(R Z4917 u120 120),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R u100 Z1753 100),(R (R Z5428 u60 60) u124 124),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2787,(R Z5846 u112 112),Z2787,Z2787⟩⟩,⟨⟨(R Z298 u102 102),(R Z4159 u103 103),(R Z7235 u88 88),(R Z298 u102 102)⟩,⟨(R Z1195 u88 88),Z5010,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2158,(R Z5533 u102 102),Z2158,Z2158⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6052,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z519,(R (R Z4360 u60 60) u124 124),(R Z7567 u88 88),Z519⟩,⟨Z1386,(R (R Z5112 u60 60) u124 124),Z1386,Z1386⟩,⟨(R u109 Z2316 109),(R Z5630 u103 103),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3353,Z6362,Z3353,Z3353⟩⟩,⟨⟨Z696,(R (R Z4607 u102 102) u120 120),Z7841,Z696⟩,⟨(R u29 Z1503 29),Z5192,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2523 49),(R Z5733 u112 112),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3633,Z6546,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3879,(R Z6822 u88 88),(R u1 Z90 1)⟩,⟨(R u29 Z1056 29),Z4936,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u100 Z1852 100),(R Z5456 u103 103),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2844,(R (R Z5864 u112 112) u120 120),Z2844,Z2844⟩⟩,⟨⟨(R Z352 u103 103),Z4195,(R Z7338 u88 88),(R Z352 u103 103)⟩,⟨(R Z1225 u8 8),Z5036,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2189,(R Z5560 u103 103),Z2189,Z2189⟩,⟨Z3211,Z6130,Z3211,Z3211⟩⟩,⟨⟨Z555,(R (R Z4412 u60 60) u124 124),Z7620,Z555⟩,⟨Z1412,(R Z5133 u112 112),Z1412,Z1412⟩,⟨(R u45 Z2334 45),(R Z5654 u102 102),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3456,Z6426,Z3456,Z3456⟩⟩,⟨⟨(R u16 Z778 16),(R Z4647 u103 103),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u93 Z1535 93),(R Z5242 u112 112),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2557 113),(R (R Z5750 u60 60) u124 124),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3679,Z6588,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4067,Z6871,(R u65 Z130 65)⟩,⟨Z1119,(R Z4970 u102 102),Z1119,Z1119⟩,⟨Z1931,(R (R Z5483 u103 103) u112 112),Z1931,Z1931⟩,⟨Z2946,Z5974,Z2946,Z2946⟩⟩,⟨⟨Z459,(R Z4239 u120 120),Z7490,Z459⟩,⟨Z1328,(R Z5053 u120 120),Z1328,Z1328⟩,⟨Z2237,(R Z5579 u112 112),Z2237,Z2237⟩,⟨Z3267,Z6200,Z3267,Z3267⟩⟩,⟨⟨(R u16 Z572 16),(R Z4483 u103 103),(R Z7669 u88 88),(R u16 Z572 16)⟩,⟨(R (R Z1461 u84 84) u124 124),(R (R Z5160 u102 102) u112 112),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u45 Z2394 45),(R Z5686 u103 103),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3531,(R Z6468 u88 88),Z3531,Z3531⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4696 u112 112) u120 120),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1582 93),(R Z5279 u102 102),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2614 113),(R Z5806 u102 102),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3722,Z6664,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3773,(R Z6736 u88 88),(R u65 Z26 65)⟩,⟨Z979,(R (R Z4728 u60 60) u124 124),Z979,Z979⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5306 u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2749,(R (R Z5831 u103 103) u112 112),Z2749,Z2749⟩⟩,⟨⟨Z265,Z4120,Z7158,Z265⟩,⟨Z1158,Z4996,Z1158,Z1158⟩,⟨(R u109 Z2116 109),(R Z5516 u112 112),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3038,Z6014,Z3038,Z3038⟩⟩,⟨⟨Z503,(R Z4336 u102 102),Z7521,Z503⟩,⟨Z1358,(R Z5097 u112 112),Z1358,Z1358⟩,⟨(R u45 Z2298 45),(R (R Z5605 u60 60) u124 124),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3323,Z6270,Z3323,Z3323⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z4543 u60 60) u124 124),Z7732,(R Z614 u80 80)⟩,⟨(R u93 Z1490 93),(R (R Z5180 u60 60) u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2510 113),(R (R Z5721 u102 102) u120 120),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3591,Z6514,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3854,Z6803,(R u65 Z63 65)⟩,⟨(R u20 Z1000 20),Z4922,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1782,Z5437,Z1782,Z1782⟩,⟨Z2797,(R (R Z5851 u60 60) u124 124),Z2797,Z2797⟩⟩,⟨⟨Z320,(R Z4170 u112 112),Z7286,Z320⟩,⟨(R Z1199 u88 88),(R Z5023 u102 102),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2162,(R Z5537 u112 112),Z2162,Z2162⟩,⟨Z3158,Z6062,Z3158,Z3158⟩⟩,⟨⟨Z536,Z4368,(R Z7574 u88 88),Z536⟩,⟨Z1391,(R Z5119 u103 103),Z1391,Z1391⟩,⟨(R u109 Z2320 109),Z5637,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3376,Z6386,Z3376,Z3376⟩⟩,⟨⟨(R Z719 u80 80),(R Z4616 u102 102),Z7847,(R Z719 u80 80)⟩,⟨(R u29 Z1507 29),(R Z5217 u112 112),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2528 49),(R Z5738 u112 112),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3641,Z6554,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3883,(R Z6826 u88 88),(R u1 Z101 1)⟩,⟨(R u93 Z1077 93),Z4955,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u104 (R u100 Z1857 100) 104),(R Z5460 u120 120),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨Z2853,(R Z5868 u112 112),Z2853,Z2853⟩⟩,⟨⟨(R u104 (R u72 Z392 72) 104),Z4210,Z7365,(R u104 (R u72 Z392 72) 104)⟩,⟨(R u29 Z1267 29),Z5040,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2199,Z5566,Z2199,Z2199⟩,⟨Z3234,Z6152,Z3234,Z3234⟩⟩,⟨⟨Z559,Z4426,Z7628,Z559⟩,⟨Z1416,(R Z5139 u102 102),Z1416,Z1416⟩,⟨(R u45 Z2338 45),(R Z5658 u112 112),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3467,Z6434,Z3467,Z3467⟩⟩,⟨⟨(R u16 Z784 16),(R Z4655 u112 112),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u29 Z1554 29),Z5247,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2577 49),(R (R (R Z5791 u102 102) u103 103) u112 112),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3684,Z6632,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z4080,(R Z6959 u88 88),(R u72 Z172 72)⟩,⟨Z1128,(R Z4974 u112 112),Z1128,Z1128⟩,⟨(R Z1946 u40 40),(R Z5489 u112 112),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2979,(R Z5984 u88 88),Z2979,Z2979⟩⟩,⟨⟨Z475,(R (R Z4244 u60 60) u124 124),Z7497,Z475⟩,⟨Z1336,Z5060,Z1336,Z1336⟩,⟨Z2241,(R Z5583 u120 120),Z2241,Z2241⟩,⟨Z3274,Z6212,Z3274,Z3274⟩⟩,⟨⟨(R u16 Z578 16),(R (R Z4502 u60 60) u124 124),(R Z7673 u88 88),(R u16 Z578 16)⟩,⟨(R (R Z1465 u84 84) u124 124),(R Z5164 u102 102),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u45 Z2398 45),Z5692,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3538,(R Z6476 u88 88),Z3538,Z3538⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4700 u60 60) u112 112) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1592 93),(R Z5283 u102 102),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2628,(R (R Z5810 u102 102) u112 112),Z2628,Z2628⟩,⟨Z3733,Z6674,Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3741,Z6688,(R u1 Z6 1)⟩,⟨Z927,(R (R (R Z4711 u60 60) u120 120) u124 124),Z927,Z927⟩,⟨(R u16 Z1625 16),Z5292,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u113 Z2713 113),(R (R Z5819 u103 103) u120 120),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u100 Z182 100),Z4094,Z7063,(R u100 Z182 100)⟩,⟨(R Z1143 u88 88),Z4979,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1996,Z5498,Z1996,Z1996⟩,⟨(R Z2995 u124 124),Z5992,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z489,Z4315,(R Z7502 u88 88),Z489⟩,⟨Z1344,(R Z5068 u112 112),Z1344,Z1344⟩,⟨Z2255,(R Z5589 u102 102),Z2255,Z2255⟩,⟨Z3294,Z6224,Z3294,Z3294⟩⟩,⟨⟨(R u16 Z584 16),(R Z4518 u102 102),(R Z7679 u88 88),(R u16 Z584 16)⟩,⟨(R u29 Z1474 29),(R (R (R Z5169 u60 60) u103 103) u124 124),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u16 Z2442 16),Z5697,(R u16 Z2442 16),(R u16 Z2442 16)⟩,⟨Z3563,(R Z6482 u88 88),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3816,(R Z6767 u88 88),(R u65 Z31 65)⟩,⟨Z988,Z4909,Z988,Z988⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5311 u60 60) u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2778,(R Z5837 u103 103),Z2778,Z2778⟩⟩,⟨⟨(R u72 Z275 72),Z4132,(R Z7203 u88 88),(R u72 Z275 72)⟩,⟨Z1171,(R Z5003 u102 102),Z1171,Z1171⟩,⟨Z2139,(R Z5524 u103 103),Z2139,Z2139⟩,⟨(R Z3046 u124 124),Z6024,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z508,(R Z4350 u112 112),Z7554,Z508⟩,⟨Z1370,Z5103,Z1370,Z1370⟩,⟨(R u45 Z2306 45),(R (R (R Z5622 u60 60) u102 102) u124 124),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3333,Z6284,Z3333,Z3333⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4550,Z7825,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1495 93),(R Z5185 u112 112),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2515 113),(R Z5726 u103 103),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3614,Z6533,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3868,Z6811,(R u65 Z68 65)⟩,⟨(R u20 Z1005 20),(R Z4929 u103 103),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R Z1817 u103 103),Z5442,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R Z2834 u103 103) u120 120),(R (R (R Z5857 u60 60) u120 120) u124 124),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R u72 Z328 72),(R (R Z4177 u60 60) u124 124),Z7315,(R u72 Z328 72)⟩,⟨(R u20 Z1206 20),(R Z5029 u103 103),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z2182,(R (R Z5551 u102 102) u103 103),Z2182,Z2182⟩,⟨Z3183,Z6084,Z3183,Z3183⟩⟩,⟨⟨Z544,Z4395,Z7583,Z544⟩,⟨Z1402,Z5125,Z1402,Z1402⟩,⟨(R u109 Z2326 109),(R Z5646 u112 112),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3417,Z6408,Z3417,Z3417⟩⟩,⟨⟨(R u16 Z729 16),(R (R Z4631 u103 103) u112 112),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u93 Z1528 93),(R Z5230 u112 112),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2550 113),(R (R Z5743 u112 112) u120 120),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3649,Z6565,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4050,Z6838,(R u65 Z116 65)⟩,⟨Z1101,(R Z4961 u112 112),Z1101,Z1101⟩,⟨(R u100 Z1864 100),(R Z5475 u102 102),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u49 Z2895 49),Z5875,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4223 u103 103),Z7383,(R u65 Z434 65)⟩,⟨(R u93 Z1293 93),Z5045,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2212,(R Z5572 u112 112),Z2212,Z2212⟩,⟨Z3258,Z6184,Z3258,Z3258⟩⟩,⟨⟨Z564,(R Z4451 u112 112),(R Z7640 u88 88),Z564⟩,⟨Z1425,(R Z5144 u120 120),Z1425,Z1425⟩,⟨(R (R Z2381 u102 102) u112 112),(R (R Z5675 u102 102) u112 112),(R (R Z2381 u102 102) u112 112),(R (R Z2381 u102 102) u112 112)⟩,⟨Z3496,(R Z6450 u88 88),Z3496,Z3496⟩⟩,⟨⟨(R u16 Z796 16),Z4668,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u29 Z1565 29),(R Z5260 u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2591 49),(R (R Z5798 u102 102) u120 120),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3710,Z6648,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3760,Z6705,(R u65 Z19 65)⟩,⟨(R Z933 u84 84),(R Z4718 u120 120),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1645,(R Z5298 u112 112),Z1645,Z1645⟩,⟨Z2731,(R (R Z5824 u103 103) u120 120),Z2731,Z2731⟩⟩,⟨⟨(R u65 Z226 65),(R Z4104 u112 112),(R Z7111 u88 88),(R u65 Z226 65)⟩,⟨(R Z1147 u88 88),Z4985,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z2002 u40 40),(R Z5502 u112 112),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z3011,Z6001,Z3011,Z3011⟩⟩,⟨⟨Z496,Z4323,(R Z7507 u88 88),Z496⟩,⟨Z1348,Z5088,Z1348,Z1348⟩,⟨(R (R Z2268 u36 36) u60 60),Z5596,(R (R Z2268 u36 36) u60 60),(R (R Z2268 u36 36) u60 60)⟩,⟨(R (R Z3314 u112 112) u120 120),Z6244,(R (R Z3314 u112 112) u120 120),(R (R Z3314 u112 112) u120 120)⟩⟩,⟨⟨Z595,Z4527,(R Z7684 u88 88),Z595⟩,⟨(R u29 Z1483 29),(R Z5173 u112 112),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u49 Z2496 49),(R (R (R Z5702 u60 60) u120 120) u124 124),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3569,(R Z6492 u88 88),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3826,Z6775,(R u1 Z36 1)⟩,⟨(R u20 Z993 20),Z4914,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R Z1733 u36 36),(R Z5423 u103 103),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R (R Z2784 u102 102) u120 120),Z5842,(R (R Z2784 u102 102) u120 120),(R (R Z2784 u102 102) u120 120)⟩⟩,⟨⟨(R u72 Z285 72),Z4147,Z7224,(R u72 Z285 72)⟩,⟨Z1190,(R Z5007 u112 112),Z1190,Z1190⟩,⟨Z2152,(R Z5528 u120 120),Z2152,Z2152⟩,⟨(R Z3050 u124 124),Z6038,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z512,(R Z4355 u120 120),Z7560,Z512⟩,⟨Z1383,Z5109,Z1383,Z1383⟩,⟨(R u109 Z2313 109),(R (R Z5627 u103 103) u112 112),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3341,(R Z6354 u88 88),Z3341,Z3341⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4596 u102 102),Z7834,(R u109 (R u93 Z664 93) 109)⟩,⟨Z1500,(R Z5189 u120 120),Z1500,Z1500⟩,⟨(R u113 Z2519 113),(R Z5730 u103 103),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3619,Z6541,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z87,Z3876,Z6815,Z87⟩,⟨(R u20 Z1009 20),(R Z4933 u120 120),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R u104 (R u100 Z1849 100) 104),(R Z5449 u112 112),(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨(R (R Z2838 u103 103) u120 120),(R (R Z5861 u60 60) u124 124),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R u72 Z334 72),Z4186,(R Z7332 u88 88),(R u72 Z334 72)⟩,⟨(R u20 Z1214 20),(R (R (R Z5033 u60 60) u103 103) u124 124),(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨Z2186,(R (R (R Z5556 u60 60) u102 102) u124 124),Z2186,Z2186⟩,⟨Z3207,Z6120,Z3207,Z3207⟩⟩,⟨⟨Z548,(R Z4406 u120 120),Z7614,Z548⟩,⟨Z1409,(R Z5130 u103 103),Z1409,Z1409⟩,⟨(R u45 Z2331 45),(R (R Z5650 u60 60) u124 124),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3452,Z6416,Z3452,Z3452⟩⟩,⟨⟨(R Z773 u80 80),(R (R (R Z4640 u60 60) u103 103) u124 124),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1532 93),Z5236,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2554 113),(R (R (R Z5747 u60 60) u120 120) u124 124),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3674,Z6580,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4056,Z6864,(R u65 Z127 65)⟩,⟨Z1114,Z4965,Z1114,Z1114⟩,⟨(R u45 Z1886 45),(R Z5480 u102 102),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u113 Z2934 113),Z5962,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4234 u112 112),Z7392,(R u65 Z447 65)⟩,⟨Z1315,(R Z5050 u112 112),Z1315,Z1315⟩,⟨Z2231,Z5576,Z2231,Z2231⟩,⟨Z3263,Z6193,Z3263,Z3263⟩⟩,⟨⟨Z569,Z4464,(R Z7659 u88 88),Z569⟩,⟨Z1442,(R (R Z5157 u102 102) u103 103),Z1442,Z1442⟩,⟨(R u45 Z2385 45),(R Z5680 u103 103),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3527,(R Z6458 u88 88),Z3527,Z3527⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4684 u60 60) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1569 29),(R (R Z5265 u60 60) u124 124),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2605 113),(R (R Z5803 u102 102) u120 120),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3718,Z6658,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3764,Z6725,(R u65 Z23 65)⟩,⟨(R u20 Z942 20),(R (R Z4724 u60 60) u124 124),(R u20 Z942 20),(R u20 Z942 20)⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z5303 u112 112) u120 120),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2742,(R (R (R Z5828 u103 103) u112 112) u120 120),Z2742,Z2742⟩⟩,⟨⟨Z244,(R (R Z4112 u60 60) u124 124),Z7153,Z244⟩,⟨Z1153,Z4989,Z1153,Z1153⟩,⟨(R u45 Z2095 45),(R (R Z5507 u60 60) u124 124),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R Z3024 u60 60),Z6008,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z500,(R Z4333 u102 102),(R Z7511 u88 88),Z500⟩,⟨Z1355,(R Z5094 u103 103),Z1355,Z1355⟩,⟨(R u100 Z2283 100),Z5602,(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨Z3318,Z6256,Z3318,Z3318⟩⟩,⟨⟨Z607,(R Z4536 u112 112),Z7725,Z607⟩,⟨(R u93 Z1487 93),Z5177,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2507 113),(R Z5718 u102 102),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3577,Z6508,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3832,Z6799,(R u1 Z41 1)⟩,⟨(R u20 Z997 20),(R (R Z4918 u60 60) u124 124),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R u100 Z1754 100),Z5430,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2791,(R (R (R Z5847 u60 60) u120 120) u124 124),Z2791,Z2791⟩⟩,⟨⟨Z300,(R Z4160 u103 103),Z7275,Z300⟩,⟨(R Z1196 u88 88),Z5011,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2159,(R Z5534 u103 103),Z2159,Z2159⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6054 u88 88),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z522,Z4362,(R Z7571 u88 88),Z522⟩,⟨Z1388,Z5114,Z1388,Z1388⟩,⟨(R u109 Z2317 109),(R Z5631 u103 103),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3359,Z6378,Z3359,Z3359⟩⟩,⟨⟨Z714,(R (R Z4608 u102 102) u120 120),Z7844,Z714⟩,⟨(R u29 Z1504 29),Z5209,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2524 49),(R Z5734 u120 120),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3635,Z6548,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3880,(R Z6823 u88 88),(R u1 Z91 1)⟩,⟨(R u29 Z1057 29),Z4952,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u100 Z1853 100),Z5457,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2845,(R (R Z5865 u112 112) u120 120),Z2845,Z2845⟩⟩,⟨⟨(R u72 Z380 72),Z4196,(R Z7339 u88 88),(R u72 Z380 72)⟩,⟨Z1254,(R Z5037 u112 112),Z1254,Z1254⟩,⟨Z2191,(R (R Z5561 u103 103) u112 112),Z2191,Z2191⟩,⟨Z3216,Z6131,Z3216,Z3216⟩⟩,⟨⟨Z556,Z4415,Z7622,Z556⟩,⟨Z1413,(R (R Z5135 u60 60) u124 124),Z1413,Z1413⟩,⟨(R u45 Z2335 45),(R Z5655 u103 103),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3458,Z6428,Z3458,Z3458⟩⟩,⟨⟨(R u16 Z780 16),(R Z4648 u103 103),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u93 Z1536 93),(R Z5243 u120 120),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2558 113),(R (R Z5751 u60 60) u124 124),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3680,Z6592,Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z139,Z4068,Z6876,Z139⟩,⟨Z1120,(R Z4971 u103 103),Z1120,Z1120⟩,⟨Z1942,(R (R (R Z5485 u60 60) u103 103) u124 124),Z1942,Z1942⟩,⟨Z2965,Z5978,Z2965,Z2965⟩⟩,⟨⟨Z462,(R Z4240 u120 120),Z7494,Z462⟩,⟨Z1329,(R (R Z5054 u60 60) u124 124),Z1329,Z1329⟩,⟨Z2238,(R Z5580 u112 112),Z2238,Z2238⟩,⟨Z3268,Z6206,Z3268,Z3268⟩⟩,⟨⟨Z574,Z4487,(R Z7670 u88 88),Z574⟩,⟨(R Z1462 u124 124),(R (R Z5161 u102 102) u120 120),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2395 45),Z5687,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3533,(R Z6470 u88 88),Z3533,Z3533⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z4697 u60 60) u112 112) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1583 93),(R (R Z5280 u102 102) u112 112),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2615 113),(R (R (R Z5807 u102 102) u112 112) u120 120),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3725,Z6666,Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3793,Z6742,(R u65 Z27 65)⟩,⟨(R Z983 u84 84),Z4731,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5307 u60 60) u120 120) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2750,(R (R (R (R Z5832 u60 60) u103 103) u120 120) u124 124),Z2750,Z2750⟩⟩,⟨⟨Z267,Z4122,Z7164,Z267⟩,⟨Z1160,(R Z4997 u112 112),Z1160,Z1160⟩,⟨(R u109 Z2122 109),(R Z5517 u120 120),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3042,Z6016,Z3042,Z3042⟩⟩,⟨⟨Z504,(R Z4339 u103 103),Z7546,Z504⟩,⟨Z1359,(R Z5098 u120 120),Z1359,Z1359⟩,⟨(R u45 Z2299 45),Z5606,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3325,Z6272,Z3325,Z3325⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4544 u60 60) u124 124),Z7761,(R Z616 u80 80)⟩,⟨(R u93 Z1491 93),Z5181,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2511 113),(R (R (R Z5722 u60 60) u102 102) u124 124),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3594,Z6518,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3855,Z6805,(R u65 Z64 65)⟩,⟨(R u20 Z1001 20),Z4923,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1783,(R Z5438 u112 112),Z1783,Z1783⟩,⟨Z2807,Z5852,Z2807,Z2807⟩⟩,⟨⟨(R Z321 u8 8),(R Z4171 u112 112),Z7307,(R Z321 u8 8)⟩,⟨Z1200,(R (R Z5025 u102 102) u120 120),Z1200,Z1200⟩,⟨Z2166,(R Z5538 u120 120),Z2166,Z2166⟩,⟨Z3179,Z6068,Z3179,Z3179⟩⟩,⟨⟨Z539,Z4371,(R Z7575 u88 88),Z539⟩,⟨Z1393,Z5121,Z1393,Z1393⟩,⟨(R u109 Z2321 109),(R (R Z5640 u60 60) u124 124),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3378,Z6394,Z3378,Z3378⟩⟩,⟨⟨(R Z720 u80 80),(R Z4619 u102 102),Z7850,(R Z720 u80 80)⟩,⟨(R u29 Z1508 29),(R Z5218 u120 120),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2529 49),(R Z5739 u120 120),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3642,Z6556,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3884,(R Z6828 u88 88),(R u1 Z102 1)⟩,⟨(R u93 Z1082 93),(R Z4957 u102 102),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u100 Z1859 100),(R (R Z5461 u60 60) u124 124),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R Z2864 u40 40),(R (R (R Z5869 u60 60) u120 120) u124 124),(R Z2864 u40 40),(R Z2864 u40 40)⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z4211,Z7367,(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨(R u93 Z1281 93),Z5041,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2203,(R Z5567 u112 112),Z2203,Z2203⟩,⟨Z3235,Z6154,Z3235,Z3235⟩⟩,⟨⟨Z560,Z4427,Z7629,Z560⟩,⟨(R u20 Z1418 20),(R Z5140 u103 103),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u45 Z2339 45),(R (R Z5660 u60 60) u124 124),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3469,Z6436,Z3469,Z3469⟩⟩,⟨⟨(R u16 Z787 16),(R Z4659 u120 120),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u29 Z1555 29),(R Z5249 u102 102),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2578 49),(R (R (R Z5792 u102 102) u103 103) u120 120),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3686,Z6634,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u100 (R u72 Z174 72) 100),(R Z4087 u102 102),Z6965,(R u100 (R u72 Z174 72) 100)⟩,⟨Z1131,(R Z4975 u120 120),Z1131,Z1131⟩,⟨(R Z1948 u40 40),(R (R Z5491 u60 60) u124 124),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2990,Z5986,Z2990,Z2990⟩⟩,⟨⟨Z478,Z4247,Z7498,Z478⟩,⟨Z1337,Z5061,Z1337,Z1337⟩,⟨Z2242,(R (R Z5584 u60 60) u124 124),Z2242,Z2242⟩,⟨Z3278,Z6214,Z3278,Z3278⟩⟩,⟨⟨Z580,(R (R Z4503 u60 60) u124 124),(R Z7674 u88 88),Z580⟩,⟨(R u29 Z1470 29),(R Z5165 u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2420 109),(R Z5693 u112 112),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3540,(R Z6477 u88 88),Z3540,Z3540⟩⟩,⟨⟨Z883,(R Z4703 u112 112),Z883,Z883⟩,⟨(R u93 Z1593 93),(R (R Z5287 u103 103) u112 112),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R Z2649 u36 36) u60 60),(R (R (R (R Z5811 u60 60) u102 102) u120 120) u124 124),(R (R Z2649 u36 36) u60 60),(R (R Z2649 u36 36) u60 60)⟩,⟨Z3735,Z6678,Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3756,Z6692,(R u1 Z8 1)⟩,⟨(R Z930 u84 84),(R (R (R Z4712 u60 60) u120 120) u124 124),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u16 Z1626 16),(R Z5294 u120 120),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u113 Z2714 113),(R (R (R Z5820 u60 60) u103 103) u124 124),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u100 (R u72 Z185 72) 100),Z4095,(R Z7095 u88 88),(R u100 (R u72 Z185 72) 100)⟩,⟨(R Z1144 u88 88),Z4980,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z1998 u40 40),(R (R Z5499 u112 112) u120 120),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R Z2996 u124 124),Z5993,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z491,Z4316,(R Z7503 u88 88),Z491⟩,⟨Z1345,(R Z5069 u120 120),Z1345,Z1345⟩,⟨(R Z2264 u36 36),(R Z5590 u103 103),(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨(R (R (R Z3311 u112 112) u120 120) u124 124),Z6232,(R (R (R Z3311 u112 112) u120 120) u124 124),(R (R (R Z3311 u112 112) u120 120) u124 124)⟩⟩,⟨⟨Z589,(R Z4519 u102 102),(R Z7680 u88 88),Z589⟩,⟨(R u29 Z1475 29),(R Z5170 u103 103),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u16 Z2451 16),(R (R Z5698 u112 112) u120 120),(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3564,(R Z6484 u88 88),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3817,Z6768,(R u65 Z32 65)⟩,⟨(R u20 Z990 20),Z4910,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5312,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2781 u102 102) u120 120),(R Z5839 u120 120),(R (R Z2781 u102 102) u120 120),(R (R Z2781 u102 102) u120 120)⟩⟩,⟨⟨(R u72 Z276 72),Z4134,(R Z7215 u88 88),(R u72 Z276 72)⟩,⟨Z1172,(R Z5004 u103 103),Z1172,Z1172⟩,⟨Z2144,Z5525,Z2144,Z2144⟩,⟨(R Z3047 u124 124),Z6026,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z509,(R Z4351 u112 112),Z7556,Z509⟩,⟨Z1380,Z5104,Z1380,Z1380⟩,⟨(R u45 Z2309 45),(R Z5623 u102 102),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3335,Z6288,Z3335,Z3335⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4551,Z7829,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1496 93),(R Z5186 u112 112),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2516 113),(R (R Z5727 u103 103) u112 112),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3615,Z6534,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3873,Z6812,(R u65 Z69 65)⟩,⟨(R u20 Z1006 20),Z4930,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R u104 (R u100 Z1845 100) 104),Z5443,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R Z2835 u120 120),(R Z5858 u120 120),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u72 Z329 72),(R (R Z4178 u60 60) u124 124),(R Z7320 u88 88),(R u72 Z329 72)⟩,⟨(R u20 Z1208 20),(R Z5030 u103 103),(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z2183,(R Z5553 u102 102),Z2183,Z2183⟩,⟨Z3195,Z6086,Z3195,Z3195⟩⟩,⟨⟨Z545,Z4396,Z7584,Z545⟩,⟨Z1406,Z5126,Z1406,Z1406⟩,⟨(R u109 Z2328 109),(R (R (R Z5647 u60 60) u120 120) u124 124),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3422,Z6410,Z3422,Z3422⟩⟩,⟨⟨Z750,(R (R Z4634 u103 103) u120 120),Z750,Z750⟩,⟨(R u93 Z1529 93),(R Z5231 u120 120),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2551 113),(R (R (R Z5744 u60 60) u112 112) u124 124),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3651,Z6568,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4052,Z6839,(R u65 Z117 65)⟩,⟨Z1107,(R Z4962 u120 120),Z1107,Z1107⟩,⟨(R u100 Z1868 100),(R (R Z5476 u102 102) u112 112),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u49 Z2901 49),Z5954,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4224 u103 103),Z7388,(R u65 Z440 65)⟩,⟨Z1304,Z5046,Z1304,Z1304⟩,⟨Z2213,(R Z5573 u120 120),Z2213,Z2213⟩,⟨Z3259,(R Z6186 u88 88),Z3259,Z3259⟩⟩,⟨⟨Z565,(R (R Z4458 u60 60) u124 124),(R Z7642 u88 88),Z565⟩,⟨(R u20 Z1427 20),(R (R Z5145 u60 60) u124 124),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨Z2382,(R (R Z5676 u102 102) u120 120),Z2382,Z2382⟩,⟨Z3498,(R Z6452 u88 88),Z3498,Z3498⟩⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z4671,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R u29 Z1566 29),Z5262,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2602 113),(R (R (R Z5799 u60 60) u102 102) u124 124),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3712,Z6652,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3761,Z6708,(R u65 Z20 65)⟩,⟨Z934,(R Z4720 u120 120),Z934,Z934⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z5300 u60 60) u124 124),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2734,(R (R (R Z5825 u60 60) u103 103) u124 124),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z227 65),(R Z4108 u120 120),(R Z7112 u88 88),(R u65 Z227 65)⟩,⟨Z1148,(R Z4986 u112 112),Z1148,Z1148⟩,⟨Z2003,(R (R (R Z5503 u60 60) u120 120) u124 124),Z2003,Z2003⟩,⟨Z3018,Z6002,Z3018,Z3018⟩⟩,⟨⟨Z497,Z4326,(R Z7508 u88 88),Z497⟩,⟨Z1349,Z5090,Z1349,Z1349⟩,⟨(R u100 Z2270 100),(R Z5599 u102 102),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R (R (R Z3315 u112 112) u120 120) u124 124),(R Z6246 u88 88),(R (R (R Z3315 u112 112) u120 120) u124 124),(R (R (R Z3315 u112 112) u120 120) u124 124)⟩⟩,⟨⟨Z599,Z4528,(R Z7686 u88 88),Z599⟩,⟨(R u93 Z1484 93),(R Z5174 u120 120),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2503 49),(R (R Z5705 u60 60) u124 124),(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨Z3570,Z6494,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3827,Z6793,(R u1 Z37 1)⟩,⟨(R u20 Z994 20),Z4915,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R Z1735 u36 36),Z5425,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2785 u102 102),(R (R Z5843 u112 112) u120 120),(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨(R u72 Z287 72),Z4148,(R Z7231 u88 88),(R u72 Z287 72)⟩,⟨Z1192,(R Z5008 u120 120),Z1192,Z1192⟩,⟨Z2156,(R (R Z5529 u60 60) u124 124),Z2156,Z2156⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6046,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z513,(R Z4356 u120 120),Z7562,Z513⟩,⟨Z1384,(R Z5110 u112 112),Z1384,Z1384⟩,⟨(R u109 Z2314 109),(R (R Z5628 u103 103) u120 120),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3351,(R Z6356 u88 88),Z3351,Z3351⟩⟩,⟨⟨Z671,(R Z4599 u102 102),Z7835,Z671⟩,⟨(R u29 Z1501 29),(R (R Z5190 u60 60) u124 124),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2521 113),(R Z5731 u103 103),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3620,Z6543,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z88,Z3877,Z6817,Z88⟩,⟨Z1042,(R (R Z4934 u60 60) u124 124),Z1042,Z1042⟩,⟨(R u104 (R u100 Z1850 100) 104),(R (R Z5451 u60 60) u124 124),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨Z2841,Z5862,Z2841,Z2841⟩⟩,⟨⟨Z340,Z4187,(R Z7336 u88 88),Z340⟩,⟨Z1216,(R Z5034 u103 103),Z1216,Z1216⟩,⟨Z2187,(R Z5557 u102 102),Z2187,Z2187⟩,⟨Z3208,(R Z6122 u88 88),Z3208,Z3208⟩⟩,⟨⟨Z550,(R (R Z4410 u60 60) u124 124),Z7618,Z550⟩,⟨Z1410,Z5131,Z1410,Z1410⟩,⟨(R u45 Z2332 45),(R (R Z5651 u60 60) u124 124),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3454,Z6422,Z3454,Z3454⟩⟩,⟨⟨(R Z774 u80 80),(R Z4643 u103 103),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1533 93),(R Z5238 u102 102),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2555 113),(R Z5748 u120 120),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3675,Z6582,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4063,Z6865,(R u65 Z128 65)⟩,⟨Z1117,Z4967,Z1117,Z1117⟩,⟨(R u109 Z1917 109),(R Z5481 u103 103),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2939 113),Z5964,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4235 u112 112),Z7394,(R u65 Z452 65)⟩,⟨Z1316,(R (R (R Z5051 u60 60) u120 120) u124 124),Z1316,Z1316⟩,⟨Z2235,(R (R Z5577 u112 112) u120 120),Z2235,Z2235⟩,⟨Z3264,Z6194,Z3264,Z3264⟩⟩,⟨⟨(R u16 Z570 16),Z4467,(R Z7667 u88 88),(R u16 Z570 16)⟩,⟨Z1445,(R Z5158 u102 102),Z1445,Z1445⟩,⟨(R u45 Z2386 45),(R (R Z5682 u103 103) u112 112),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3528,(R Z6460 u88 88),Z3528,Z3528⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4687,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1580 93),Z5266,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2612 113),(R (R (R Z5804 u60 60) u102 102) u124 124),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3719,Z6660,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3765,Z6726,(R u65 Z24 65)⟩,⟨(R u20 Z943 20),(R (R Z4726 u60 60) u124 124),(R u20 Z943 20),(R u20 Z943 20)⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R (R Z5304 u60 60) u112 112) u124 124),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2746,(R (R (R (R Z5829 u60 60) u103 103) u112 112) u124 124),Z2746,Z2746⟩⟩,⟨⟨Z247,Z4115,Z7154,Z247⟩,⟨Z1154,Z4990,Z1154,Z1154⟩,⟨(R u45 Z2096 45),Z5508,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z3025,Z6010,Z3025,Z3025⟩⟩,⟨⟨Z501,(R Z4334 u102 102),Z7516,Z501⟩,⟨Z1356,Z5095,Z1356,Z1356⟩,⟨(R (R Z2291 u112 112) u124 124),(R Z5603 u112 112),(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,⟨Z3319,Z6258,Z3319,Z3319⟩⟩,⟨⟨(R Z612 u80 80),(R Z4538 u120 120),Z7726,(R Z612 u80 80)⟩,⟨(R u93 Z1488 93),(R Z5178 u112 112),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2508 113),(R Z5719 u102 102),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3578,Z6510,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3843,Z6800,(R u1 Z42 1)⟩,⟨(R u20 Z998 20),Z4919,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R Z1763 u102 102),(R Z5434 u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2795,(R Z5849 u120 120),Z2795,Z2795⟩⟩,⟨⟨Z314,Z4164,Z7280,Z314⟩,⟨(R Z1197 u88 88),(R (R Z5021 u102 102) u103 103),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2160,Z5535,Z2160,Z2160⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6056 u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z531,Z4364,(R Z7572 u88 88),Z531⟩,⟨Z1389,Z5115,Z1389,Z1389⟩,⟨(R u109 Z2318 109),(R Z5633 u112 112),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3372,Z6380,Z3372,Z3372⟩⟩,⟨⟨Z715,(R (R (R Z4611 u60 60) u102 102) u124 124),Z7845,Z715⟩,⟨(R u29 Z1505 29),Z5211,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2525 49),(R (R Z5735 u60 60) u124 124),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3637,Z6550,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3881,(R Z6824 u88 88),(R u1 Z92 1)⟩,⟨(R u93 Z1070 93),Z4953,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u104 (R u100 Z1855 100) 104),Z5458,(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨Z2847,(R (R (R Z5866 u60 60) u112 112) u124 124),Z2847,Z2847⟩⟩,⟨⟨(R u104 (R u72 Z383 72) 104),Z4200,(R Z7342 u88 88),(R u104 (R u72 Z383 72) 104)⟩,⟨(R u29 Z1255 29),(R Z5038 u120 120),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2197,(R (R (R Z5563 u60 60) u103 103) u124 124),Z2197,Z2197⟩,⟨Z3232,Z6146,Z3232,Z3232⟩⟩,⟨⟨Z557,Z4418,Z7625,Z557⟩,⟨Z1414,Z5136,Z1414,Z1414⟩,⟨(R u45 Z2336 45),Z5656,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3460,Z6430,Z3460,Z3460⟩⟩,⟨⟨(R u16 Z781 16),Z4651,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1552,(R (R Z5244 u60 60) u124 124),Z1552,Z1552⟩,⟨Z2575,Z5752,Z2575,Z2575⟩,⟨Z3682,Z6596,Z3682,Z3682⟩⟩⟩,⟨⟨⟨Z141,Z4078,Z6877,Z141⟩,⟨Z1121,Z4972,Z1121,Z1121⟩,⟨Z1943,(R Z5487 u103 103),Z1943,Z1943⟩,⟨(R Z2967 u60 60),Z5980,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨Z471,(R (R Z4242 u60 60) u124 124),Z7495,Z471⟩,⟨Z1330,(R (R Z5055 u60 60) u124 124),Z1330,Z1330⟩,⟨Z2239,(R (R (R Z5581 u60 60) u120 120) u124 124),Z2239,Z2239⟩,⟨Z3272,Z6208,Z3272,Z3272⟩⟩,⟨⟨Z575,(R Z4495 u112 112),(R Z7671 u88 88),Z575⟩,⟨(R (R Z1463 u84 84) u124 124),(R (R (R Z5162 u60 60) u102 102) u124 124),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u45 Z2396 45),(R Z5689 u120 120),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3534,(R Z6472 u88 88),Z3534,Z3534⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z4698 u60 60) u112 112) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1590 93),(R (R Z5281 u102 102) u120 120),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2616 113),(R (R (R (R Z5808 u60 60) u102 102) u112 112) u124 124),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3726,Z6668,Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3794,(R Z6752 u88 88),(R u65 Z28 65)⟩,⟨(R Z984 u84 84),Z4904,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5308 u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2754,(R (R Z5833 u103 103) u120 120),Z2754,Z2754⟩⟩,⟨⟨(R Z268 u8 8),Z4123,Z7165,(R Z268 u8 8)⟩,⟨Z1167,(R Z4998 u120 120),Z1167,Z1167⟩,⟨Z2133,(R (R Z5518 u60 60) u124 124),Z2133,Z2133⟩,⟨Z3043,Z6018,Z3043,Z3043⟩⟩,⟨⟨Z505,(R Z4340 u103 103),Z7547,Z505⟩,⟨Z1360,(R (R Z5099 u60 60) u124 124),Z1360,Z1360⟩,⟨(R u45 Z2301 45),(R (R Z5617 u102 102) u103 103),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3326,Z6274,Z3326,Z3326⟩⟩,⟨⟨(R Z617 u80 80),Z4546,Z7777,(R Z617 u80 80)⟩,⟨(R u93 Z1492 93),Z5182,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2512 113),(R Z5723 u102 102),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3595,Z6524,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3856,(R Z6806 u88 88),(R u65 Z65 65)⟩,⟨(R u20 Z1002 20),Z4924,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R Z1788 u36 36),(R Z5439 u120 120),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2809,(R (R Z5853 u112 112) u120 120),Z2809,Z2809⟩⟩,⟨⟨(R Z323 u8 8),(R Z4172 u112 112),(R Z7308 u88 88),(R Z323 u8 8)⟩,⟨(R u20 Z1202 20),(R (R (R Z5026 u60 60) u102 102) u124 124),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z2175,(R (R Z5539 u60 60) u124 124),Z2175,Z2175⟩,⟨Z3180,Z6074,Z3180,Z3180⟩⟩,⟨⟨Z541,Z4374,(R Z7576 u88 88),Z541⟩,⟨Z1394,(R Z5122 u112 112),Z1394,Z1394⟩,⟨(R u109 Z2322 109),Z5642,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3382,(R Z6402 u88 88),Z3382,Z3382⟩⟩,⟨⟨(R Z721 u80 80),(R Z4620 u102 102),Z7851,(R Z721 u80 80)⟩,⟨(R u29 Z1509 29),(R (R Z5219 u60 60) u124 124),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2530 49),(R (R Z5740 u60 60) u124 124),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3644,Z6557,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3885,Z6833,(R u1 Z103 1)⟩,⟨(R u93 Z1083 93),(R Z4958 u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u104 (R u100 Z1861 100) 104),Z5462,(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,⟨(R Z2865 u40 40),(R (R (R Z5870 u60 60) u120 120) u124 124),(R Z2865 u40 40),(R Z2865 u40 40)⟩⟩,⟨⟨Z406,Z4212,Z7378,Z406⟩,⟨(R u93 Z1286 93),(R Z5042 u112 112),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2209,(R Z5568 u120 120),Z2209,Z2209⟩,⟨Z3237,Z6156,Z3237,Z3237⟩⟩,⟨⟨Z561,Z4428,(R Z7636 u88 88),Z561⟩,⟨Z1419,Z5141,Z1419,Z1419⟩,⟨(R u109 Z2361 109),Z5661,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3471,Z6440,Z3471,Z3471⟩⟩,⟨⟨(R u16 Z789 16),(R (R Z4663 u60 60) u124 124),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u29 Z1556 29),(R Z5253 u112 112),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2579 49),(R (R (R (R Z5793 u60 60) u102 102) u103 103) u124 124),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3688,Z6636,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u100 Z176 100),(R Z4088 u102 102),Z7017,(R u100 Z176 100)⟩,⟨Z1139,(R (R Z4976 u60 60) u124 124),Z1139,Z1139⟩,⟨Z1949,Z5493,Z1949,Z1949⟩,⟨Z2991,Z5988,Z2991,Z2991⟩⟩,⟨⟨Z483,Z4248,Z7499,Z483⟩,⟨Z1341,Z5062,Z1341,Z1341⟩,⟨Z2243,(R (R Z5585 u60 60) u124 124),Z2243,Z2243⟩,⟨Z3279,Z6216,Z3279,Z3279⟩⟩,⟨⟨Z581,(R (R Z4504 u60 60) u124 124),(R Z7675 u88 88),Z581⟩,⟨(R u29 Z1471 29),(R Z5166 u103 103),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2421 109),(R Z5694 u120 120),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3542,(R Z6478 u88 88),Z3542,Z3542⟩⟩,⟨⟨(R u20 Z894 20),(R Z4707 u112 112),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u93 Z1594 93),(R (R Z5288 u103 103) u120 120),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R Z5812 u102 102) u120 120),(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩,⟨Z3737,Z6680,Z3737,Z3737⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3758,Z6696,(R u1 Z9 1)⟩,⟨(R Z931 u84 84),(R Z4715 u120 120),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1628,(R (R Z5295 u60 60) u124 124),Z1628,Z1628⟩,⟨(R u113 Z2719 113),(R Z5822 u103 103),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4096,Z7100,(R u1 Z195 1)⟩,⟨(R Z1145 u88 88),(R Z4983 u103 103),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1999 u40 40),(R (R (R Z5500 u60 60) u112 112) u124 124),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R Z2998 u124 124),Z5994,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z492,Z4319,(R Z7505 u88 88),Z492⟩,⟨Z1346,(R (R Z5070 u60 60) u124 124),Z1346,Z1346⟩,⟨(R (R Z2266 u36 36) u60 60),(R Z5593 u112 112),(R (R Z2266 u36 36) u60 60),(R (R Z2266 u36 36) u60 60)⟩,⟨(R (R Z3312 u120 120) u124 124),Z6238,(R (R Z3312 u120 120) u124 124),(R (R Z3312 u120 120) u124 124)⟩⟩,⟨⟨Z593,(R Z4520 u102 102),(R Z7681 u88 88),Z593⟩,⟨(R u29 Z1477 29),(R Z5171 u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u16 Z2454 16),(R (R (R Z5699 u60 60) u112 112) u124 124),(R u16 Z2454 16),(R u16 Z2454 16)⟩,⟨Z3566,(R Z6486 u88 88),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3818,Z6770,(R u65 Z34 65)⟩,⟨(R u20 Z991 20),(R Z4912 u102 102),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5420,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2782 u120 120),(R (R Z5840 u60 60) u124 124),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z281,Z4136,Z7222,Z281⟩,⟨Z1173,Z5005,Z1173,Z1173⟩,⟨Z2150,Z5526,Z2150,Z2150⟩,⟨(R Z3048 u124 124),Z6028,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z510,(R Z4352 u112 112),Z7558,Z510⟩,⟨Z1381,(R Z5107 u103 103),Z1381,Z1381⟩,⟨(R u45 Z2310 45),(R Z5624 u102 102),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3337,Z6350,Z3337,Z3337⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4591 u102 102) u103 103),Z7831,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1497 93),(R (R (R Z5187 u60 60) u120 120) u124 124),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2517 113),(R (R Z5728 u103 103) u120 120),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3617,Z6535,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3874,Z6813,(R u65 Z70 65)⟩,⟨(R u20 Z1007 20),Z4931,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R u100 Z1846 100),(R Z5445 u102 102),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z5859 u120 120),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u72 Z331 72),(R (R Z4179 u60 60) u124 124),Z7323,(R u72 Z331 72)⟩,⟨Z1210,(R (R Z5031 u103 103) u112 112),Z1210,Z1210⟩,⟨Z2184,(R (R Z5554 u102 102) u112 112),Z2184,Z2184⟩,⟨Z3198,Z6106,Z3198,Z3198⟩⟩,⟨⟨Z546,(R Z4402 u112 112),Z7587,Z546⟩,⟨Z1407,Z5127,Z1407,Z1407⟩,⟨Z2329,(R Z5648 u120 120),Z2329,Z2329⟩,⟨Z3434,Z6412,Z3434,Z3434⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z4636 u103 103) u120 120),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1530 93),(R (R Z5232 u60 60) u124 124),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2552 113),(R Z5745 u112 112),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3671,Z6573,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4054,Z6849,(R u65 Z125 65)⟩,⟨Z1108,(R (R Z4963 u60 60) u124 124),Z1108,Z1108⟩,⟨(R u45 Z1873 45),(R (R Z5477 u102 102) u120 120),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2921 113),Z5956,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4227,Z7389,(R u65 Z441 65)⟩,⟨Z1307,(R (R (R Z5048 u60 60) u112 112) u124 124),Z1307,Z1307⟩,⟨Z2215,(R (R Z5574 u60 60) u124 124),Z2215,Z2215⟩,⟨Z3260,(R Z6188 u88 88),Z3260,Z3260⟩⟩,⟨⟨(R u16 Z566 16),(R (R Z4459 u60 60) u124 124),(R Z7651 u88 88),(R u16 Z566 16)⟩,⟨(R u20 Z1430 20),Z5146,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u45 Z2383 45),(R (R (R Z5677 u60 60) u102 102) u124 124),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3500,(R Z6454 u88 88),Z3500,Z3500⟩⟩,⟨⟨(R u16 (R Z799 u8 8) 16),(R Z4680 u120 120),(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R u29 Z1567 29),(R Z5263 u112 112),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2603 113),(R Z5800 u102 102),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3715,Z6654,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3762,Z6709,(R u65 Z21 65)⟩,⟨Z936,(R (R Z4722 u60 60) u124 124),Z936,Z936⟩,⟨(R Z1654 u88 88),Z5301,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2736,(R Z5826 u103 103),Z2736,Z2736⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4110 u60 60) u124 124),(R Z7114 u88 88),(R u65 Z232 65)⟩,⟨Z1149,(R Z4987 u120 120),Z1149,Z1149⟩,⟨Z2083,(R Z5505 u120 120),Z2083,Z2083⟩,⟨(R Z3022 u60 60),Z6004,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨Z498,Z4327,(R Z7509 u88 88),Z498⟩,⟨Z1353,Z5091,Z1353,Z1353⟩,⟨Z2272,(R Z5600 u103 103),Z2272,Z2272⟩,⟨(R (R (R Z3316 u112 112) u120 120) u124 124),(R Z6248 u88 88),(R (R (R Z3316 u112 112) u120 120) u124 124),(R (R (R Z3316 u112 112) u120 120) u124 124)⟩⟩,⟨⟨Z601,(R Z4534 u112 112),(R Z7687 u88 88),Z601⟩,⟨(R u93 Z1485 93),(R (R Z5175 u60 60) u124 124),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2505 49),(R (R Z5706 u60 60) u124 124),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3572,Z6496,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3829,(R Z6794 u88 88),(R u1 Z39 1)⟩,⟨(R u20 Z995 20),(R Z4916 u112 112),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R Z1736 u36 36),(R Z5426 u112 112),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R (R Z2786 u102 102) u120 120),(R (R (R Z5844 u60 60) u112 112) u124 124),(R (R Z2786 u102 102) u120 120),(R (R Z2786 u102 102) u120 120)⟩⟩,⟨⟨Z290,(R Z4156 u102 102),(R Z7233 u88 88),Z290⟩,⟨Z1193,(R (R Z5009 u60 60) u124 124),Z1193,Z1193⟩,⟨Z2157,Z5531,Z2157,Z2157⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6050,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z518,(R (R Z4358 u60 60) u124 124),Z7565,Z518⟩,⟨Z1385,(R Z5111 u120 120),Z1385,Z1385⟩,⟨(R u109 Z2315 109),(R (R (R Z5629 u60 60) u103 103) u124 124),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3352,Z6358,Z3352,Z3352⟩⟩,⟨⟨(R u16 Z682 16),(R (R Z4603 u102 102) u112 112),Z7836,(R u16 Z682 16)⟩,⟨(R u29 Z1502 29),(R (R Z5191 u60 60) u124 124),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2522,Z5732,Z2522,Z2522⟩,⟨Z3632,Z6544,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3878,(R Z6818 u88 88),(R u1 Z89 1)⟩,⟨(R u29 Z1044 29),Z4935,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u104 (R u100 Z1851 100) 104),(R Z5455 u102 102),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨Z2842,(R (R (R (R Z5863 u60 60) u112 112) u120 120) u124 124),Z2842,Z2842⟩⟩,⟨⟨Z343,Z4188,(R Z7337 u88 88),Z343⟩,⟨(R u20 Z1219 20),(R Z5035 u103 103),(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z2188,(R Z5559 u103 103),Z2188,Z2188⟩,⟨Z3209,(R Z6124 u88 88),Z3209,Z3209⟩⟩,⟨⟨Z551,(R (R Z4411 u60 60) u124 124),Z7619,Z551⟩,⟨Z1411,Z5132,Z1411,Z1411⟩,⟨(R u45 Z2333 45),Z5652,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3455,Z6424,Z3455,Z3455⟩⟩,⟨⟨Z776,(R Z4646 u103 103),Z776,Z776⟩,⟨(R u93 Z1534 93),Z5241,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2556 113),(R Z5749 u120 120),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3677,Z6584,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4064,Z6869,(R u65 Z129 65)⟩,⟨Z1118,Z4968,Z1118,Z1118⟩,⟨(R (R Z1920 u102 102) u103 103),(R Z5482 u103 103),(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨Z2942,Z5966,Z2942,Z2942⟩⟩,⟨⟨Z455,(R Z4236 u112 112),(R Z7489 u88 88),Z455⟩,⟨Z1322,(R Z5052 u120 120),Z1322,Z1322⟩,⟨Z2236,(R (R (R Z5578 u60 60) u112 112) u124 124),Z2236,Z2236⟩,⟨Z3266,Z6196,Z3266,Z3266⟩⟩,⟨⟨(R u16 Z571 16),(R Z4479 u102 102),(R Z7668 u88 88),(R u16 Z571 16)⟩,⟨Z1451,(R Z5159 u102 102),Z1451,Z1451⟩,⟨(R u45 Z2393 45),(R (R (R Z5684 u60 60) u103 103) u124 124),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3530,(R Z6466 u88 88),Z3530,Z3530⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4694 u112 112) u120 120),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1581 93),(R Z5278 u102 102),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2613 113),(R Z5805 u102 102),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3721,Z6662,Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3767,Z6735,(R u65 Z25 65)⟩,⟨Z962,(R (R Z4727 u60 60) u124 124),Z962,Z962⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5305 u112 112),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2748,(R (R Z5830 u103 103) u112 112),Z2748,Z2748⟩⟩,⟨⟨Z256,Z4116,Z7156,Z256⟩,⟨Z1155,Z4991,Z1155,Z1155⟩,⟨(R u109 Z2110 109),(R Z5513 u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3037,Z6012,Z3037,Z3037⟩⟩,⟨⟨Z502,(R Z4335 u102 102),Z7517,Z502⟩,⟨Z1357,Z5096,Z1357,Z1357⟩,⟨(R u45 Z2297 45),(R Z5604 u120 120),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3320,Z6268,Z3320,Z3320⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4542 u60 60) u124 124),Z7731,(R Z613 u80 80)⟩,⟨(R u93 Z1489 93),(R Z5179 u120 120),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2509 113),(R (R Z5720 u102 102) u112 112),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3589,Z6512,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3848,Z6801,(R u1 Z44 1)⟩,⟨(R u20 Z999 20),Z4920,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1765,(R Z5435 u103 103),Z1765,Z1765⟩,⟨Z2796,(R (R Z5850 u60 60) u124 124),Z2796,Z2796⟩⟩,⟨⟨Z315,Z4168,Z7285,Z315⟩,⟨(R Z1198 u88 88),(R Z5022 u102 102),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2161,Z5536,Z2161,Z2161⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6058,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z532,Z4367,(R Z7573 u88 88),Z532⟩,⟨Z1390,(R Z5118 u102 102),Z1390,Z1390⟩,⟨(R u109 Z2319 109),(R (R Z5635 u60 60) u124 124),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3375,Z6382,Z3375,Z3375⟩⟩,⟨⟨(R Z718 u80 80),(R Z4615 u102 102),Z7846,(R Z718 u80 80)⟩,⟨(R u29 Z1506 29),(R Z5213 u102 102),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2526 49),Z5737,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3639,Z6552,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3882,(R Z6825 u88 88),(R u1 Z99 1)⟩,⟨(R u93 Z1076 93),Z4954,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u104 (R u100 Z1856 100) 104),(R Z5459 u112 112),(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨Z2851,(R (R (R Z5867 u60 60) u112 112) u124 124),Z2851,Z2851⟩⟩,⟨⟨(R u104 (R u72 Z386 72) 104),Z4203,Z7349,(R u104 (R u72 Z386 72) 104)⟩,⟨(R u29 Z1266 29),(R (R Z5039 u60 60) u124 124),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2198,(R Z5564 u103 103),Z2198,Z2198⟩,⟨Z3233,Z6150,Z3233,Z3233⟩⟩,⟨⟨Z558,Z4422,Z7626,Z558⟩,⟨(R u20 Z1415 20),Z5137,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u45 Z2337 45),Z5657,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3465,Z6432,Z3465,Z3465⟩⟩,⟨⟨(R u16 Z783 16),Z4652,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1553,Z5245,Z1553,Z1553⟩,⟨(R u49 Z2576 49),(R (R Z5790 u102 102) u103 103),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3683,Z6630,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z4079,Z6879,(R (R Z163 u8 8) u36 36)⟩,⟨Z1127,Z4973,Z1127,Z1127⟩,⟨(R Z1945 u40 40),Z5488,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R Z2970 u60 60),(R Z5982 u88 88),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z472,(R (R Z4243 u60 60) u124 124),Z7496,Z472⟩,⟨Z1335,Z5056,Z1335,Z1335⟩,⟨Z2240,(R Z5582 u120 120),Z2240,Z2240⟩,⟨Z3273,Z6210,Z3273,Z3273⟩⟩,⟨⟨(R u16 Z576 16),(R Z4498 u120 120),(R Z7672 u88 88),(R u16 Z576 16)⟩,⟨(R (R Z1464 u84 84) u124 124),(R Z5163 u102 102),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u45 Z2397 45),(R (R Z5690 u60 60) u124 124),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3536,(R Z6474 u88 88),Z3536,Z3536⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4699 u60 60) u112 112) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1591 93),(R (R (R Z5282 u60 60) u102 102) u124 124),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2617 113),(R (R Z5809 u102 102) u112 112),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3729,Z6672,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3799,Z6759,(R u65 Z29 65)⟩,⟨(R Z985 u84 84),Z4906,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5309 u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2757,(R (R (R Z5835 u60 60) u103 103) u124 124),Z2757,Z2757⟩⟩,⟨⟨(R Z269 u8 8),Z4124,Z7168,(R Z269 u8 8)⟩,⟨Z1169,(R (R Z4999 u60 60) u124 124),Z1169,Z1169⟩,⟨Z2136,Z5520,Z2136,Z2136⟩,⟨Z3044,Z6020,Z3044,Z3044⟩⟩,⟨⟨Z506,Z4343,Z7552,Z506⟩,⟨Z1362,Z5100,Z1362,Z1362⟩,⟨(R u45 Z2302 45),(R (R Z5620 u102 102) u112 112),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3328,Z6276,Z3328,Z3328⟩⟩,⟨⟨Z618,Z4547,Z7789,Z618⟩,⟨(R u93 Z1493 93),(R (R Z5183 u112 112) u120 120),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2513 113),(R Z5724 u102 102),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3596,Z6528,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3861,Z6807,(R u65 Z66 65)⟩,⟨(R u20 Z1003 20),Z4926,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R Z1789 u36 36),(R (R Z5440 u60 60) u124 124),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2828,(R (R (R Z5854 u60 60) u112 112) u124 124),Z2828,Z2828⟩⟩,⟨⟨(R Z324 u8 8),(R Z4174 u120 120),Z7309,(R Z324 u8 8)⟩,⟨Z1203,(R Z5027 u102 102),Z1203,Z1203⟩,⟨Z2177,Z5540,Z2177,Z2177⟩,⟨Z3181,Z6078,Z3181,Z3181⟩⟩,⟨⟨Z542,Z4378,(R Z7577 u88 88),Z542⟩,⟨Z1395,(R Z5123 u120 120),Z1395,Z1395⟩,⟨(R u109 Z2323 109),(R (R Z5643 u112 112) u120 120),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3385,(R Z6404 u88 88),Z3385,Z3385⟩⟩,⟨⟨Z722,(R Z4623 u103 103),Z722,Z722⟩,⟨(R u29 Z1510 29),Z5220,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2532 49),Z5741,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3645,Z6560,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3886,Z6834,(R u1 Z104 1)⟩,⟨Z1091,Z4959,Z1091,Z1091⟩,⟨(R u104 (R u100 Z1862 100) 104),Z5463,(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨(R Z2866 u40 40),(R Z5871 u120 120),(R Z2866 u40 40),(R Z2866 u40 40)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4219 u102 102),Z7379,(R u1 Z408 1)⟩,⟨(R u93 Z1287 93),(R Z5043 u120 120),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2210,(R (R Z5569 u60 60) u124 124),Z2210,Z2210⟩,⟨Z3242,Z6160,Z3242,Z3242⟩⟩,⟨⟨Z562,(R Z4435 u102 102),(R Z7637 u88 88),Z562⟩,⟨(R u20 Z1421 20),Z5142,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u109 Z2362 109),(R Z5673 u102 102),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3472,Z6444,Z3472,Z3472⟩⟩,⟨⟨(R u16 Z790 16),(R (R Z4664 u60 60) u124 124),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u29 Z1557 29),(R (R Z5255 u60 60) u124 124),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2587 49),(R (R Z5794 u102 102) u103 103),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3707,Z6640,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u72 Z178 72),(R Z4091 u103 103),Z7029,(R u72 Z178 72)⟩,⟨Z1140,Z4977,Z1140,Z1140⟩,⟨Z1989,(R (R Z5496 u60 60) u124 124),Z1989,Z1989⟩,⟨(R Z2993 u124 124),Z5989,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z486,Z4252,Z7500,Z486⟩,⟨Z1342,(R Z5064 u102 102),Z1342,Z1342⟩,⟨Z2246,Z5586,Z2246,Z2246⟩,⟨Z3280,Z6218,Z3280,Z3280⟩⟩,⟨⟨(R u16 Z582 16),Z4507,(R Z7676 u88 88),(R u16 Z582 16)⟩,⟨(R u29 Z1472 29),(R (R Z5167 u103 103) u112 112),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2424 109),(R (R Z5695 u60 60) u124 124),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3543,(R Z6479 u88 88),Z3543,Z3543⟩⟩,⟨⟨Z908,(R (R (R Z4709 u60 60) u120 120) u124 124),Z908,Z908⟩,⟨(R u93 Z1595 93),(R (R (R Z5289 u60 60) u103 103) u124 124),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2682 49),(R (R (R Z5814 u60 60) u102 102) u124 124),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3738,Z6682,Z3738,Z3738⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30751 ok30751)
