import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1
import Mathlib
namespace Q7.Orbit123555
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
def fstPort (b : Bool) : Nat := if b then 0 else 61
def sndPort (b : Bool) : Nat := if b then 6 else 56
def common (b : Bool) : List Nat := if b then [2,4] else [57,60]
def exclL (b : Bool) : List Nat := if b then [1,8,16,32] else [29,45,53,63]
def exclR (b : Bool) : List Nat := if b then [7,14,22,38] else [24,40,48,58]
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

-- A reusable local statement. The two lists of six distinct neighbors
-- certify the decomposition directly, without choosing a cube isometry.
def neighborhood (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y
instance (x ns) : Decidable (neighborhood x ns) := by unfold neighborhood; infer_instance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem exclusive_demand (w : List Nat) (x y : Nat) (shared left right : List Nat)
    (nx : neighborhood x (shared ++ left)) (ny : neighborhood y (shared ++ right))
    (dx : w.countP (adjacent x) ≤ 2) (dy : w.countP (adjacent y) ≤ 2) :
    4 - missing w shared ≤ missing w left ∧
    4 - missing w shared ≤ missing w right := by
  have a := demand w _ x nx dx
  have c := demand w _ y ny dy
  rw [missing_append] at a c
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pair_geometry (b : Bool) :
    odd6 (fstPort b) = odd6 (sndPort b) ∧
    (List.range 6).countP (fstPort b ^^^ sndPort b).testBit = 2 ∧
    (common b).length = 2 ∧ (exclL b).length = 4 ∧ (exclR b).length = 4 ∧
    (region b).Nodup ∧
    neighborhood (fstPort b) (common b ++ exclL b) ∧
    neighborhood (sndPort b) (common b ++ exclR b) := by
  cases b <;> decide

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,61,6,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  obtain ⟨_,_,_,_,_,_,nx,ny⟩ := pair_geometry b
  obtain ⟨dl,dr⟩ := exclusive_demand w _ _ _ _ _ nx ny
    (degree _ (by cases b <;> decide)) (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at bound
  exact ⟨eight,dl,dr,by omega⟩
end Q7.Orbit123555
namespace Q7.Orbit123555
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

end Q7.Orbit123555
namespace Cert123555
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
end Cert123555
namespace Cert123555
open Q7.Orbit123555
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,61,6,56]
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
  if b then [11,13,19,21,25,26,28,31,35,37,41,42,44,47,49,50,52,55,59,62]
  else [3,5,9,10,12,15,17,18,20,23,27,30,33,34,36,39,43,46,51,54]
def which (s t x : Nat) := if x = 2 ∨ x = 57 then s else t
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
end Cert123555
namespace Q7.Orbit123555
open Cert123555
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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 61 6 56 = [1,2,3,5,5,5] := by decide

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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,61,6,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit123555
open Q7.Orbit123555 Cert123555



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
private def s38201 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375413) (lf 7453376409769309945894) (lf 90117)) (node (lf 4228112407) (lf 1144031962157006934) (lf 4228112407) (lf 4228112407)) (node (lf 8412670172895966150788) (lf 1144006672784982056) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9371950412022486253726) (lf 9371954913417183887446) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 9740061028098951421958) (lf 3375473) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 56628540153895) (lf 83566373732376) (lf 56628540153895) (lf 56628540153895)) (node (lf 114362968260748) (lf 963886874261880876) (lf 114362968260748) (lf 114362968260748)) (node (lf 16712081639) (lf 5903624713299868942348) (lf 16712081639) (lf 16712081639))) (node (node (lf 10805715081) (lf 119856096296988) (lf 10805715081) (lf 10805715081)) (node (lf 3288719399) (lf 9150566928849641881624) (lf 3288719399) (lf 3288719399)) (node (lf 118761551708356) (lf 1144034160575987764) (lf 118761551708356) (lf 118761551708356)) (node (lf 202317723713584) (lf 7010483405318030360596) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1677910037) (lf 125353386082356) (lf 1677910037) (lf 1677910037)) (node (lf 8120623129) (lf 128649974464540) (lf 8120623129) (lf 8120623129)) (node (lf 16711950553) (lf 8855491097756464660534) (lf 16711950553) (lf 16711950553)) (node (lf 3318163) (lf 8781650060673777647638) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597573) (lf 3547567) (lf 8781559999676346351658) (lf 1597573)) (node (lf 53328528777233) (lf 1035951066443415563) (lf 53328528777233) (lf 53328528777233)) (node (lf 14027382981) (lf 8043699242826365239336) (lf 14027382981) (lf 14027382981)) (node (lf 123709555343520) (lf 9150666050922397696102) (lf 123709555343520) (lf 123709555343520))) (node (node (lf 42334217805837) (lf 3219847) (lf 42334217805837) (lf 42334217805837)) (node (lf 8486285992611741450374) (lf 1026904284635496472) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14966989007) (lf 963870381587218484) (lf 14966989007) (lf 14966989007)) (node (lf 61030076604459) (lf 6051225687487578062860) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 12013723795) (lf 92368305291304) (lf 12013723795) (lf 12013723795)) (node (lf 12819226791) (lf 918826688060915740) (lf 12819226791) (lf 12819226791)) (node (lf 119311441748167) (lf 1144046255204073524) (lf 119311441748167) (lf 119311441748167)) (node (lf 135255098540210) (lf 7969759133148945661972) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 5972893705) (lf 981884783653765174) (lf 5972893705) (lf 5972893705)) (node (lf 11732696719070832476190) (lf 1035944469373550620) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 120410617757850) (lf 8043735291414593568844) (lf 120410617757850) (lf 120410617757850)) (node (lf 3293453) (lf 7453277323980437848090) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1409392645) (lf 3260753) (lf 8781650087062056714310) (lf 1409392645)) (node (lf 2617548835) (lf 1144050654123114616) (lf 2617548835) (lf 2617548835)) (node (lf 1777873) (lf 9150593959243499175976) (lf 1777873) (lf 1777873)) (node (lf 1603336999258325028) (lf 7305586267904576503816) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 647215) (lf 83572212269080) (lf 647215) (lf 647215)) (node (lf 92919941079177) (lf 9150404799263056248856) (lf 92919941079177) (lf 92919941079177)) (node (lf 14027448525) (lf 136347495383092) (lf 14027448525) (lf 14027448525)) (node (lf 69826572574827) (lf 7969759128750899150860) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 83572884127876) (lf 1080956278606266408) (lf 83572884127876) (lf 83572884127876)) (node (lf 1080961229026295952) (lf 126450682658844) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 9076770979996205891734) (lf 9371864823832450269238) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17114783959) (lf 6125039690877872898070) (lf 17114783959) (lf 17114783959))) (node (node (lf 972865490711117960) (lf 136348770959418) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1597507) (lf 1035951066443415580) (lf 1597507) (lf 1597507)) (node (lf 53332690001999) (lf 9371954907919625748556) (lf 53332690001999) (lf 53332690001999)) (node (lf 3326231) (lf 7453367399271520305184) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1105927) (lf 3457381) (lf 1105927) (lf 1105927)) (node (lf 55528357437477) (lf 1143997876691763224) (lf 55528357437477) (lf 55528357437477)) (node (lf 129207314800843) (lf 126450682724396) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040911047) (lf 8191102041038283653128) (lf 16040911047) (lf 16040911047))) (node (node (lf 7600842271574581133446) (lf 1116976279800709144) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 90068884532267569981440010) (lf 7896161310237346398232) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14430150867) (lf 1035944469373550644) (lf 14430150867) (lf 14430150867)) (node (lf 140203773485287) (lf 6051207677487115059220) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 87421443301523) (lf 128652189450284) (lf 87421443301523) (lf 87421443301523)) (node (lf 105015642841239) (lf 100059450884124) (lf 105015642841239) (lf 105015642841239)) (node (lf 123709622509781) (lf 8634058111277509328950) (lf 123709622509781) (lf 123709622509781)) (node (lf 140204310388927) (lf 7305676347593705472022) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 18143888236565) (lf 1053958870366240852) (lf 18143888236565) (lf 18143888236565)) (node (lf 55531042021443) (lf 1008898681950535720) (lf 55531042021443) (lf 55531042021443)) (node (lf 123710025195679) (lf 9150566961834990714964) (lf 123710025195679) (lf 123710025195679)) (node (lf 3260711) (lf 7453367401470543560740) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 286727) (lf 3522869) (lf 8191264187117543702566) (lf 286727)) (node (lf 10805829783) (lf 1008926172627337306) (lf 10805829783) (lf 10805829783)) (node (lf 56630687883331) (lf 7896026211044618059816) (lf 56630687883331) (lf 56630687883331)) (node (lf 53332690018385) (lf 8855446081551400173658) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 11342651529) (lf 3482023) (lf 11342651529) (lf 11342651529)) (node (lf 88859811084653856798556166) (lf 981868287690637336) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436465227) (lf 1117009263874179116) (lf 5436465227) (lf 5436465227)) (node (lf 16711999657) (lf 6493920523659648335884) (lf 16711999657) (lf 16711999657))) (node (node (lf 14027071633) (lf 125353654517788) (lf 14027071633) (lf 14027071633)) (node (lf 4228243499) (lf 9371954879332323426328) (lf 4228243499) (lf 4228243499)) (node (lf 1761367) (lf 1080987063388209204) (lf 1761367) (lf 1761367)) (node (lf 132507191877809) (lf 6272631656766815633428) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 48930482233367) (lf 128652189450292) (lf 48930482233367) (lf 48930482233367)) (node (lf 8120508441) (lf 981896874993221660) (lf 8120508441) (lf 8120508441)) (node (lf 1794139) (lf 1117004865827602490) (lf 1794139) (lf 1794139)) (node (lf 3482023) (lf 7010483408616565243930) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1204363) (lf 3227975) (lf 7453376415266868084784) (lf 1204363)) (node (lf 10625756950164884652048) (lf 1144037459715145824) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 14564335815) (lf 9150503887250951602216) (lf 14564335815) (lf 14564335815)) (node (lf 7181492323) (lf 9372063014101892137072) (lf 7181492323) (lf 7181492323))) (node (node (lf 112709673787525) (lf 3408255) (lf 112709673787525) (lf 112709673787525)) (node (lf 1384489) (lf 1116976278525083672) (lf 1384489) (lf 1384489)) (node (lf 16040714443) (lf 1035927976698888244) (lf 16040714443) (lf 16040714443)) (node (lf 1630361895557480490) (lf 7453178237092054122508) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 7748434236364146507923) (lf 954855489039663144) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 62125695688745) (lf 1026913080728420380) (lf 62125695688745) (lf 62125695688745)) (node (lf 135804250415303) (lf 1053942375476838454) (lf 135804250415303) (lf 135804250415303)) (node (lf 8121147479) (lf 7453340371076686266388) (lf 8121147479) (lf 8121147479))) (node (node (lf 88520954929289) (lf 1053942377423388726) (lf 88520954929289) (lf 88520954929289)) (node (lf 12819292319) (lf 1144030862041055260) (lf 12819292319) (lf 12819292319)) (node (lf 745549) (lf 8634031101774372962380) (lf 745549) (lf 745549)) (node (lf 3260687) (lf 7674755346455666966554) (lf 3260687) (lf 3260687)))) (node (node (node (lf 4630683653) (lf 3277145) (lf 8191327257303536304202) (lf 4630683653)) (node (lf 11208532131) (lf 819738698689249304) (lf 11208532131) (lf 11208532131)) (node (lf 972891882010476680) (lf 9150611973642008690728) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 125909316706469) (lf 6051225685288554807304) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1302673) (lf 954846693215076376) (lf 1302673) (lf 1302673)) (node (lf 11342766217) (lf 1080947480969297944) (lf 11342766217) (lf 11342766217)) (node (lf 14027432081) (lf 981896874993221684) (lf 14027432081) (lf 14027432081)) (node (lf 69826438324327) (lf 7231979437793722482700) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 116558232961156) (lf 9060122668) (lf 116558232961156) (lf 116558232961156)) (node (lf 3959873587) (lf 3892740124) (lf 3959873587) (lf 3959873587)) (node (lf 53332287348821) (lf 8634031089679745056822) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577650871) (lf 8191075027137100775446) (lf 16577650871) (lf 16577650871))) (node (node (lf 32437539397651) (lf 1008918476045942860) (lf 32437539397651) (lf 32437539397651)) (node (lf 5570650179) (lf 1144037459110920220) (lf 5570650179) (lf 5570650179)) (node (lf 69825364451415) (lf 9150666036628746534988) (lf 69825364451415) (lf 69825364451415)) (node (lf 3277083) (lf 8191264183819008819232) (lf 3277083) (lf 3277083)))) (node (node (node (lf 581639) (lf 3424615) (lf 581639) (lf 581639)) (node (lf 88255274414891845003001860) (lf 756688304174596120) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8634058124478226456714) (lf 918834384642424876) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 15503777959) (lf 7453340364479616499720) (lf 15503777959) (lf 15503777959))) (node (node (lf 3288473613) (lf 9060057116) (lf 3288473613) (lf 3288473613)) (node (lf 128654538793098) (lf 8486457120597125791768) (lf 128654538793098) (lf 128654538793098)) (node (lf 14698602707) (lf 1144030862041055284) (lf 14698602707) (lf 14698602707)) (node (lf 140203773485231) (lf 7969669061156398088212) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 118208171548823) (lf 139647305891884) (lf 118208171548823) (lf 118208171548823)) (node (lf 135802505322647) (lf 981884780365135900) (lf 135802505322647) (lf 135802505322647)) (node (lf 15101272279) (lf 8412724203990356328502) (lf 15101272279) (lf 15101272279)) (node (lf 140204243271870) (lf 7305766419586253045782) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 1946378261) (lf 1144030862913814612) (lf 1946378261) (lf 1946378261)) (node (lf 15369543875) (lf 819747494782468136) (lf 15369543875) (lf 15369543875)) (node (lf 140202833862863) (lf 8855446078252865290324) (lf 140202833862863) (lf 140202833862863)) (node (lf 3195179) (lf 8781559996377811468324) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 286739) (lf 3391803) (lf 7453277332776530870314) (lf 286739)) (node (lf 12819095707) (lf 1117012563415990362) (lf 12819095707) (lf 12819095707)) (node (lf 12027736550504384708614) (lf 8486322021404397453352) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 53332287299617) (lf 9372063002007264231514) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 352267) (lf 3252619) (lf 352267) (lf 352267)) (node (lf 100616656707747) (lf 1143997876691894296) (lf 100616656707747) (lf 100616656707747)) (node (lf 5302214727) (lf 1035951066443415596) (lf 5302214727) (lf 5302214727)) (node (lf 2040037) (lf 7453151215494289850380) (lf 2040037) (lf 2040037))) (node (node (lf 1543675923) (lf 128651921014812) (lf 1543675923) (lf 1543675923)) (node (lf 7449600047) (lf 9150620972045170425880) (lf 7449600047) (lf 7449600047)) (node (lf 52232775720983) (lf 1080989262411497524) (lf 52232775720983) (lf 52232775720983)) (node (lf 811059) (lf 7453223277486374420500) (lf 811059) (lf 811059))) (node (node (lf 18143619751945) (lf 139647037456436) (lf 18143619751945) (lf 18143619751945)) (node (lf 34638576050203) (lf 1053954470104891420) (lf 34638576050203) (lf 34638576050203)) (node (lf 52232909840411) (lf 1053958868151468090) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227913) (lf 7453223280784909303834) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1597587) (lf 3162443) (lf 8781560002974881234992) (lf 1597587)) (node (lf 123705863954585) (lf 1117018060974129252) (lf 123705863954585) (lf 123705863954585)) (node (lf 14564253833) (lf 9150539916047970631720) (lf 14564253833) (lf 14564253833)) (node (lf 15772475619) (lf 5903624711100845686792) (lf 15772475619) (lf 15772475619))) (node (node (lf 112159649513604) (lf 92368036757515) (lf 112159649513604) (lf 112159649513604)) (node (lf 3288670247) (lf 7822239225953552613400) (lf 3288670247) (lf 3288670247)) (node (lf 1712209) (lf 1144014369366392884) (lf 1712209) (lf 1712209)) (node (lf 129207851638955) (lf 6272613637970259607564) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 46732801155093) (lf 981877087072370728) (lf 46732801155093) (lf 46732801155093)) (node (lf 11216124826914795094032) (lf 1116985074618007580) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 118211661586583) (lf 7822338321638029361206) (lf 118211661586583) (lf 118211661586583)) (node (lf 8523800631) (lf 7674755343157132083220) (lf 8523800631) (lf 8523800631))) (node (node (lf 119307817394325) (lf 1144014369970962486) (lf 119307817394325) (lf 119307817394325)) (node (lf 140200551833775) (lf 1144031961552699420) (lf 140200551833775) (lf 140200551833775)) (node (lf 794653) (lf 8265105227498765598796) (lf 794653) (lf 794653)) (node (lf 3195157) (lf 8191327230915257237530) (lf 3195157) (lf 3195157)))) (node (node (node (lf 11074084997) (lf 3244383) (lf 11074084997) (lf 11074084997)) (node (lf 11476983971) (lf 963853888912588824) (lf 11476983971) (lf 11476983971)) (node (lf 99740291179273090748661770) (lf 9150666016837537234984) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 56631493189671) (lf 6125057697579801018376) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1433739) (lf 1008889888475185176) (lf 1433739) (lf 1433739)) (node (lf 11879653513) (lf 7896125281440327368728) (lf 11879653513) (lf 11879653513)) (node (lf 16175079633) (lf 1053954470104891444) (lf 16175079633) (lf 16175079633)) (node (lf 110621361578709332299202606) (lf 7674737324360576057356) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 47830836387863) (lf 9328607276) (lf 47830836387863) (lf 47830836387863)) (node (lf 1387137825643986964) (lf 119852807651356) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 53332287348761) (lf 8265105215404137693238) (lf 53332287348761) (lf 53332287348761)) (node (lf 16712130777) (lf 7231871356900223533078) (lf 16712130777) (lf 16712130777))) (node (node (lf 85231410240267290920763402) (lf 963886877550231636) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 15235326147) (lf 1053968763756265500) (lf 15235326147) (lf 15235326147)) (node (lf 105785658228184424664186958) (lf 8486466160781729382484) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 3244321) (lf 7305658340891777351716) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1630343) (lf 3441003) (lf 1630343) (lf 1630343)) (node (lf 125355601207458) (lf 8043537104443686584344) (lf 125355601207458) (lf 125355601207458)) (node (lf 44535388921925) (lf 1035927976698888236) (lf 44535388921925) (lf 44535388921925)) (node (lf 135805726941383) (lf 7674755336560062316552) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 5435957257) (lf 100064618266652) (lf 5435957257) (lf 5435957257)) (node (lf 24741897609229) (lf 9371900836136794882072) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698569875) (lf 1117010363385823284) (lf 14698569875) (lf 14698569875)) (node (lf 9372026984762366017710) (lf 6272586620770541846548) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 118209782210711) (lf 112159514787892) (lf 118209782210711) (lf 118209782210711)) (node (lf 1107989974220161174) (lf 1053942375476805660) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 14564384921) (lf 9371954895824997842998) (lf 14564384921) (lf 14564384921)) (node (lf 3162371) (lf 7453367393773962166294) (lf 3162371) (lf 3162371))) (node (node (lf 1302559) (lf 1008923970718318603) (lf 1302559) (lf 1302559)) (node (lf 15369609413) (lf 963862685005807656) (lf 15369609413) (lf 15369609413)) (node (lf 122610245099679) (lf 9150611997831264501844) (lf 122610245099679) (lf 122610245099679)) (node (lf 3391789) (lf 7453277330577507614758) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1106053) (lf 3244351) (lf 7453376411968333201450) (lf 1106053)) (node (lf 14966841503) (lf 1144034161448697946) (lf 14966841503) (lf 14966841503)) (node (lf 14430101703) (lf 963862685005856808) (lf 14430101703) (lf 14430101703)) (node (lf 123709958062288) (lf 8634112177562782056544) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 1400971) (lf 3449251) (lf 1400971) (lf 1400971)) (node (lf 100617059360931) (lf 954846689523826712) (lf 100617059360931) (lf 100617059360931)) (node (lf 7449731143) (lf 1117018059967332396) (lf 7449731143) (lf 7449731143)) (node (lf 1974441) (lf 8781316788803793485836) (lf 1974441) (lf 1974441))) (node (node (lf 10403094675) (lf 136348770959388) (lf 10403094675) (lf 10403094675)) (node (lf 16040468655) (lf 92361929850908) (lf 16040468655) (lf 16040468655)) (node (lf 65427317907527) (lf 1080992560946430004) (lf 65427317907527) (lf 65427317907527)) (node (lf 2023603) (lf 7453232284685629177876) (lf 2023603) (lf 2023603))) (node (node (lf 5972893717) (lf 954863185889493046) (lf 5972893717) (lf 5972893717)) (node (lf 1414162721943142426) (lf 963886874261880860) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 120410684874907) (lf 1026943867054456890) (lf 120410684874907) (lf 120410684874907)) (node (lf 3178765) (lf 7453232287984164061210) (lf 3178765) (lf 3178765)))) (node (node (node (lf 872488965) (lf 3342667) (lf 7969903271426765963326) (lf 872488965)) (node (lf 15100813465) (lf 1117021359777448042) (lf 15100813465) (lf 15100813465)) (node (lf 14027366537) (lf 8265123222106065813544) (lf 14027366537) (lf 14027366537)) (node (lf 8634112179769926238370) (lf 7969660047360073564168) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 647185) (lf 756688309341978648) (lf 647185) (lf 647185)) (node (lf 26940786647049) (lf 8412535036313332006936) (lf 26940786647049) (lf 26940786647049)) (node (lf 62128917192781) (lf 123151745237044) (lf 62128917192781) (lf 62128917192781)) (node (lf 129207784521898) (lf 7969732107153134878732) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 83418980840614172431630340) (lf 1026913083346157608) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11879653521) (lf 116553870049308) (lf 11879653521) (lf 11879653521)) (node (lf 135804116066455) (lf 8486421108292781178934) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712130791) (lf 6272586621870053474326) (lf 16712130791) (lf 16712130791))) (node (node (lf 7969714099905612644488) (lf 126453166161978) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1564833) (lf 1080983764853276700) (lf 1564833) (lf 1564833)) (node (lf 1826911) (lf 8412724216084984234060) (lf 1826911) (lf 1826911)) (node (lf 3211543) (lf 7453232291282698944544) (lf 3211543) (lf 3211543)))) (node (node (node (lf 11074183301) (lf 3514795) (lf 11074183301) (lf 11074183301)) (node (lf 15235113123) (lf 1035911484024258584) (lf 15235113123) (lf 15235113123)) (node (lf 129206509478091) (lf 116553870114860) (lf 129206509478091) (lf 129206509478091)) (node (lf 16040911075) (lf 8191093033839028895752) (lf 16040911075) (lf 16040911075))) (node (node (lf 1695879) (lf 1035911486239457304) (lf 1695879) (lf 1695879)) (node (lf 58827831877675) (lf 8486421091800106762264) (lf 58827831877675) (lf 58827831877675)) (node (lf 1728595) (lf 963886874261880884) (lf 1728595) (lf 1728595)) (node (lf 132507192090799) (lf 8781559983183671934988) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 84023517438318590189256710) (lf 119856096297004) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3691307031) (lf 128649974415388) (lf 3691307031) (lf 3691307031)) (node (lf 66526426865689) (lf 9150548930943806783542) (lf 66526426865689) (lf 66526426865689)) (node (lf 1720444884563640414) (lf 7969741119849947774998) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 86871821664394) (lf 1008922874092453972) (lf 86871821664394) (lf 86871821664394)) (node (lf 14161633475) (lf 1144050653250650140) (lf 14161633475) (lf 14161633475)) (node (lf 105785658223678075989245982) (lf 9371909876321398472788) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3227941) (lf 8191120070829955956772) (lf 3227941) (lf 3227941)))) (node (node (node (lf 79790579942186610048679940) (lf 3260783) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 125355601207428) (lf 8633832914803465977880) (lf 125355601207428) (lf 125355601207428)) (node (lf 44535388872717) (lf 954875276826345516) (lf 44535388872717) (lf 44535388872717)) (node (lf 9076870067985174806694) (lf 8191291192222633558024) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 9731940489) (lf 116557292929052) (lf 9731940489) (lf 9731940489)) (node (lf 1351104630041640972) (lf 8486466127796380549144) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5704933397) (lf 1035947767908483124) (lf 5704933397) (lf 5704933397)) (node (lf 9372022478413690945710) (lf 6051252713483388846100) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 7896026205551422750854) (lf 119855827861556) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3691421721) (lf 116553870163996) (lf 3691421721) (lf 3691421721)) (node (lf 123709622493337) (lf 9371972910223507357750) (lf 123709622493337) (lf 123709622493337)) (node (lf 3227907) (lf 7674755344256643710998) (lf 3227907) (lf 3227907))) (node (node (lf 6375612447) (lf 1035945571099918422) (lf 6375612447) (lf 6375612447)) (node (lf 15369543813) (lf 1035920280117477416) (lf 15369543813) (lf 15369543813)) (node (lf 140202699579551) (lf 9371927891819419615318) (lf 140202699579551) (lf 140202699579551)) (node (lf 3211569) (lf 7453340380972290916390) (lf 3211569) (lf 3211569)))))) (node (node (node (node (node (lf 155653) (lf 3391797) (lf 8191246172719034187814) (lf 155653)) (node (lf 6375596055) (lf 1144031961552699403) (lf 6375596055) (lf 6375596055)) (node (lf 1630279) (lf 819747495050919976) (lf 1630279) (lf 1630279)) (node (lf 1843297) (lf 9150621006130030886998) (lf 1843297) (lf 1843297))) (node (node (lf 10268778629) (lf 3408241) (lf 10268778629) (lf 10268778629)) (node (lf 56628540137507) (lf 819738698689380376) (lf 56628540137507) (lf 56628540137507)) (node (lf 112713499443340) (lf 981901273039798316) (lf 112713499443340) (lf 112713499443340)) (node (lf 1974503) (lf 6051198665889813790732) (lf 1974503) (lf 1974503))) (node (node (lf 11879456905) (lf 123151744991239) (lf 11879456905) (lf 11879456905)) (node (lf 4228259887) (lf 9371927857734559154200) (lf 4228259887) (lf 4228259887)) (node (lf 118761551708308) (lf 1026943867054456884) (lf 118761551708308) (lf 118761551708308)) (node (lf 202317723467824) (lf 7453205263087864905748) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 48929945346069) (lf 125353654517812) (lf 48929945346069) (lf 48929945346069)) (node (lf 3557105689) (lf 136347495383068) (lf 3557105689) (lf 3557105689)) (node (lf 15101272217) (lf 9150639002936354357302) (lf 15101272217) (lf 15101272217)) (node (lf 3326211) (lf 6051252716781923729434) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1204359) (lf 3227973) (lf 8191327239711350259754) (lf 1204359)) (node (lf 53328528744465) (lf 1080987064931844192) (lf 53328528744465) (lf 53328528744465)) (node (lf 14564253893) (lf 8265060171711282511912) (lf 14564253893) (lf 14564253893)) (node (lf 1859683) (lf 9372063008604333998182) (lf 1859683) (lf 1859683))) (node (node (lf 80999653353768227677749252) (lf 3416479) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8486322021408760414342) (lf 1035911484024455192) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 16040730831) (lf 981884780365135924) (lf 16040730831) (lf 16040730831)) (node (lf 58830516477995) (lf 6125012663782550487052) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 14161207443) (lf 819747500218302504) (lf 14161207443) (lf 14161207443)) (node (lf 16040452263) (lf 954855485616750620) (lf 16040452263) (lf 16040452263)) (node (lf 119311441748119) (lf 1144050653250650164) (lf 119311441748119) (lf 119311441748119)) (node (lf 2023543) (lf 8781415872393642328084) (lf 2023543) (lf 2023543))) (node (node (lf 88520954929301) (lf 1008906381149601846) (lf 88520954929301) (lf 88520954929301)) (node (lf 11732696719070564040734) (lf 1053958868151468060) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 999919527894007962) (lf 8265096220299510841420) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3162383) (lf 7453340374375221149722) (lf 3162383) (lf 3162383)))) (node (node (node (lf 2483134469) (lf 3342673) (lf 7969930299621600002122) (lf 2483134469)) (node (lf 2885984291) (lf 756688302966538264) (lf 2885984291) (lf 2885984291)) (node (lf 14564335753) (lf 9371954888128416448552) (lf 14564335753) (lf 14564335753)) (node (lf 195719848296484) (lf 7453160220494521352200) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 81605370723245044590002182) (lf 819738704125280280) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11342766245) (lf 9371765728147973521432) (lf 11342766245) (lf 11342766245)) (node (lf 123709085573325) (lf 139646432919604) (lf 123709085573325) (lf 123709085573325)) (node (lf 69826572574823) (lf 7453277316283856453644) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 954846693886673028) (lf 1116985075625295912) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1466419) (lf 136347495268380) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061472918) (lf 7896161326730020814902) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17114783927) (lf 7010483406417541988374) (lf 17114783927) (lf 17114783927))) (node (node (lf 1269787) (lf 139647037456442) (lf 1269787) (lf 1269787)) (node (lf 4765294659) (lf 1053965465221333020) (lf 4765294659) (lf 4765294659)) (node (lf 69825498701911) (lf 9150611993433217990732) (lf 69825498701911) (lf 69825498701911)) (node (lf 3162395) (lf 7453376406470775062560) (lf 3162395) (lf 3162395)))) (node (node (node (lf 73735) (lf 3539301) (lf 73735) (lf 73735)) (node (lf 55528894308389) (lf 756688303235072024) (lf 55528894308389) (lf 55528894308389)) (node (lf 129207314768067) (lf 131948911951916) (lf 129207314768067) (lf 129207314768067)) (node (lf 16040911015) (lf 7453250292487068925960) (lf 16040911015) (lf 16040911015))) (node (node (lf 1187857) (lf 1143997877296545816) (lf 1187857) (lf 1187857)) (node (lf 129204361715875) (lf 8043735262827291246616) (lf 129204361715875) (lf 129204361715875)) (node (lf 14698586323) (lf 1053958868151468084) (lf 14698586323) (lf 14698586323)) (node (lf 131407411994831) (lf 6124994653782087483412) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 100615582834835) (lf 131950724382764) (lf 100615582834835) (lf 100615582834835)) (node (lf 100617327796375) (lf 918834384642424860) (lf 100617327796375) (lf 100617327796375)) (node (lf 14564384981) (lf 8855419040162426601526) (lf 14564384981) (lf 14564384981)) (node (lf 140204310257855) (lf 7453250300183650320406) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 18143888236557) (lf 1117009264881107028) (lf 18143888236557) (lf 18143888236557)) (node (lf 55531042086981) (lf 1035920280117411880) (lf 55531042086981) (lf 55531042086981)) (node (lf 123710025162959) (lf 8412724220483030745172) (lf 123710025162959) (lf 123710025162959)) (node (lf 3309863) (lf 7674755351953225105444) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 155659) (lf 3178809) (lf 8781559997477323096102) (lf 155659)) (node (lf 12819112095) (lf 1035947767908483083) (lf 12819112095) (lf 12819112095)) (node (lf 56630687948871) (lf 8043600163634562908200) (lf 56630687948871) (lf 56630687948871)) (node (lf 53332690018337) (lf 9150593986731289870426) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 6198790635083801870468) (lf 3359091) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 88859811120682653817520134) (lf 1008889885857513496) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5436465223) (lf 1008923970718318636) (lf 5436465223) (lf 5436465223)) (node (lf 1892521) (lf 7010429357724455305228) (lf 1892521) (lf 1892521))) (node (node (lf 14027202705) (lf 126452897726492) (lf 14027202705) (lf 14027202705)) (node (lf 7449468971) (lf 9150611964845915668504) (lf 7449468971) (lf 7449468971)) (node (lf 52232775721043) (lf 1117015860944044084) (lf 52232775721043) (lf 52232775721043)) (node (lf 16174948529) (lf 6493992585651732906004) (lf 16174948529) (lf 16174948529))) (node (node (lf 1677910025) (lf 131950455947316) (lf 1677910025) (lf 1677910025)) (node (lf 1405152774043533336) (lf 1008918473160097820) (lf 1405152774043533336) (lf 1405152774043533336)) (node (lf 6376087579) (lf 963886874261880890) (lf 6376087579) (lf 6376087579)) (node (lf 3383707) (lf 7453205266386399789082) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1335435) (lf 3260743) (lf 7674755358550294872112) (lf 1335435)) (node (lf 10625756950164884619280) (lf 1144037459983581280) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1712327) (lf 8043735271623384268840) (lf 1712327) (lf 1712327)) (node (lf 6913024067) (lf 5460866824533992112136) (lf 6913024067) (lf 6913024067))) (node (node (lf 79174300680324) (lf 3441023) (lf 79174300680324) (lf 79174300680324)) (node (lf 26940786663461) (lf 1143997876691959832) (lf 26940786663461) (lf 26940786663461)) (node (lf 14966972615) (lf 1053942375476805684) (lf 14966972615) (lf 14966972615)) (node (lf 131407411962059) (lf 8191048000041778364428) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1220629) (lf 954855489308098600) (lf 1220629) (lf 1220629)) (node (lf 62125695672361) (lf 1035920280117379100) (lf 62125695672361) (lf 62125695672361)) (node (lf 119311441649815) (lf 1080963973643714614) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121147447) (lf 7453367392674450538516) (lf 8121147447) (lf 8121147447))) (node (node (lf 119307817394327) (lf 1053942377691824182) (lf 119307817394327) (lf 119307817394327)) (node (lf 17114325175) (lf 981902372551442460) (lf 17114325175) (lf 17114325175)) (node (lf 745501) (lf 8855392030659290234956) (lf 745501) (lf 745501)) (node (lf 3293455) (lf 7969903251635556663322) (lf 3293455) (lf 3293455)))) (node (node (node (lf 4630814725) (lf 3342681) (lf 8781650092559614853200) (lf 4630814725)) (node (lf 11476967587) (lf 83566776254488) (lf 11476967587) (lf 11476967587)) (node (lf 1663051) (lf 9150620980841263448104) (lf 1663051) (lf 1663051)) (node (lf 15369543845) (lf 7453178234893030866952) (lf 15369543845) (lf 15369543845))) (node (node (lf 1433745) (lf 963853892201398296) (lf 1433745) (lf 1433745)) (node (lf 97318121808009) (lf 1116976278525132824) (lf 97318121808009) (lf 97318121808009)) (node (lf 132506252353741) (lf 1008918473160097844) (lf 132506252353741) (lf 132506252353741)) (node (lf 69826438324303) (lf 7453340366678639755276) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 116558434312324) (lf 100059182366727) (lf 116558434312324) (lf 116558434312324)) (node (lf 12282388643) (lf 112155286732828) (lf 12282388643) (lf 12282388643)) (node (lf 66526426882133) (lf 9150539923744552026166) (lf 66526426882133) (lf 66526426882133)) (node (lf 9372063017957162926262) (lf 6125057705276382412822) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 50031738724379) (lf 1035940071326973963) (lf 50031738724379) (lf 50031738724379)) (node (lf 13356277955) (lf 1035953265466703900) (lf 13356277955) (lf 13356277955)) (node (lf 69825364451407) (lf 9372062994310682837068) (lf 69825364451407) (lf 69825364451407)) (node (lf 3293467) (lf 8781559994178788212768) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1122439) (lf 3457383) (lf 1122439) (lf 1122439)) (node (lf 125905424130211) (lf 7527028270378879615000) (lf 125905424130211) (lf 125905424130211)) (node (lf 8634058123378647646346) (lf 954863182198259756) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 131407143526599) (lf 7453367386077380771848) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 5435957261) (lf 9328492572) (lf 5435957261) (lf 5435957261)) (node (lf 128654337392778) (lf 8634031073187070640152) (lf 128654337392778) (lf 128654337392778)) (node (lf 14430134467) (lf 1008923970718318644) (lf 14430134467) (lf 14430134467)) (node (lf 140203773452495) (lf 8191029990041315360788) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 118209782161559) (lf 100064618266676) (lf 118209782161559) (lf 118209782161559)) (node (lf 135801968320663) (lf 1008906378532012060) (lf 135801968320663) (lf 135801968320663)) (node (lf 136904298930391) (lf 8486511180285328752694) (lf 136904298930391) (lf 136904298930391)) (node (lf 140204243140798) (lf 7453340372176197894166) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 18143888187405) (lf 981902375571374166) (lf 18143888187405) (lf 18143888187405)) (node (lf 117111747289283) (lf 92362869473320) (lf 117111747289283) (lf 117111747289283)) (node (lf 140202833862815) (lf 9150593983432754987092) (lf 140202833862815) (lf 140202833862815)) (node (lf 3244331) (lf 6494019617145101828134) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 548883) (lf 3473723) (lf 7969786166841337839658) (lf 548883)) (node (lf 14966579355) (lf 1117012563684425818) (lf 14966579355) (lf 14966579355)) (node (lf 12027736550504854511622) (lf 8855256902879259574312) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 123710025179345) (lf 8486529217773582450784) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 614411) (lf 3375481) (lf 614411) (lf 614411)) (node (lf 127004935774371) (lf 819738698689445912) (lf 127004935774371) (lf 127004935774371)) (node (lf 6375989323) (lf 1117015860944044076) (lf 6375989323) (lf 6375989323)) (node (lf 16711983273) (lf 7674512144379207122956) (lf 16711983273) (lf 16711983273))) (node (node (lf 1812111379) (lf 128652189450268) (lf 1812111379) (lf 1812111379)) (node (lf 11879702699) (lf 9150638986443679940632) (lf 11879702699) (lf 11879702699)) (node (lf 48934106488855) (lf 1117018059967332404) (lf 48934106488855) (lf 48934106488855)) (node (lf 1666396739890462770) (lf 7674584206371291693076) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 2214797333) (lf 100064886734902) (lf 2214797333) (lf 2214797333)) (node (lf 32439015923739) (lf 1080976068271767580) (lf 32439015923739) (lf 32439015923739)) (node (lf 122610245066955) (lf 1117009263874179130) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260681) (lf 8191093043734633545754) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597603) (lf 3195211) (lf 7453367415764194721854) (lf 1597603)) (node (lf 15100813471) (lf 1117018061242564708) (lf 15100813471) (lf 15100813471)) (node (lf 1630345) (lf 9371900844932887904296) (lf 1630345) (lf 1630345)) (node (lf 15504007331) (lf 6051198663690790535176) (lf 15504007331) (lf 15504007331))) (node (node (lf 139275) (lf 123154362793995) (lf 139275) (lf 139275)) (node (lf 26940786663433) (lf 7896026202248525037592) (lf 26940786663433) (lf 26940786663433)) (node (lf 53331750412365) (lf 112155286782004) (lf 53331750412365) (lf 53331750412365)) (node (lf 130857656139978) (lf 7010483400919983849484) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 46732801187861) (lf 1008898684568207400) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879702697) (lf 3490021404) (lf 11879702697) (lf 11879702697)) (node (lf 135804653068487) (lf 8043699250522946633782) (lf 135804653068487) (lf 135804653068487)) (node (lf 7986798647) (lf 8191327227616722354196) (lf 7986798647) (lf 7986798647))) (node (node (lf 119307280490633) (lf 1144014370239397942) (lf 119307280490633) (lf 119307280490633)) (node (lf 140200551833759) (lf 1008926169741606940) (lf 140200551833759) (lf 140200551833759)) (node (lf 696397) (lf 8265123241897275113548) (lf 696397) (lf 696397)) (node (lf 3227925) (lf 7453223284083444187168) (lf 3227925) (lf 3227925)))) (node (node (node (lf 10000375941) (lf 3277151) (lf 10000375941) (lf 10000375941)) (node (lf 12013854883) (lf 981868287690506264) (lf 12013854883) (lf 12013854883)) (node (lf 99740291233317385788735498) (lf 9372062974519473537064) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 61029808136231) (lf 6493992579054663139336) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1695883) (lf 1008889888743620632) (lf 1695883) (lf 1695883)) (node (lf 792726454291169416) (lf 8043699234030272217112) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 15101206673) (lf 1080976068271767604) (lf 15101206673) (lf 15101206673)) (node (lf 110621361574202983892762670) (lf 7674755338759085572108) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 47832447000599) (lf 112159514787884) (lf 47832447000599) (lf 47832447000599)) (node (lf 1499191) (lf 123151745187868) (lf 1499191) (lf 1499191)) (node (lf 66526426882073) (lf 8412679167994082541622) (lf 66526426882073) (lf 66526426882073)) (node (lf 16712122584) (lf 7305658333195195957270) (lf 16712122584) (lf 16712122584))) (node (node (lf 85232590831888008332066826) (lf 963886877818667092) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 13624729795) (lf 1117019159478976540) (lf 13624729795) (lf 13624729795)) (node (lf 105784551419033653416149022) (lf 8634040113371674230868) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3277089) (lf 7453232293481722200100) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1122313) (lf 3457387) (lf 1122313) (lf 1122313)) (node (lf 1026913085091496068) (lf 8264898033328603856920) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 5436448843) (lf 1053942375476805676) (lf 5436448843) (lf 5436448843)) (node (lf 135805726941351) (lf 7969903241739952013320) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 3288604689) (lf 100064886702108) (lf 3288604689) (lf 3288604689)) (node (lf 26941055082509) (lf 8043744270026546003992) (lf 26941055082509) (lf 26941055082509)) (node (lf 8043744303020015894674) (lf 1144031961552699444) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8855513644349823500462) (lf 7010456383720266088468) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 6715326495144419672198) (lf 116557292929076) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1107986125593821334) (lf 1116992771199516700) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 136903762043033) (lf 8486529194683838267446) (lf 136903762043033) (lf 136903762043033)) (node (lf 3187075) (lf 7453376400973216923670) (lf 3187075) (lf 3187075))) (node (node (lf 2214846491) (lf 1008923973604081750) (lf 2214846491) (lf 2214846491)) (node (lf 13758931077) (lf 981877083783725096) (lf 13758931077) (lf 13758931077)) (node (lf 140202699612367) (lf 8634112170965712289876) (lf 140202699612367) (lf 140202699612367)) (node (lf 3440941) (lf 7969786164642314584102) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 1138821) (lf 3277119) (lf 7674755355251759988778) (lf 1138821)) (node (lf 1318945) (lf 1026943869403299936) (lf 1318945) (lf 1318945)) (node (lf 15503843527) (lf 1008898681950650408) (lf 15503843527) (lf 15503843527)) (node (lf 123709958062240) (lf 9150621011627589025888) (lf 123709958062240) (lf 123709958062240))) (node (node (lf 1663115) (lf 3473785) (lf 1663115) (lf 1663115)) (node (lf 127005875298467) (lf 963853888912785432) (lf 127005875298467) (lf 127005875298467)) (node (lf 7449862223) (lf 100059450884148) (lf 7449862223) (lf 7449862223)) (node (lf 2039977) (lf 5682272791614206427148) (lf 2039977) (lf 2039977))) (node (node (lf 12013707411) (lf 139647037456412) (lf 12013707411) (lf 12013707411)) (node (lf 11745452199) (lf 92362466721820) (lf 11745452199) (lf 11745452199)) (node (lf 52232641372183) (lf 1117021358502264884) (lf 52232641372183) (lf 52232641372183)) (node (lf 1859795) (lf 6494019607249497178132) (lf 1859795) (lf 1859795))) (node (node (lf 2214797321) (lf 963870384875814966) (lf 2214797321) (lf 2214797321)) (node (lf 1564735) (lf 981901273039798300) (lf 1564735) (lf 1564735)) (node (lf 122060489244874) (lf 1117015860944044090) (lf 122060489244874) (lf 122060489244874)) (node (lf 3195149) (lf 8191102050933888303130) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1409359877) (lf 3178833) (lf 8191264200311683235902) (lf 1409359877)) (node (lf 15100813457) (lf 1144042957541720170) (lf 15100813457) (lf 15100813457)) (node (lf 1777861) (lf 9150566937645734903848) (lf 1777861) (lf 1777861)) (node (lf 1876069) (lf 8781316786604770230280) (lf 1876069) (lf 1876069))) (node (node (lf 385035) (lf 756688309610414104) (lf 385035) (lf 385035)) (node (lf 2751766537) (lf 8486322012608304431128) (lf 2751766537) (lf 2751766537)) (node (lf 12396644407632502292496) (lf 126450682773556) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1071985919098699946) (lf 7453232280287582666764) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 83418980840616371454885892) (lf 1035920282332479528) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 16174686377) (lf 119852807585820) (lf 16174686377) (lf 16174686377)) (node (lf 9076798002144061571270) (lf 8633995060882726027318) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712130775) (lf 7010456384819777716246) (lf 16712130775) (lf 16712130775))) (node (node (lf 972865490711134356) (lf 128652189450298) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 12819243169) (lf 1117012562409111580) (lf 12819243169) (lf 12819243169)) (node (lf 53332690034775) (lf 8486511192379956658252) (lf 53332690034775) (lf 53332690034775)) (node (lf 3227927) (lf 7453250305681208459296) (lf 3227927) (lf 3227927)))) (node (node (node (lf 13221666949) (lf 3375461) (lf 13221666949) (lf 13221666949)) (node (lf 8338730055520019054755) (lf 1053925882802176024) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 120410282221763) (lf 119852807651372) (lf 120410282221763) (lf 120410282221763)) (node (lf 15504007367) (lf 6494001586253917896712) (lf 15504007367) (lf 15504007367))) (node (node (lf 1433759) (lf 1053925885017407512) (lf 1433759) (lf 1433759)) (node (lf 90067113590792198824411146) (lf 8855355973274968883224) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5839167571) (lf 981901273039798324) (lf 5839167571) (lf 5839167571)) (node (lf 140203907735783) (lf 8191327223218675843084) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 84023517546404981246148614) (lf 123154631229484) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 30239992635415) (lf 131948911951900) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526963769369) (lf 8265123229802647207990) (lf 66526963769369) (lf 66526963769369)) (node (lf 1720444884563640382) (lf 8191102048734865047574) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 981871590588432522) (lf 1026937272601968724) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 15235375299) (lf 92362466754600) (lf 15235375299) (lf 15235375299)) (node (lf 123710025195735) (lf 8265123246295321624660) (lf 123710025195735) (lf 123710025195735)) (node (lf 3162407) (lf 7453277329477995986980) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9739988966106397196292) (lf 3285391) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1368103) (lf 8855193843688383250456) (lf 1368103) (lf 1368103)) (node (lf 114912724082885) (lf 981896874993221676) (lf 114912724082885) (lf 114912724082885)) (node (lf 16175128805) (lf 8191327221019652587528) (lf 16175128805) (lf 16175128805))) (node (node (lf 10805715085) (lf 116557561364508) (lf 10805715085) (lf 10805715085)) (node (lf 1351106279510409228) (lf 9150548914451132366872) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 48933972254741) (lf 1053962166686400564) (lf 48933972254741) (lf 48933972254741)) (node (lf 1974385) (lf 6125039689778361270292) (lf 1974385) (lf 1974385))) (node (node (lf 1253401) (lf 119856096297012) (lf 1253401) (lf 1253401)) (node (lf 8120623157) (lf 119852807700508) (lf 8120623157) (lf 8120623157)) (node (lf 16711885013) (lf 8634112154473037873206) (lf 16711885013) (lf 16711885013)) (node (lf 3252619) (lf 8191264178321450680342) (lf 3252619) (lf 3252619))) (node (node (lf 2080595991) (lf 1053959969877868630) (lf 2080595991) (lf 2080595991)) (node (lf 125908377247941) (lf 1053934678895394856) (lf 125908377247941) (lf 125908377247941)) (node (lf 8265145767599913156766) (lf 8634085150467459645526) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3244337) (lf 7969849215037097885734) (lf 3244337) (lf 3244337)))))) (node (node (node (node (node (lf 286725) (lf 3424565) (lf 7674755353052736733222) (lf 286725)) (node (lf 6375858207) (lf 1144031962425442390) (lf 6375858207) (lf 6375858207)) (node (lf 47834057990211) (lf 7527091329569755938856) (lf 47834057990211) (lf 47834057990211)) (node (lf 6510338137) (lf 8412724223781565628506) (lf 6510338137) (lf 6510338137))) (node (node (lf 92919001391241) (lf 3441009) (lf 92919001391241) (lf 92919001391241)) (node (lf 56628540203047) (lf 918817891967926296) (lf 56628540203047) (lf 56628540203047)) (node (lf 114362968211596) (lf 1008922871206674476) (lf 114362968211596) (lf 114362968211596)) (node (lf 16175128745) (lf 6124985642184786214924) (lf 16175128745) (lf 16175128745))) (node (node (lf 14026940553) (lf 123151744991243) (lf 14026940553) (lf 14026940553)) (node (lf 7449485359) (lf 8412724187497681911832) (lf 7449485359) (lf 7449485359)) (node (lf 117112082825364) (lf 1035951066443415604) (lf 117112082825364) (lf 117112082825364)) (node (lf 16175194321) (lf 8781370836397368541204) (lf 16175194321) (lf 16175194321))) (node (node (lf 18143619768329) (lf 126452897726516) (lf 18143619768329) (lf 18143619768329)) (node (lf 8120606761) (lf 954875276826345500) (lf 8120606761) (lf 8120606761)) (node (lf 136904298930329) (lf 9371999931821271629878) (lf 136904298930329) (lf 136904298930329)) (node (lf 3350935) (lf 6125039693076896153626) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335431) (lf 3162439) (lf 7453340386469849055280) (lf 1335431)) (node (lf 10625473221738958618640) (lf 1117015861950873696) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1630405) (lf 8412634124301227360296) (lf 1630405) (lf 1630405)) (node (lf 6913040483) (lf 9150666053121420951658) (lf 6913040483) (lf 6913040483))) (node (node (lf 81000833945388945089052676) (lf 3359103) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8486322024707362447494) (lf 1053925882802372632) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 13893198023) (lf 1008906378532012084) (lf 13893198023) (lf 13893198023)) (node (lf 1630363545429098570) (lf 6272586616372495335436) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 12013756563) (lf 92368305340456) (lf 12013756563) (lf 12013756563)) (node (lf 16040583343) (lf 981877083783626780) (lf 16040583343) (lf 16040583343)) (node (lf 122610110881991) (lf 918834384642457654) (lf 122610110881991) (lf 122610110881991)) (node (lf 8523817079) (lf 7453277320681902964756) (lf 8523817079) (lf 8523817079))) (node (node (lf 84122774184073) (lf 1008906381418037302) (lf 84122774184073) (lf 84122774184073)) (node (lf 96114251522628260181950494) (lf 1080980466318344220) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 794715) (lf 8412670172889455689804) (lf 794715) (lf 794715)) (node (lf 3211535) (lf 7453367395972985421850) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4630618117) (lf 3359063) (lf 8191291228506517274698) (lf 4630618117)) (node (lf 2886000675) (lf 83565836730392) (lf 2886000675) (lf 2886000675)) (node (lf 1712265) (lf 8486529186987256873000) (lf 1712265) (lf 1712265)) (node (lf 15369789637) (lf 7969669054559328321544) (lf 15369789637) (lf 15369789637))) (node (node (lf 1187979) (lf 819738704393715736) (lf 1187979) (lf 1187979)) (node (lf 97318121824393) (lf 1026904284635545624) (lf 97318121824393) (lf 97318121824393)) (node (lf 15101206735) (lf 954875276826345524) (lf 15101206735) (lf 15101206735)) (node (lf 62129856897103) (lf 7674638245168773726220) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 116558434312338) (lf 1116985075893731368) (lf 116558434312338) (lf 116558434312338)) (node (lf 3691421747) (lf 139646432804892) (lf 3691421747) (lf 3691421747)) (node (lf 9076798001593970114710) (lf 8265096208204882935862) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577781975) (lf 7305631311597431685142) (lf 16577781975) (lf 16577781975))) (node (node (lf 17044376608787) (lf 954875280517398604) (lf 17044376608787) (lf 17044376608787)) (node (lf 5033730115) (lf 1080987063388209180) (lf 5033730115) (lf 5033730115)) (node (lf 53332690001951) (lf 9150621000632472748108) (lf 53332690001951) (lf 53332690001951)) (node (lf 3195163) (lf 7674755349754201849888) (lf 3195163) (lf 3195163)))) (node (node (node (lf 188423) (lf 3359079) (lf 188423) (lf 188423)) (node (lf 55528894341157) (lf 756688303771942936) (lf 55528894341157) (lf 55528894341157)) (node (lf 8043708269824413548682) (lf 136347495333932) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16577781959) (lf 7453277314084833198088) (lf 16577781959) (lf 16577781959))) (node (node (lf 1140957193) (lf 92361661317127) (lf 1140957193) (lf 1140957193)) (node (lf 95668988559498) (lf 8265096191712208519192) (lf 95668988559498) (lf 95668988559498)) (node (lf 14295916739) (lf 1080980466318344244) (lf 14295916739) (lf 14295916739)) (node (lf 131407411994799) (lf 7305586274501646270484) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 118207768879251) (lf 136348502523948) (lf 118207768879251) (lf 118207768879251)) (node (lf 105015642742935) (lf 954863182198259740) (lf 105015642742935) (lf 105015642742935)) (node (lf 136903762043093) (lf 9150566945342316298294) (lf 136903762043093) (lf 136903762043093)) (node (lf 140203773386943) (lf 7305703369191469744150) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 2214830107) (lf 1117009265149542484) (lf 2214830107) (lf 2214830107)) (node (lf 11953868503918561476612) (lf 1053934678895329320) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 140202833862871) (lf 8486511196778003169364) (lf 140202833862871) (lf 140202833862871)) (node (lf 3326247) (lf 7969903257133114802212) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 286731) (lf 3277113) (lf 8191327237512327004198) (lf 286731)) (node (lf 14966595743) (lf 1053962168901124186) (lf 14966595743) (lf 14966595743)) (node (lf 12027664488512300269574) (lf 8264961092519480180776) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 53332689952801) (lf 9371954915616207143002) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 106507) (lf 3391859) (lf 106507) (lf 106507)) (node (lf 88859811120685952419553286) (lf 1026904284635430936) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 6376005711) (lf 1008926169741606956) (lf 6376005711) (lf 6376005711)) (node (lf 1974501) (lf 7231790286609372577804) (lf 1974501) (lf 1974501))) (node (node (lf 7674638256168252833928) (lf 126450682527755) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4228243495) (lf 8634112137980363456536) (lf 4228243495) (lf 4228243495)) (node (lf 48934106587207) (lf 1144037459110920244) (lf 48934106587207) (lf 48934106587207)) (node (lf 132507124760752) (lf 7010501419716539875348) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 48929945346057) (lf 136348502523956) (lf 48929945346057) (lf 48929945346057)) (node (lf 1405189058061467672) (lf 1026932871938015260) (lf 1405189058061467672) (lf 1405189058061467672)) (node (lf 6107521051) (lf 1008922871206674490) (lf 6107521051) (lf 6107521051)) (node (lf 3178761) (lf 6125057707475405668378) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597579) (lf 3293511) (lf 7969903263730184568880) (lf 1597579)) (node (lf 10625756950164750401552) (lf 1035953267949748324) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 14027382921) (lf 8265096200508301541416) (lf 14027382921) (lf 14027382921)) (node (lf 15504023779) (lf 7453115184498247565320) (lf 15504023779) (lf 15504023779))) (node (node (lf 918813498284261508) (lf 3473791) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 2751782949) (lf 819738698957897752) (lf 2751782949) (lf 2751782949)) (node (lf 16040714439) (lf 1080963973643681844) (lf 16040714439) (lf 16040714439)) (node (lf 131407411962027) (lf 6051252709085342334988) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 29139004497941) (lf 963862688294420520) (lf 29139004497941) (lf 29139004497941)) (node (lf 11215841098488869093392) (lf 1053934678895296540) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 122609976631495) (lf 1116992771199549494) (lf 122609976631495) (lf 122609976631495)) (node (lf 8523800679) (lf 7674728321559367811092) (lf 8523800679) (lf 8523800679))) (node (node (lf 119307280507017) (lf 1116992772206690358) (lf 119307280507017) (lf 119307280507017)) (node (lf 17114325167) (lf 1008923970718318620) (lf 17114325167) (lf 17114325167)) (node (lf 794709) (lf 9150539935839179931724) (lf 794709) (lf 794709)) (node (lf 3326223) (lf 8191264180520473935898) (lf 3326223) (lf 3326223)))) (node (node (node (lf 9463472261) (lf 3162463) (lf 9463472261) (lf 9463472261)) (node (lf 12013838499) (lf 918817891967795224) (lf 12013838499) (lf 12013838499)) (node (lf 58829979623499) (lf 9371981909726180720680) (lf 58829979623499) (lf 58829979623499)) (node (lf 125909249589412) (lf 7453205256490795139080) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 1695889) (lf 963853892469833752) (lf 1695889) (lf 1695889)) (node (lf 11879653541) (lf 1143997876692008984) (lf 11879653541) (lf 11879653541)) (node (lf 123709085556881) (lf 1026932871938015284) (lf 123709085556881) (lf 123709085556881)) (node (lf 69826438291535) (lf 7453367388276404027404) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1237015) (lf 100059182366731) (lf 1237015) (lf 1237015)) (node (lf 12282388627) (lf 116553870114844) (lf 12282388627) (lf 12282388627)) (node (lf 48934106603545) (lf 9371900852629469298742) (lf 48934106603545) (lf 48934106603545)) (node (lf 2039929) (lf 7305649325995941199894) (lf 2039929) (lf 2039929))) (node (node (lf 32437673615379) (lf 1080976070084001868) (lf 32437673615379) (lf 32437673615379)) (node (lf 13624713411) (lf 1053967664244621340) (lf 13624713411) (lf 13624713411)) (node (lf 69825364418639) (lf 8043744303011894837332) (lf 69825364418639) (lf 69825364418639)) (node (lf 3178785) (lf 6494001601647080685604) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1237127) (lf 3359083) (lf 1237127) (lf 1237127)) (node (lf 125905424130181) (lf 7822176175558769311768) (lf 125905424130181) (lf 125905424130181)) (node (lf 8634058124478159274122) (lf 1008906378532012076) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 131407143526567) (lf 7453376393276635529224) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 2214731785) (lf 9060122652) (lf 2214731785) (lf 2214731785)) (node (lf 26941055131685) (lf 8855392002071987912728) (lf 26941055131685) (lf 26941055131685)) (node (lf 14430134419) (lf 1026938369496236084) (lf 14430134419) (lf 14430134419)) (node (lf 140203773452463) (lf 6051225691885624573972) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 100615985488019) (lf 9060171828) (lf 100615985488019) (lf 100615985488019)) (node (lf 855784546461073558) (lf 1026920777309929500) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 123709622509721) (lf 8855446061760190873654) (lf 123709622509721) (lf 123709622509721)) (node (lf 140203706269886) (lf 8191210135125922136086) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 2214830093) (lf 981902375839809622) (lf 2214830093) (lf 2214830093)) (node (lf 125908377182403) (lf 918826688061014056) (lf 125908377182403) (lf 125908377182403)) (node (lf 122610245099727) (lf 9371954912317672259668) (lf 122610245099727) (lf 122610245099727)) (node (lf 3260715) (lf 7010528451209908797478) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 548899) (lf 3162431) (lf 7453340383171314171946) (lf 548899)) (node (lf 12819095703) (lf 1144034160575987719) (lf 12819095703) (lf 12819095703)) (node (lf 98531217821735768159698950) (lf 9150404808059149271080) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 123710025179297) (lf 8634103170363527299168) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 1155211) (lf 3408249) (lf 1155211) (lf 1155211)) (node (lf 100617059377319) (lf 83566776451096) (lf 100617059377319) (lf 100617059377319)) (node (lf 7449731147) (lf 1144037459110920236) (lf 7449731147) (lf 7449731147)) (node (lf 1876137) (lf 7969660049559096819724) (lf 1876137) (lf 1876137))) (node (node (lf 1812127763) (lf 131950724382748) (lf 1812127763) (lf 1812127763)) (node (lf 11879702695) (lf 9150666008041444212760) (lf 11879702695) (lf 11879702695)) (node (lf 52232641470535) (lf 1053968763756265524) (lf 52232641470535) (lf 52232641470535)) (node (lf 2023651) (lf 7969732111551181389844) (lf 2023651) (lf 2023651))) (node (node (lf 1677893641) (lf 918834388870463542) (lf 1677893641) (lf 1677893641)) (node (lf 1414164371814629418) (lf 1117004865827602460) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 122610245066907) (lf 1008923970718318650) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293449) (lf 6272640667264605274138) (lf 3293449) (lf 3293449)))) (node (node (node (lf 7158066364012550996100) (lf 3244363) (lf 7453376422963449479230) (lf 7158066364012550996100)) (node (lf 10805780625) (lf 1144039659006836836) (lf 10805780625) (lf 10805780625)) (node (lf 14564335813) (lf 8265105207707556298792) (lf 14564335813) (lf 14564335813)) (node (lf 15772442819) (lf 6124985639985762959368) (lf 15772442819) (lf 15772442819))) (node (node (lf 253969) (lf 83571943637016) (lf 253969) (lf 253969)) (node (lf 2751782921) (lf 8043600154838469885976) (lf 2751782921) (lf 2751782921)) (node (lf 62127843434573) (lf 116553870164020) (lf 62127843434573) (lf 62127843434573)) (node (lf 130857656139946) (lf 7453205258689818394636) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 83417800140907063963435012) (lf 1008898684836642856) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 132503030849705) (lf 100059182366748) (lf 132503030849705) (lf 132503030849705)) (node (lf 122609976533143) (lf 8265060179407863906358) (lf 122609976533143) (lf 122609976533143)) (node (lf 7986667575) (lf 5903651740395191353366) (lf 7986667575) (lf 7986667575))) (node (node (lf 119307817394313) (lf 123154362794042) (lf 119307817394313) (lf 119307817394313)) (node (lf 1144019320927797406) (lf 1026940568519524380) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 696349) (lf 8412697194487219961932) (lf 696349) (lf 696349)) (node (lf 3277077) (lf 8191093047033168429088) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11074117765) (lf 3318163) (lf 11074117765) (lf 11074117765)) (node (lf 15235080355) (lf 1008889885857382424) (lf 15235080355) (lf 15235080355)) (node (lf 113813212455107) (lf 100059182432300) (lf 113813212455107) (lf 113813212455107)) (node (lf 13208400242012121219142) (lf 7010501413119470108680) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 1302663) (lf 1026904286984699928) (lf 1302663) (lf 1302663)) (node (lf 1400875) (lf 8265060162915189489688) (lf 1400875) (lf 1400875)) (node (lf 16174948497) (lf 1117004865827602484) (lf 16174948497) (lf 16174948497)) (node (lf 140203907735787) (lf 7969903243938975268876) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 47830836371475) (lf 116557561364524) (lf 47830836371475) (lf 47830836371475)) (node (lf 4228309031) (lf 125351036878876) (lf 4228309031) (lf 4228309031)) (node (lf 66526963769429) (lf 8486466144289054965814) (lf 66526963769429) (lf 66526963769429)) (node (lf 2089087) (lf 7453232285785140805654) (lf 2089087) (lf 2089087))) (node (node (lf 85232590957989897410068490) (lf 981901276328181844) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 14161600707) (lf 1117021358502264860) (lf 14161600707) (lf 14161600707)) (node (lf 105785658228184424664121374) (lf 8855401042256591503444) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3293473) (lf 7453250307880231714852) (lf 3293473) (lf 3293473)))) (node (node (node (lf 22541666164741) (lf 3162479) (lf 22541666164741) (lf 22541666164741)) (node (lf 1026913085091496068) (lf 8412471985918548705304) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 44535388921869) (lf 1080963973643681836) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407143297191) (lf 8191264170624869285896) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 5436088337) (lf 9060171804) (lf 5436088337) (lf 5436088337)) (node (lf 1351106279510458404) (lf 8265105198911463276568) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1744981) (lf 1008926169741606964) (lf 1744981) (lf 1744981)) (node (lf 9372026984762365821102) (lf 7453178241490100633620) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 7895918115861830975622) (lf 116557561364532) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1107989974220062870) (lf 1144014369366392860) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 15101272277) (lf 8855464076158700388406) (lf 15101272277) (lf 15101272277)) (node (lf 3195139) (lf 8191246163922941165590) (lf 3195139) (lf 3195139))) (node (node (lf 2214846487) (lf 1026938371845161046) (lf 2214846487) (lf 2214846487)) (node (lf 15369674949) (lf 1008898681950601256) (lf 15369674949) (lf 15369674949)) (node (lf 140202699612319) (lf 9150621005030519259220) (lf 140202699612319) (lf 140202699612319)) (node (lf 3522861) (lf 8781442903887011250214) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1204357) (lf 3309887) (lf 7969903260431649685546) (lf 1204357)) (node (lf 53328528793629) (lf 1026943869671735392) (lf 53328528793629) (lf 53328528793629)) (node (lf 15503909063) (lf 1116985074618155048) (lf 15503909063) (lf 15503909063)) (node (lf 123709957996704) (lf 9150639026026098540640) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 1155085) (lf 3539321) (lf 1155085) (lf 1155085)) (node (lf 127005875364007) (lf 981868287690702872) (lf 127005875364007) (lf 127005875364007)) (node (lf 14027448523) (lf 918834384642424884) (lf 14027448523) (lf 14027448523)) (node (lf 1117024664420122792) (lf 6272568601973985820684) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 14161191059) (lf 139647305891868) (lf 14161191059) (lf 14161191059)) (node (lf 12819226795) (lf 819747494782369820) (lf 12819226795) (lf 12819226795)) (node (lf 103367511432038939215151126) (lf 1144042956669141044) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1859763) (lf 7453250299084138692628) (lf 1859763) (lf 1859763))) (node (node (lf 48930482233353) (lf 963870385144250422) (lf 48930482233353) (lf 48930482233353)) (node (lf 69823216705591) (lf 1008922871206674460) (lf 69823216705591) (lf 69823216705591)) (node (lf 122060489244826) (lf 1144039658134208570) (lf 122060489244826) (lf 122060489244826)) (node (lf 3244301) (lf 7010528444612839030810) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2483101701) (lf 3211601) (lf 8781560010671462629438) (lf 2483101701)) (node (lf 1008894837821472912) (lf 1117024658043895920) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 14564237449) (lf 8412724196293774934056) (lf 14564237449) (lf 14564237449)) (node (lf 195719848542276) (lf 5903633718300100444168) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 385055) (lf 83572212203544) (lf 385055) (lf 385055)) (node (lf 3288670217) (lf 8633895965198249279512) (lf 3288670217) (lf 3288670217)) (node (lf 12396716465226540220432) (lf 128649974464564) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 1957999) (lf 7010528436916257636364) (lf 1957999) (lf 1957999))) (node (node (lf 117108257235091) (lf 1035920282600914984) (lf 117108257235091) (lf 117108257235091)) (node (lf 132503030800529) (lf 123151745122332) (lf 132503030800529) (lf 132503030800529)) (node (lf 8191327264458147414166) (lf 8855355989767643299894) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16712130743) (lf 7453178242589612261398) (lf 16712130743) (lf 16712130743))) (node (node (lf 972861642219094152) (lf 131950724382778) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1450145) (lf 1144034160575987740) (lf 1450145) (lf 1450145)) (node (lf 53332690034767) (lf 8855446073854818779212) (lf 53332690034767) (lf 53332690034767)) (node (lf 3277079) (lf 7453277327278972731424) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13221798021) (lf 3391845) (lf 13221798021) (lf 13221798021)) (node (lf 1351717) (lf 1080947480969052184) (lf 1351717) (lf 1351717)) (node (lf 129206375243971) (lf 123151745187884) (lf 129206375243971) (lf 129206375243971)) (node (lf 15504007335) (lf 7453232278088559411208) (lf 15504007335) (lf 15504007335))) (node (node (lf 1695903) (lf 1080947482513244184) (lf 1695903) (lf 1695903)) (node (lf 90068884478223274941366282) (lf 9150503878454858579992) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5704933443) (lf 1008922871206674484) (lf 5704933443) (lf 5704933443)) (node (lf 140203907735759) (lf 5682272796012252938260) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 84023517546408279848181766) (lf 125353386082348) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 34638307581975) (lf 136347495333916) (lf 34638307581975) (lf 34638307581975)) (node (lf 12691792317210438565912) (lf 8412697182392592056374) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 1720444884563509310) (lf 8781397859094644441110) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 119857371897994) (lf 1035944471588290644) (lf 119857371897994) (lf 119857371897994)) (node (lf 1613893) (lf 819747494782402600) (lf 1613893) (lf 1613893)) (node (lf 123710025195727) (lf 8486484175180238897236) (lf 123710025195727) (lf 123710025195727)) (node (lf 3211559) (lf 7969786163542802956324) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9740061023700435124228) (lf 3309935) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 56627600613411) (lf 9150341748868272947224) (lf 56627600613411) (lf 56627600613411)) (node (lf 114912724033677) (lf 1008918473160097836) (lf 114912724033677) (lf 114912724033677)) (node (lf 1892581) (lf 5534689831825006821388) (lf 1892581) (lf 1892581))) (node (node (lf 11879456909) (lf 117656804573212) (lf 11879456909) (lf 11879456909)) (node (lf 1433647) (lf 9371909843336049639448) (lf 1433647) (lf 1433647)) (node (lf 5704818709) (lf 1080983764853276724) (lf 5704818709) (lf 5704818709)) (node (lf 62129856716849) (lf 6272613642368306118676) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 18143619768341) (lf 123154362794036) (lf 18143619768341) (lf 18143619768341)) (node (lf 3691323417) (lf 123151745237020) (lf 3691323417) (lf 3691323417)) (node (lf 14564368537) (lf 8855473083357955145782) (lf 14564368537) (lf 14564368537)) (node (lf 3260675) (lf 8191291199919214952470) (lf 3260675) (lf 3260675))) (node (node (lf 4228112411) (lf 1080981567373705302) (lf 4228112411) (lf 4228112411)) (node (lf 117111747289221) (lf 1080956277062271016) (lf 117111747289221) (lf 117111747289221)) (node (lf 9371954918371161129118) (lf 8855446079352376918102) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3260721) (lf 8191210143922015158310) (lf 3260721) (lf 3260721)))))) (node (node (node (node (node (lf 548869) (lf 3473717) (lf 7969903258232626429990) (lf 548869)) (node (lf 10805829787) (lf 1008926172358901850) (lf 10805829787) (lf 10805829787)) (node (lf 56630151012419) (lf 7822239234749645635624) (lf 56630151012419) (lf 56630151012419)) (node (lf 6510338129) (lf 8486511200076538052698) (lf 6510338129) (lf 6510338129))) (node (node (lf 10268844169) (lf 3457393) (lf 10268844169) (lf 10268844169)) (node (lf 88858040197222780681601030) (lf 954846689523761176) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1695823) (lf 1035944469373550636) (lf 1695823) (lf 1695823)) (node (lf 2040039) (lf 6272559594774731063308) (lf 2040039) (lf 2040039))) (node (node (lf 11879587985) (lf 123154631229468) (lf 11879587985) (lf 11879587985)) (node (lf 3154468903) (lf 9150593950447406153752) (lf 3154468903) (lf 3154468903)) (node (lf 118761551593620) (lf 1053965465221333044) (lf 118761551593620) (lf 118761551593620)) (node (lf 16175194289) (lf 6125057704176870785044) (lf 16175194289) (lf 16175194289))) (node (node (lf 2214797335) (lf 128651921014836) (lf 2214797335) (lf 2214797335)) (node (lf 8120606745) (lf 963882476215304220) (lf 8120606745) (lf 8120606745)) (node (lf 16711884953) (lf 1008918473160097850) (lf 16711884953) (lf 16711884953)) (node (lf 3449251) (lf 6272613645666841002010) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1597575) (lf 3211591) (lf 7453367408067613327408) (lf 1597575)) (node (lf 87046200935750735069642768) (lf 1117015862219309152) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 13356277897) (lf 8486421100596199784488) (lf 13356277897) (lf 13356277897)) (node (lf 7181475939) (lf 9372063010803357253738) (lf 7181475939) (lf 7181475939))) (node (node (lf 81000834017446539126980612) (lf 3383707) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8486322024707295297670) (lf 1080947480969248792) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14966972619) (lf 1026920777309929524) (lf 14966972619) (lf 14966972619)) (node (lf 1630363545429098538) (lf 7010456379322219577356) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 14161240211) (lf 918826692020633640) (lf 14161240211) (lf 14161240211)) (node (lf 1450033) (lf 1008898681950502940) (lf 1450033) (lf 1450033)) (node (lf 122610110881943) (lf 1008906378532044854) (lf 122610110881943) (lf 122610110881943)) (node (lf 8121147495) (lf 7969786154746709934100) (lf 8121147495) (lf 8121147495))) (node (node (lf 119307280507029) (lf 1035927978913873974) (lf 119307280507029) (lf 119307280507029)) (node (lf 12819292335) (lf 1117009263874179100) (lf 12819292335) (lf 12819292335)) (node (lf 745557) (lf 8486457149184428113996) (lf 745557) (lf 745557)) (node (lf 3244303) (lf 7453376403172240179226) (lf 3244303) (lf 3244303)))) (node (node (node (lf 2483200005) (lf 3490135) (lf 8781587038866296668234) (lf 2483200005)) (node (lf 3422904355) (lf 83566373601304) (lf 3422904355) (lf 3422904355)) (node (lf 1777801) (lf 8634103139577201721384) (lf 1777801) (lf 1777801)) (node (lf 15369789605) (lf 8191029983444245594120) (lf 15369789605) (lf 15369789605))) (node (node (lf 1187975) (lf 954846692946640920) (lf 1187975) (lf 1187975)) (node (lf 11879653543) (lf 1035911484024504344) (lf 11879653543) (lf 11879653543)) (node (lf 15101206733) (lf 963882476215304244) (lf 15101206733) (lf 15101206733)) (node (lf 69826572574767) (lf 7969786150348663422988) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 954846693886673028) (lf 1144006673389568040) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 3959857203) (lf 100059182432284) (lf 3959857203) (lf 3959857203)) (node (lf 1777753) (lf 8412670160794827784246) (lf 1777753) (lf 1777753)) (node (lf 16577781943) (lf 7453205264187376533526) (lf 16577781943) (lf 16577781943))) (node (node (lf 32437673631771) (lf 981896878281670732) (lf 32437673631771) (lf 32437673631771)) (node (lf 5033746499) (lf 1117015860944044060) (lf 5033746499) (lf 5033746499)) (node (lf 52232909938767) (lf 9150639015030982262860) (lf 52232909938767) (lf 52232909938767)) (node (lf 3244315) (lf 7969903254934091546656) (lf 3244315) (lf 3244315)))) (node (node (node (lf 319495) (lf 3408231) (lf 319495) (lf 319495)) (node (lf 88253503491431971867082756) (lf 6715371531134182948888) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8634004080183119200394) (lf 139646432870444) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16577781927) (lf 7969786148149640167432) (lf 16577781927) (lf 16577781927))) (node (node (lf 2214731789) (lf 92368305192988) (lf 2214731789) (lf 2214731789)) (node (lf 1053937981793255562) (lf 8412670144302153367576) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14295916691) (lf 1117009263874179124) (lf 14295916691) (lf 14295916691)) (node (lf 140203773485263) (lf 7453160227091591118868) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 100615985504407) (lf 136348770959404) (lf 100615985504407) (lf 100615985504407)) (node (lf 135802505322663) (lf 963870381587218460) (lf 135802505322663) (lf 135802505322663)) (node (lf 119311441764505) (lf 9371927874227233570870) (lf 119311441764505) (lf 119311441764505)) (node (lf 140204243271902) (lf 7453277321781414592534) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 15944730714125) (lf 1144030862645379156) (lf 15944730714125) (lf 15944730714125)) (node (lf 14295802051) (lf 1116985074618040360) (lf 14295802051) (lf 14295802051)) (node (lf 123710025162911) (lf 8634085149367948017748) (lf 123710025162911) (lf 123710025162911)) (node (lf 3162411) (lf 8191264186018032074788) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 548875) (lf 3359035) (lf 8781650069469870669862) (lf 548875)) (node (lf 10671579287) (lf 1080983766665396314) (lf 10671579287) (lf 10671579287)) (node (lf 12027736546106338197510) (lf 8412535045109425029160) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 6510288977) (lf 9150612001129799385178) (lf 6510288977) (lf 6510288977))) (node (node (lf 221195) (lf 3473779) (lf 221195) (lf 221195)) (node (lf 88859811120685952352403462) (lf 1116976278525018136) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7449747535) (lf 1026943867054456876) (lf 7449747535) (lf 7449747535)) (node (lf 16175112361) (lf 7305577262904345001996) (lf 16175112361) (lf 16175112361))) (node (node (lf 1204243) (lf 128649974218759) (lf 1204243) (lf 1204243)) (node (lf 7449468967) (lf 8855473066865280729112) (lf 7449468967) (lf 7449468967)) (node (lf 52232775721031) (lf 1053967664244621364) (lf 52232775721031) (lf 52232775721031)) (node (lf 974947) (lf 7305649324896429572116) (lf 974947) (lf 974947))) (node (node (lf 5972893719) (lf 136348770959412) (lf 5972893719) (lf 5972893719)) (node (lf 34638576115755) (lf 1035940071326973980) (lf 34638576115755) (lf 34638576115755)) (node (lf 52232909905995) (lf 1035944469373550650) (lf 52232909905995) (lf 52232909905995)) (node (lf 3211529) (lf 6493992588950267789338) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1335443) (lf 3342663) (lf 8191264192615101841456) (lf 1335443)) (node (lf 10805829785) (lf 1053967666459263076) (lf 10805829785) (lf 10805829785)) (node (lf 1777863) (lf 8412670153098246389800) (lf 1777863) (lf 1777863)) (node (lf 15772459235) (lf 5534689829625983565832) (lf 15772459235) (lf 15772459235))) (node (node (lf 112159850864778) (lf 3506559) (lf 112159850864778) (lf 112159850864778)) (node (lf 22542605918217) (lf 7527091320773662916632) (lf 22542605918217) (lf 22542605918217)) (node (lf 16040845519) (lf 1116992771199516724) (lf 16040845519) (lf 16040845519)) (node (lf 131407411765419) (lf 6125039685380314759180) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 46731190542357) (lf 963862688562855976) (lf 46731190542357) (lf 46731190542357)) (node (lf 91882494582086001678942224) (lf 1080956277062172700) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 122609976631447) (lf 1144014369366425654) (lf 122609976631447) (lf 122609976631447)) (node (lf 8523800663) (lf 8191246162823429537812) (lf 8523800663) (lf 8523800663))) (node (node (lf 88520954912905) (lf 1116992772475125814) (lf 88520954912905) (lf 88520954912905)) (node (lf 17114325151) (lf 1035945568885194780) (lf 17114325151) (lf 17114325151)) (node (lf 794701) (lf 9371900864724097204300) (lf 794701) (lf 794701)) (node (lf 3178773) (lf 8781559990880253329434) (lf 3178773) (lf 3178773)))) (node (node (node (lf 10000343173) (lf 3211615) (lf 10000343173) (lf 10000343173)) (node (lf 15235063971) (lf 954846689523630104) (lf 15235063971) (lf 15235063971)) (node (lf 99739700883462732043010058) (lf 9150638995239772962856) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1892455) (lf 8191075019440519381000) (lf 1892455) (lf 1892455))) (node (node (lf 1302667) (lf 981868290979348504) (lf 1302667) (lf 1302667)) (node (lf 11342749833) (lf 7822338305145354944536) (lf 11342749833) (lf 11342749833)) (node (lf 132505178579089) (lf 1035940071326974004) (lf 132505178579089) (lf 132505178579089)) (node (lf 110620845065368920025317422) (lf 7453376395475658784780) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 30238650343447) (lf 100064886702124) (lf 30238650343447) (lf 30238650343447)) (node (lf 3557072917) (lf 117653515960348) (lf 3557072917) (lf 3557072917)) (node (lf 66526963769431) (lf 8043744286519220420662) (lf 66526963769431) (lf 66526963769431)) (node (lf 206716307161176) (lf 7453223278585886048278) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 50031738740763) (lf 1117004867103031372) (lf 50031738740763) (lf 50031738740763)) (node (lf 14161584323) (lf 1117018059967332380) (lf 14161584323) (lf 14161584323)) (node (lf 69825364418591) (lf 8265105231896812109908) (lf 69825364418591) (lf 69825364418591)) (node (lf 3211553) (lf 7010510435711887654948) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1368199) (lf 3391851) (lf 1368199) (lf 1368199)) (node (lf 92370051022980) (lf 7895963151853741735960) (lf 92370051022980) (lf 92370051022980)) (node (lf 1679437) (lf 1026920777309929516) (lf 1679437) (lf 1679437)) (node (lf 127008828350631) (lf 8191246156226359771144) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 3288473609) (lf 9328558108) (lf 3288473609) (lf 3288473609)) (node (lf 26941055131661) (lf 9150539907251877609496) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698569923) (lf 1053959967663112244) (lf 14698569923) (lf 14698569923)) (node (lf 9372026984762366017742) (lf 6125012668180596998164) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 118209782145171) (lf 9328607284) (lf 118209782145171) (lf 118209782145171)) (node (lf 1107989974220161190) (lf 1035927976698888220) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 16711885015) (lf 9150593966940080570422) (lf 16711885015) (lf 16711885015)) (node (lf 1148553160883421374) (lf 8781505945485701529622) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 1946329101) (lf 1008923973335646294) (lf 1946329101) (lf 1946329101)) (node (lf 14295867589) (lf 954855485616848936) (lf 14295867589) (lf 14295867589)) (node (lf 140202699612375) (lf 8486529211176512684116) (lf 140202699612375) (lf 140202699612375)) (node (lf 3309867) (lf 7453250308979743342630) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211583) (lf 7453367404769078444074) (lf 77978150488493595035746308)) (node (lf 14966579351) (lf 1144034161180262490) (lf 14966579351) (lf 14966579351)) (node (lf 14430036163) (lf 9371765736944066543656) (lf 14430036163) (lf 14430036163)) (node (lf 123710025113761) (lf 9150612004428334268512) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 1269899) (lf 3424633) (lf 1269899) (lf 1269899)) (node (lf 127005875314855) (lf 918817891967991832) (lf 127005875314855) (lf 127005875314855)) (node (lf 6375989319) (lf 1035953265466703916) (lf 6375989319) (lf 6375989319)) (node (lf 2040049) (lf 8191020978444014092300) (lf 2040049) (lf 2040049))) (node (node (lf 10134659219) (lf 136348502523932) (lf 10134659219) (lf 10134659219)) (node (lf 12819243183) (lf 9372062965723380514840) (lf 12819243183) (lf 12819243183)) (node (lf 47834326425623) (lf 1117019159478976564) (lf 47834326425623) (lf 47834326425623)) (node (lf 2023635) (lf 8191093040436098662420) (lf 2023635) (lf 2023635))) (node (node (lf 48929945329673) (lf 954863185621057590) (lf 48929945329673) (lf 48929945329673)) (node (lf 1414164371814629402) (lf 1144026463994478620) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 122610245001371) (lf 1008926169741606970) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326217) (lf 7010510430214329516058) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1089541) (lf 3260747) (lf 7674755366246876266558) (lf 1089541)) (node (lf 123705863905425) (lf 1117019160485757030) (lf 123705863905425) (lf 123705863905425)) (node (lf 1712325) (lf 9150548923247225389096) (lf 1712325) (lf 1712325)) (node (lf 15772442787) (lf 7453151213295266594824) (lf 15772442787) (lf 15772442787))) (node (node (lf 385041) (lf 83572212072472) (lf 385041) (lf 385041)) (node (lf 3288670245) (lf 8264961083723387158552) (lf 3288670245) (lf 3288670245)) (node (lf 62128917192783) (lf 119852807700532) (lf 62128917192783) (lf 62128917192783)) (node (lf 130857655943338) (lf 7453223273088327909388) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 83418980732527781374738436) (lf 1026913083077722152) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16174686383) (lf 112155286667292) (lf 16174686383) (lf 16174686383)) (node (lf 135804653068439) (lf 8412634131997808754742) (lf 135804653068439) (lf 135804653068439)) (node (lf 17114800375) (lf 6051225692985136201750) (lf 17114800375) (lf 17114800375))) (node (node (lf 720660063086346376) (lf 125353654517818) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1564849) (lf 1035947767908483100) (lf 1564849) (lf 1564849)) (node (lf 630813) (lf 9150566957436944203852) (lf 630813) (lf 630813)) (node (lf 3162391) (lf 7010510433512864399392) (lf 3162391) (lf 3162391)))) (node (node (node (lf 13221601413) (lf 3342687) (lf 13221601413) (lf 13221601413)) (node (lf 12013887651) (lf 1026904284635299864) (lf 12013887651) (lf 12013887651)) (node (lf 120410416455883) (lf 112155286732844) (lf 120410416455883) (lf 120410416455883)) (node (lf 13208400242012121219110) (lf 7453223270889304653832) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1433735) (lf 1026904287253135384) (lf 1433735) (lf 1433735)) (node (lf 32438747504683) (lf 8412634115505134338072) (lf 32438747504683) (lf 32438747504683)) (node (lf 132506252353681) (lf 1144026463994478644) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507192090831) (lf 8191264172823892541452) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 84022336846697872777953286) (lf 117657073008684) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4228309015) (lf 126450682724380) (lf 4228309015) (lf 4228309015)) (node (lf 53332287332377) (lf 8634040096878999814198) (lf 53332287332377) (lf 53332287332377)) (node (lf 69826438225983) (lf 7674593214670058078230) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 120407194820755) (lf 1008922873824018516) (lf 120407194820755) (lf 120407194820755)) (node (lf 15235342531) (lf 1117024657037197340) (lf 15235342531) (lf 15235342531)) (node (lf 105785658228184424395685918) (lf 9150548947436481200212) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3195173) (lf 7969759141945038684196) (lf 3195173) (lf 3195173)))) (node (node (node (lf 22541666230281) (lf 3244399) (lf 22541666230281) (lf 22541666230281)) (node (lf 125355399856260) (lf 8486258962213521129496) (lf 125355399856260) (lf 125355399856260)) (node (lf 42336231399437) (lf 1116992771199516716) (lf 42336231399437) (lf 42336231399437)) (node (lf 135805189808295) (lf 8781559980984648679432) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 5436219409) (lf 112159246352412) (lf 5436219409) (lf 5436219409)) (node (lf 1351106279510458380) (lf 8412679151501408124952) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 5704933445) (lf 1026940568519524404) (lf 5704933445) (lf 5704933445)) (node (lf 9372026984762097385646) (lf 8781343814799604269076) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 7896026205551489900678) (lf 117656804573236) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 3691421737) (lf 112155286781980) (lf 3691421737) (lf 3691421737)) (node (lf 136904298930389) (lf 9150611981338590085174) (lf 136904298930389) (lf 136904298930389)) (node (lf 3219847) (lf 8781541974282720559126) (lf 3219847) (lf 3219847))) (node (node (lf 4228128799) (lf 1026938372113596502) (lf 4228128799) (lf 4228128799)) (node (lf 14295801989) (lf 1026913080728518696) (lf 14295801989) (lf 14295801989)) (node (lf 140202699579599) (lf 9150639019429028773972) (lf 140202699579599) (lf 140202699579599)) (node (lf 3178801) (lf 7305766428382346068006) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1335429) (lf 3350935) (lf 8191264189316566958122) (lf 1335429)) (node (lf 53328528777241) (lf 1035951068658057312) (lf 53328528777241) (lf 53328528777241)) (node (lf 8486466157489704943750) (lf 7822338313941447966760) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1013431976446263456) (lf 9150639029324633423974) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 24740957888517) (lf 3187075) (lf 24740957888517) (lf 24740957888517)) (node (lf 6715398561535624495238) (lf 1008889885857579032) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14027448519) (lf 954863182198259764) (lf 14027448519) (lf 14027448519)) (node (lf 1925227) (lf 7453160222693544607756) (lf 1925227) (lf 1925227))) (node (node (lf 10403111059) (lf 92368036855848) (lf 10403111059) (lf 10403111059)) (node (lf 16040452267) (lf 92362869375004) (lf 16040452267) (lf 16040452267)) (node (lf 122610110882003) (lf 1117024657037197364) (lf 122610110882003) (lf 122610110882003)) (node (lf 1728691) (lf 7674611227969055965204) (lf 1728691) (lf 1728691))) (node (node (lf 5972959257) (lf 981884783385329718) (lf 5972959257) (lf 5972959257)) (node (lf 11732412989545260630046) (lf 1026937269984591900) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 122060489179290) (lf 7896161338824648720460) (lf 122060489179290) (lf 122060489179290)) (node (lf 3260685) (lf 7453250302382673575962) (lf 3260685) (lf 3260685)))) (node (node (node (lf 4630585349) (lf 3244369) (lf 8191327255104513048646) (lf 4630585349)) (node (lf 1335331) (lf 1144050653854679160) (lf 1335331) (lf 1335331)) (node (lf 1613961) (lf 8855446054063609479208) (lf 1613961) (lf 1613961)) (node (lf 195719848542244) (lf 6124994647185017716744) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 647199) (lf 83571943833624) (lf 647199) (lf 647199)) (node (lf 97318121824421) (lf 8855256894083166552088) (lf 97318121824421) (lf 97318121824421)) (node (lf 12396716473473078771728) (lf 131948912001076) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 62129856929895) (lf 7453250294686092181516) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 117108257235077) (lf 1053934681110429736) (lf 117108257235077) (lf 117108257235077)) (node (lf 16174686353) (lf 125351036813340) (lf 16174686353) (lf 16174686353)) (node (lf 9076798002144061571222) (lf 9150503894947532996662) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17114783975) (lf 8191048005539336503318) (lf 17114783975) (lf 17114783975))) (node (node (lf 972865490711134344) (lf 136348502523962) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 12752126112) (lf 1026943867054456860) (lf 12752126112) (lf 12752126112)) (node (lf 69825498701915) (lf 9150593979034708475980) (lf 69825498701915) (lf 69825498701915)) (node (lf 3293463) (lf 7453340377673756033056) (lf 3293463) (lf 3293463)))) (node (node (node (lf 7231862348606289805445) (lf 3424613) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 29140078370853) (lf 1116976278524887064) (lf 29140078370853) (lf 29140078370853)) (node (lf 129207314784459) (lf 125351036878892) (lf 129207314784459) (lf 129207314784459)) (node (lf 16577847527) (lf 7969741112153366380552) (lf 16577847527) (lf 16577847527))) (node (node (lf 1695919) (lf 1116976279532273688) (lf 1695919) (lf 1695919)) (node (lf 90068884532267570048622602) (lf 9371864807339775852568) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 6107619411) (lf 1026937269984591924) (lf 6107619411) (lf 6107619411)) (node (lf 140203907735727) (lf 5903633724897170210836) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 84023517546408279781031942) (lf 126453166161964) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015642841255) (lf 139646432870428) (lf 105015642841255) (lf 105015642841255)) (node (lf 12691900403601495457816) (lf 8486484158687564480566) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 140204310388959) (lf 7010528442413815775254) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 981871590588432522) (lf 1035944469373550603) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 46734412128323) (lf 963862685005742120) (lf 46734412128323) (lf 46734412128323)) (node (lf 140202833862875) (lf 8855419056655101018196) (lf 140202833862875) (lf 140202833862875)) (node (lf 3227943) (lf 7453340379872779288612) (lf 3227943) (lf 3227943)))) (node (node (node (lf 9740061028098481635332) (lf 3342703) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 56628003282983) (lf 9371702677753190219800) (lf 56628003282983) (lf 56628003282983)) (node (lf 114362968260804) (lf 1117004865827602476) (lf 114362968260804) (lf 114362968260804)) (node (lf 15504023721) (lf 5682263784414951669772) (lf 15504023721) (lf 15504023721))) (node (node (lf 14026940557) (lf 117657073008668) (lf 14026940557) (lf 14026940557)) (node (lf 3288719403) (lf 8265123213309972791320) (lf 3288719403) (lf 3288719403)) (node (lf 117112149942421) (lf 1117012562409111604) (lf 117112149942421) (lf 117112149942421)) (node (lf 202317723713616) (lf 6493974571253223391252) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 13745439023113) (lf 123154631229492) (lf 13745439023113) (lf 13745439023113)) (node (lf 8120623145) (lf 125351036928028) (lf 8120623145) (lf 8120623145)) (node (lf 136903762026649) (lf 9150620988537844842550) (lf 136903762026649) (lf 136903762026649)) (node (lf 3293443) (lf 8191327228716233981974) (lf 3293443) (lf 3293443))) (node (node (lf 6375596059) (lf 1117010364392734806) (lf 6375596059) (lf 6375596059)) (node (lf 125908377182341) (lf 1116985074618105896) (lf 125908377182341) (lf 125908377182341)) (node (lf 9371954918370892693662) (lf 9150593984532266614870) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3309873) (lf 8781505954281794551846) (lf 3309873) (lf 3309873)))))))
set_option maxRecDepth 524288 in
private def p38201 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8aa8e1c1fd011e470a8e6c6030975472e1aa90bea393180c25f51c7894218028e2c35d21a1470e08a91c186ba44ca8dfc2e1002207428dec4c901c146ee03e91b9a26a1faa838c2b3066241c485f51198912018c88c51b780c6103a8dac0c30f46227c41d84bca18f431c061518f8f8a22848c751b380c6001c03d47ad8f5a030a8d8c063030a05628d7c6a108a545c63069170a35b44d441f477b80c61dea8d5c785082546a6176832ca34f1e8c06151a58f2222443fd8330a347018c04051a181861e8c44f878d00f9467e8608288a33b20648cb519b831643428c2d18501852236451888d0e25466603182af007a01e28cbc391073d465689a87faa327061407682b3060243428c8c06300f5463e3e78224a31b018c01f807aa317183425f518983e24622868c063222221543f1828700220014868511180c61e543df9110a203440414651898eae0e8a8c3c0c3074646163d4881b90f6206a8c1c70b06814606306917f8186436686c822aa2fb04540fd809107220d740e8916d22f744143e350e78786122c00b80c321ce1dd28bcc8550fdd45de03682170a4e05d28bac1fd011e45d2411c891104520be40f882ea2eb0e7c0e8881d10aa1f2a8b9c48b10b11e963d280c2a0c3030c83084baa2e3030c25f9061a0c21e8a8b7d137044945b608a815685b70e4416d488780de221a8b5c09105b545a64548811914620428b3d1050fa1459643d87eca2c70b748b0c0a322bf1fbc42a87a095d7025407e912894b7296c09681311745296e575813314b5457618a829e910f0c5444348afa20a1faa44bc899112d21663d580c2908f211c42c88aea2b70a541b75159852e0dba8abc72f0b861d728aac2110769454e55e9151870e32aa8a7c349073a0e5a8a6c0fb21f5229645388a5213d452e08081a90115452625180e0a28f12bc2fe514581f22f2a85bc0c9019e42da8a1c0670f521f8406186cd051d450606190e70fd144fe44f87e6a27b184c2a0513b848a194c147513991221f7a89bc7d1226b22443c8512f80ce0acc897513380ca030c881815e901f229c407477385ba1f9c3b990f0a2631fa4886832ea25f00ec03c479b91421e6a896cde910b5432638990c910b544ae07f912980aa02aa88dc09100ce091488d82dd0fba449e45087e8a20344043ef512580ce446a87ec1f303c6030c05287a3113e1e625e5c095009a02aa5a0cb4116ae09945e54785905e030c3c287ac8f031f6c3f187730f021e3441690fca2471e9c061477b81861e8c3d387730ef61e3441490fda1fa01f2890c3c30186103c3d3911f912220a288ec7e310aa20b288dc245051144661e3840ea22f0f1c28d8414a22b062c87b511380ca03bc15e818b01861e8c3d387730ef61e343dd911180f2000c0ab510f81460cb43cd910d91421fe2885c09b221312740705107a206030a87fd0ff0185441644887baa2071eec880c8910f4d43fe3d4906b02ad1ffe3c087fea1fb001c20750fb812a42da3dbc89f0f6d1dde0328776a1f3019401e80ed030a43de03c90b9818642e43c650f590f61f22623c265188d433686687daa1e707ec0ab50f18fee0cb2877c89f0fb543b6035808aa1d722843e24825913e2092874c0c30f8a439e45087a4a1cb024417f80f321b9431e86387aaa1c7019c158828721c308943ed889f0f99437e070848721bb089486dc0c321b342e43e641dd812e07723bbc11501861e8c3d287a70ee61ddc3bd87cd0f8a1eec11381d30b76056286bc11702e543563bd87910101434e3de887b0fc143460ab8079219f1edc866c89f0f19432e45087b0a193229c4454279813209e2834c09b20d1431e14390c58f021f8a861c32106e521be451886ea1831f8c06187810f5509e618e82e884e309c400f827883bf025c0ef50bf848a0a1a0efc11f03bd42f619690bb81861fdc85cc89f0f4542de02980aaa16b01bc190888784920a7a3c4c789110d42ce2dc861c9bfb1c943ad88819bfa1d3a3c5c021006609ba3c3c8a511561e2c3c3888110d21c041588656a16312c423f50af812e077a856c4ab0c0142ae1f78500a15315943a950a784a6095439050a58e6e15ec3a950a3810a06fa850c16b06e5427e392875c9007228c401509d8e7a1d4a84dc24d00694266398875ca12f1cec2b78752a12b133c38650938e6e1da2422c8a7108942468468720900b2264402508f867e0cdc070508d805e00c431c47358e6a15440a9851ca1170c74172508986360b9a843c3fb08fd421622f847ea1071d6437f9081914a229c440507f84960b9283ec5350a5a04a283dc06b02060b2c0455079823605022a1c3d30a8541de04d84a507a611b283ac1a320e7045c0a050718fb6227c3fb4815913e2052837c0cd01ba08f2836c82b20d721ec3de46658cb61994390424d849a093c3905069894e11b2799c4af01c13cbe25090669dd73ccc77585131e5d419e10685faa0cb040410481a90479213644f884ca0c71cdc3a95061913e20ea82fc3190ded150e04d84a508c914f62a187170a794176210853ca0b3026c1e69058a0b7083430b84a10bf9416623d849d08c9147e297851f0375415e12882e4a0ab225442ec8a310b9414e33a904ca0a3131426980e09bfb224c6f4c8a71149076e09381da9bab37546f4854b1bf937562a785551ba9413e27284e700694136128831b054d) (ReplayFast.packedGroup 6 0x435a3edc7e30fb648ce7d08ff10f4740440478391061a09143d147df811e044c0f081d08fb71f8c04587df1cc61f6c1df51cf8c22473a895c63500690646077819103c245bc89747db9fde0acc07780670606025407d922902f6068c78e8355225e1e3444f87db050e09048948fd4a1ab14ac2939019203e42fe24b91a08fbf42fc1df47a385c21fac44887de8f23018c86a87ea818707dc15980ef048a019c0488303012a0644897878d0f22227c44887a30fce1f443fd80c305ba08ac19882ed096e3e448958fa8a46306440f0922b8f8a089285fc09106061f8c045922b048a48a40bd81a3245e22443f582e10722392c77a922d219a42fa917c3030fbf1f7c85fc06706aa486485f522d81de44ba8ddc067237548ae07d83030fc6022c72e8f9900c603bc1c8922902f6068c78c82bd007601e43c6889f0fce171a914c209240701b40b980fb2405485607d80aaa4070074055c09501551f8e3f18fa124063fc2902c06d041206a40b95203a022458618687e9811e09141c882e10fd2228440b81fd24051f8e04587e322c23e7c1df808f060601b410481a902e6007408b914b1e3a0aa43dd8ebf01d201040f3910f05e648061678fd4a2c345841df47ef81d20bbc0f187eea397043c08b910d237f46fc0f181e11d2146fe75a81e71e051fbe048839105c21fbc42a87a1221a000c051516d860645b28c2c7eb11221f7c0338303239545b6079832ca2c30914048830300da08240d48173003a452c15487bb22c23aa407482ef0ee54586154911186aa486a886c09103fa0e4490a81d08fc70c0c7f78f99012207f41c887e31f7203cc8a28ebb05de078c16f87ef10aa1e843e5922a8f8b02443e987cf10f622843f687c5237d2f2e88687e88fc702440368209035205cc08b8f190f763aec07482ef0082079c3ded16105bd1eee0808bca81171eec0458ff9204a3e8c80a8f6b060207ec12287bd1f7e03cc8a28ecb03c60d640c390e28f7b091408a81fb011e0c0403387bd1d960bbc16e87eb11221f7c1ac91108f7b0c040338359056242fc3f0887b0f7a055c0c0914d1e51022e0458fa11fe240447b387ab811e07f41c8830d048a0d74900408b86064514914916d1f3e3d8c75f808f03fa04541ae80e9014e3f540458fbb03c6061c202c1fd21b2459c112408b80a201ac080840502f60b3c045440586ba4812053c0e900ce090415582f300860a1c3f187db10aa227c3d5877f0f421efc3fb80c3002e029c0af832f080a12d480c842d203545b61818091048a46148b68f3ca457028c00181d0a30b0914048806706060d74915835d048a0244033830307224614170522b9d520bbc16e9185a30a1faa914c30300d63fbc7cc8f551d7602440fe8391022a03a417782df0fd21fbc45088550ff21f2c0e881e303ce3ee478c8101009e06bc04582a90659489e24b9221a00a10b48005205a1b21ef443d87e100ce0c0c1588287047e09047ea919d859e09ba8c2c8910fbe44428b6c39105c21fac44887df00ce0c0c90b9111856242fa86cc1fd00ce0d748b64f2f8c2e3cba3ddc7bb24423e8a040c0ef01014346019803104ee421c0a447c7a40a183486c47bba22243447f88fef1cba3e647aa921702fd171e048809505c2090c8948fd282ff04540fe80ef00c60e44048830302fe07542e390090f7606147dc80fb0f8d1eee0fe8063060645b48ce87ba8f8f05ec0c69225200d171e2e3913302be172c3df881d0749171e2e485c7230a0e920bfc0630f8e22443dd916d030a05fc7dc9223a29a3c62868d111242e0c349118e4b1f423cf407782b30402464c8688f8b02fe453477a5223861a023c0fe922307220914900c2e10fd222849005223a4464042912c20d0c2a08f220fc071083d488e18681fd1ec6398c8cdc2b3233548563e482e0a32f17f42ff916589d216823e4d1650f91444690a922103fa485c9118ff11fde39747aa8303057a03bc0c591972222207642a881ca44707f41869219244639947b38ec3031603948685223861a07f490d8f631cc6466e077919aa4370c3403381fd232e486c85f521985624862910cff9204a39a47b5830101de0acc0c5921f83f648761ac90d0a4371f7c4488818a4330ad4732521786aa0d5c7aa52159f323e8c7258fa11e7a0c34159835d01de062c10090d09073207c41c507b80a241ea8f9c04f23e5484e44f87c2a42304440be8156a41f025c10991faa41b0824070520b849209ca904c41d0a8145068a082e0a3bb019c8ee520781ee42f2902c0f7091a030a3d4c7a90185480e1aa9196a403205c8cb517d80ce45f28cec891233947fe2c18620a3fb042c24f80e0a3f7042c8fcc4a101c147de2688620a3e7069404547b590f61ed23d3c0630186018c3d187a7113e22443c687bb00f247cc0ab51f58dfa12f28f9c2a906a60a7a8f8c091226547be412878ca3db018c0498785223141c60319070a3d7459c11551e9878e46ba8f3c06303360ad403c8005050d440688080c2a3cb0c1c85f51e38216477a8f0c8271067228441951df81320c4c0704469813611a28eec355051d476e15a91d980c6030c3d1889f0f1a01f4002919ea3af041c11e51038eae1762414c0c32206056203dc0c30f461e9c44f88910f1a20a403d8007081947561b283b4a3a703f48e8446d813611b28e8c06f062a03828e7c081226e)) (q (ReplayFast.packedGroup 6 0xd4c143828d047e00441208fd50b9612d478e805921a9414e34a8276896b03a40fe808f0602019c0ca84b5217248b22e5c20903ce3c740d1811720a512d601c80e9060207f403e878d0f1e1e5490988150f361ffc0e983a3014a0cc439686cd0b9612d484151bb820206a48788fd5236f01448cfc2cf21d943c6074830104820bcc14390ef21e11e8e0bf83010102022c1a982450f463aa4177919f05b91e8e12283010f46467e3f5913905620a1a812d13922511e8e17082dd07220bbc765408182fe451404090250f463e8285bc18521e502068a2817f01160d4c0408f9f202a398c0fe82b301de467c7dd888903223d8c78e8053216e05ec0d3901d221e406c8d8c0ff015542de0cd835311123d8c159830123620a1c12090b6a3630d4c4448f6301de43143ca9199216f42dc7ea519f86a6467c1208fd5235f015490a519fa29a3c7401d80ef05660c0440bc287018743143ca807c810305fc8a2808b06a6467c0618e691f7e0acc89490c50f2a066c04040c3848a0c041a980c30566392c1c8912f05c2449c40b40c3848a0c041a991290fba4314893879505c20b741c882ed1c963e2c7c880ef0186222477a8f3d216e469e0bd91a2a16f045c85b9053a0a605d43a4836ea33f0d4c8d38e69056644a48628795229a467c79451a786a64864122830122521f7486291270f2a0b841c88e4b229a3bd48cfc1952459464e8128fa120220c241c881fd048a45be8c582e086eb044c886436d86da1c641ba50d1a23a103a0bfc08b06a63e647fc8fef1fe20e44184817f1d760bbc16f87ed103644ba0bfcf991ff207f47f7830907223fc40458353012a451472e80ef02fe3d5403691931f720e7c8b788171e32449c029811705c208fc12180351fa6171c05880ff21a1464e7cc81fd072203ec18485c723171fb440d839ea30b44d403e5175822645d2040c06301011e9e03787a68f8f03dc3e3516f83e648c2871c0f321c51dde0ff8776a21f018c8e7477385fe1dca868c02121a10236046910ea2c7019c8cf510180ce44028a1c30f228543f607390fca2bb03b48f3514b892247b2838c30120e11e060348780a1f307d487c510d8612443216dc09105b544ee07884baa23712348c5511786060cc2881c093235d229e04991e89147126c88148a1861a470a44fc069227522662499116912307d4908488f80e247f2445c1f5236122260fa919290ff122c8db487d860e446a03ec06300f901e6031807880ff018c03f41d1811e0742143c067050d0b7604882dc83a7023c0e941d5811e0752208c0690821103e034840e81470234051445181261142206c069081910560348414882701a4209428b80ce0a2a147c067051d0a260338288851b019c146415f80ca057a0acc06502b1056e032815a82bb01940ae415780ca055a227c093089d029604680a485c3024417044538126114a16fc09105bd21ee03691f290d32264434485f9132217a3f8c8a30fe11de644887788fb322443ec47b391221eca43ac89f234d1dc644f87709063227c43a4821913e20c2404c82110111fd641087f490e72224439486b911221aa430c88910c11e0e453878290db229c4364865914e219240fc81f10fd215e40f88569097207c4254843903e210a42ac85510f9214e43d8852909321ec424480d90f620323e9c87b0fa51dd645087748faf22843eb4713911e1c4a3c1c88b0e25005e3c180168eff1dfc00b477d8efa005a3bcc779002d1dd63ba80168ee31dc400b47ef81da018c3f7512f872207f4184839ea253019c8f250f3822a019487947df83e61f7a854c0f9009a43b2845c06f22b94226035914aa0ff1cec85450798132422282bc0992115414e02c9078a09b026483f446581361192058c09501611f9e0379052853f01bc14f44678136119a235c09b08d50a9e03782a6854701bc15142a180de0a82152c06f05490b9604c82e485cf026417342e981320ba23f1c09920ad0bae04c82ea82e701b40b9417780da05da0bcc06d02f102b604a80ac815f0254057417580da05d20edc09703b5076604b81d88fb701bc82647c3864a45223dec06b090e0384192900b091e126491047b185fe02443b9408b81161ec43de8ff8832307cc0c847bd877e40541228fa3011e409418090d71e521ef476580e905de01040f391628f7b3e8c86b8f29202a091404790250602025407d87bb1cd203bc914817b225e1e3444f87e705ba0bb48948fde8f63022c3f187db24660c0c3d887bd1f32392c7548f9f1f160acc04682ef048a0b745e5916c8f7b07f43de80670f86398c75f8fbb01de0acc01c81e303361fbe8b780788f87023c1818391048a0b843e182b323091f0e1818e4d0fde38b23dec08f06063fbc72e8fb91d760e4407781e300720bbc3de47b1a1ae46ec78e8f9f1fde398c75f81130076023c0fe80ef03ce1f0c0bd87b08f873fbc73190d71e3a082403687c302ed48d61208fd521ab09dc34a826e8f870acc077806703fa023c01d83030f86065c86a901c8f87079c07781fd011e00ec08987b1a25e1e343c7889f11421f0c3d881d3245f169c09b51bba1ae0c0c048922f1dea3e647258ea90076091407782b305de46ec16e522f8122435c18181fd072248d412282e10fd6224491752379c6e079c716523581223aec78c82ef0226079c16f87c903a1435e104806d0346) (q (ReplayFast.packedGroup 6 0x1f443da91390df61bf48928e770c9e494a91dd23b22514956158809501e60c0403390e5044a121c3e887d522721ffc89283310c9e1b1437d8e77064a45ec070876501fe39d42468e70a4a71d948bd5251a20a493e1ac90f2a1fb011423c848b21f9457e178915ea49b10fc2198ecd21ce3b3a3bec4fb0ef900267cc80091fdd4916922848b00e240a2920d241091601c480c524b81c6468a924c8750f5a1e344179248811b02347c5524980fa001c20651678c161444113916702b149162469245043240ba923c51b02bd4916243848f248703841929030a48312349208219203d4906243848f01c20c94810517b864a1bda2e0c7cd044916f62e085bd02b245ec0e947b585fe1f543ff83308efb0f0c09b87b50ef948fe35c862f0c6e09da735c009056202321c9c3cb083d0236004824505fe020404680ef072639ac75a82ef00720b743f59135240601e291cc64f0782121c203848d1d9e3b5c914c535083d39ae1dc808087270234077800905fe02047358393240702440ca8f0302f6019c0d0818b1f8e3d1c10a811702e605d48bb83530a563f248948fc303fe1f2686287b0872739ac04680ef0012091417f80810f423ecc02a839307a23d1c10a81172406032c07f8fc50f92069c8d1878d0f2a43bc3ff828706a605e41da874106621bf47e580b102921d9423f84e1084a14ea3e4c1170f91480e3d091f31f651f260b983531fc244a2315c5090c9e107a26ec1d10f920b821c9ce6b011a1e847d9805501de0024122806705fe02440408f03022648b401d878d0f1e1e54877913f109a1dc486587ff050e4494170862b06a61ccc1c99203026e13741e8888d06623d1c43382150156032c07f83b51f8a1d5437e8fcb0caa169c2d68765091610242e88fc8a44305cc017827704de1a4c32386b91625480e0e380ab10ea032c06480ff076a46e67e28fe5891e12347e587651f9139ae0468009010239ac8a681951fc946de12682769fcb03bc8c991af1e213f868628795234539ae73591af0f42082c12282ff07a23d3c0d581a31fca3c44089922d00761e343c7879321de432c424828706a6485400e805702f23f8428484fb02720dec2af4e6ba35e1e84105824505fe45347358f11245a1e34877828706a6480a3d0c0ef05fe0bb48dc408d8012091404887a1011a46dc75a82ef01d21dca8dbd1b701ee03a491451b7848a02448db92211c5946de0bd8101236e48e2910c2ef0ee502360469220a463122c7e1487da04a1faa046c08d246246bc07b914d10f902363d0808d2463453471b817f235e395a913c6fd0661023600491af088e0234176914d1e2206647f247a18f4203dc074922724533b4c2228e2ca44f1e8407b92271c9a11147e25227801245148d7824505fe395c17682dd0fd644e41438353245238dc86b9226a45305fc72b51fd87a23de28cfc7410ecd39ae1e88f4f02fe3b9a43ec4451e6205fc7f147a18012091417f808123fa21f475a8e4d05de0b743f5917922721e8414383531cd648a41e88f47042a045c0b94e6b9d6a46fc9188f0290fb091403382ff0122467c71682ef10fa0b7432787eb22f2441489c87a1050e0d4c91f90d71c8607ec08a815910b2142420584871cda107c1e083cb0efe0114735523f9c5a48dc9188e36a33f467c027824501221dcc1779075247948ee3f0880d0715467e91c919f035248f4177923aa47b0f4474f523b848a0bfc16e91790f420f447738e9f0082079c051519f80a204048cf5239848a48ce04891930ee60bbc75b52318082028a8fec00923fa453472692292152464c1678fb2a4530694908522787a2390a8fed1fd24434514726513185fe44c416e521187a23d1a8fec0fb228a38dc0bf8e5723e7015405551c3a27220fa3d8c49710b10f461ac912921a643ca046c2450f61002604080091f7202341e88445200a470c0cf8447200d470e07981f305fe02448e18ebb03c608943e7879b224e0bbc051800505b9470e04a80f90f7a111c219900720021844034917e8f3f1e7c3e98224811b00247dc80f323863974046806301e607cc17f80910336464c7e98055015603fc80291a323db1e343c9879510ea1f4c3ff822b096e0cc28f4c7d123cf44d48d151e583e6078401d87eea39f11f405651b9848600f416e91b900f1470e0048fb901e64514046cebb03c60bbc17f8091011a00143b9515f8086090c051915f05b91ef63de821920121234913519381220bb48e1400985fe02048c98ebb05de03a400483d10552040486a8f1903ce044c02080a30f3a1e643d99105227e0b741218fd300a242248768f5502f643cc1bb813480133aec07482ef05fe002478c81e7008202323fcc19500f1002675d80091cba00e407482ef05fe0b7e19691850ff500268e78fd3035e040402c80e905de082c17f8091065a1dcc3fc8009000a449c04682df038e42f43de80290281473e07482ef0122470e121877287a30af472e43cf87a20f3c39051bb80f2433c8795193a28a397415e9193235e3f4a8c9c17f2445099e3a085e50ecd05fe17f82ed008e022e121834f05ba099c3ec87ea8103022c1a9817f0102464a86ac101035e013c87647a383ce0dd2040c081077d12d618082ab01d2010c179808c810305fc158808b02fe1e8c7cf80811d7e0db407483532376398c01c80c3202a3afc1b68e630602) (ReplayFast.packedGroup 6 0x1ee43d0c3c30ee904d600481350f761dfe76180eb0d8b1114815408b85e2022a09ac00920223fc47d083d11ece0c1c3dd8ec3096a04d20e2c2cf1fe20914047830700ce3f6c02182f122be10cc21f82dd038a40a4813917907861dfa25ac04f00a23c947ed819183ce457a09ac245060e422409a835322521f7489380a785ba0bc4053417f891612348148535205d04d618390d71e4a079c8af80a7859e3f6a046c047069e04d2004c0810012019c180808d1f3e023c15880a702f605fc73180ef033606840c581951f7640747b18f1d0416453408b8ebf02ea45dc01c852b203e40640ff90be82ff0ee47dd819f088e4072053c009011a0ac47cf8081014e3eec0f9817f1cc6064475f82698072078c3f7419180ce0c0404782b101e607cc90f8f6303223c74134901b027246c2134c117221e40740d39177203e12348c0417f9f763e7c0f980f3060209a49278f63042a03a40bf81e3096a3f5436290e3047e4672362cf9f1f7603cc134924f1ec607cc0f182250fa21ecc3e7879b0d8a0d4c3d046c583c6069478e81130d891e867cf8fbb03c603cc0b9810f022e3c74362c041050702942d9813684d307cc07987b70f9a08940f180e9a28a3afa053c08d014e03a40778ebf0f76398a053c0810416002404682b11f3e023c18080a71cc6487c7b186c51d7e00e403c878d0f1e1e5441290ef21961ffc3d080bf03fe407c13481ab0346407478e811303ce04d409b834f09f63f5480b805d05060a1c11f864b04ed0a0e158830106621bec212901905060a243ebc015081d0a0e327828320421f26257925284d30ac4731803900f21e3487788250602487c7b18269003a05d40b985090a6a0d4c80c8287002a1032134c2b11cc600e403c878d21de0c0490f8f6304d20a1c11f92348f430ac4731803900f21e3c865878d21de484c180921f1ec6082c047806710ea1f5c3e4801d02ea05cc3d0835305191f5e0d18f1d0226079c91781d28f93019c180808f0562398c01c80790f1a21d424390ef2426487c7b1820b04d20a1c14680110c9e1e840ba8031022e107c78e901903ce122c24b81d32036407c3e3c5891e5d1e863d0901f091a125c80d842b20311e8632784870a6a4064245849920364084382925284d3398c01c80790f1e432c1a9817321ae043c78e81e7026a0d3c1348fd48d8b02340048f9f014e1b121b0c36906c21c82141c0670c9e0a0c329877520320f043b9c4ab24511b161588e630272485225bc3251e650f8631786b884d30d4c1bd92208273023c033803700a6015402b80791e3a3f5480b878f022609041a790cb0fae1dd409c821d87c209a2053c009011a0ac47cf87bb1d7e05fc05381fb1ec64224362821c845b4474209421d9f3e3afc0bf821d211105fe01b804f00a23c747ea811303ce0bcc1a780a3026a1ecc3ce40a7811a1eec75f800905623e7c0478301045a06a40d78f631e3a04541ac90f302fe029c3df8fd5218a0a1c11f826e845b111408090ed011a1eec75f808100120ac47cf901b045a12dc362d0d706a643c490044b78562023c18080671ec60d6487987bf20d643143d4828d090e4904245864f005a236c4629019083e1d241b9871d0d7108b608090ed043b0b3c7cf8ebf1e3a079c25a8fd482ff044c047830106b2029c900408d8012091404682ef01d202441588772811b00243628ea9056205fc116808d0336067c10e422da29a3bd40ca8199043b392c2238faa82ff002436282b11d5202040bf80f323263e4402a84b703e202fc0fa81f91e7a3eb48a28e4b0f4202ac07f8fa9045a0874058846f23461ed68d684ba845b045c3da81a71f5618448f4822c8f6b05cc8bb83531f5644a430887e10fa608b23d0c4b703f23eb40f882b101e6464c7c883011dea48b43c6879521de1ffc894833106a647cc06580ff076a3ea43b286fd1f5d12de07982b123263e4402a8091228a392c25b8ef521f603fc3e38fa8896f03cc1808067245a1e343c9879510ea1f4c3ff80ab04560cc407f84b71f5105fe3628ea91f1600248a682b11dea05fc8d78f908d8b0244004830100ce020473580f303e61e8415886c502f6067c0c381931daa3a7c7488215022e05cc0ba917706a614ac76b91290f923b3a362c2b1048a03cc048923303e60c04033923d0f6a38b40c88e9100b241cc0d38ed523461e343c9879521de21d43e987ff224a121c11583310c9e182c37d86c51dae494c76c47b5856248f412280f3246607cc10d80510f6a46fc821c1a520e51ed6158824501e648cc180806721ca089424387d10faa44e43ff91250662193c37d86c51db20c9491f86f28f4339ac0048081228a1ed40cd82b303e603cc3d0805323da43ec06580c901fe410c3e3c7c72345410e7bc90452086069c8395045856603cc8d180f301220c04033878d0f261e5487788750fa61ffc894912504560cc41a9860b0d8a0ed48228765208d44de30891a3226e089a8f6c2b307a11f1e07980910602019c8f647a185661e840f980f301220c0403381911e22015405580ff1e6247b492547b583e603cc048830100ce0ac43da817b033e061c0c98e731c8638dc10a811702e605d48bb83530a5639d489487c91cd91ed607982b12326395c02a809103e60c0403383d11c8601b410a925503c202ac71b80cd01fe39c43e38e7520e6069c73986110456)))) (q (q (ReplayFast.packedGroup 6 0xc1c04880670f3e3e4483d81b31f5611142198fa91f4e1844245917e8f7744a43f0906b0fa620340ae822b0a9e0e323cfc307048a024403382f105ba1fac893910522721e940ae828f08161e7a3bfc307048a451475487bb1e7a06a483d8f9105e21dfa3ddc307048a0d7410087bb1dea435415482cb22523e443ee82f1224e0b723ddc307048a024403380410222055c3dc87bf20d61dd486287a9051e101c3cfc4331f4d1dfe15682dd06aa21f2040c043060e09140048081163e171c7b3877f1cd239341c8910d02fe1f140018799044e16bc052477f860e457c2e3877f1f7e3f7c165907b0f7621ec79480410f3e029421f8445206611e481b47bb9f7e171c80581b320721eec3db87cd044e111430890368eff0c1c8af82450f4645f47de8fdb034a41ec3bf8fb29ecf0274183824503c646fc7268fbf009e0e4417087eb220a43647a391cb034a050258fc307048a409c58f8e6907221e8c7d082e0963f0c1c8af90111fbe0b2c02890d521123ca47b58b1f1ece40f4814c3190e0e0d02808c307048a0e4488687a322fa0b8408787eb227240440d4920520f60d4c788912905524352813c09d060e09140f390271cd248dc051c39105c2028c3f65027a2c23ca402790d5035e0aa41e890731ed5404677390d50552485c894500b888e06ea7edc77f1e053ef63bf8f469f431fb471b80a39036028a7b3c3070122019c0fd9123091e39962229036963f044c3d99105011a1eec7ef82cb2111243e122830705ba1fac89c82a90fbf0d5489447bd80da48323ddd24f1ed5020604080428b8f07f40f98fbe849f45140558e4d00a6078471b408180120c1c12280811d9607461c881fd06aa45ba040caeb228a395c73482ad2221010e0048f99008639740408ebb03a2171c7dc81f3049e039401c82250fa244d48c845c780120eec0e842d78c4a1902127c1e307763ee20e8c0431cba020475d80e500723fbc7cc8ff903a205fc3c6919083a33e647f780431cba020475d80e5007246440f18fb903ce3c647fc878d102a028e897835321ae485a040c0431cba02040048aeb05763f4a040c009008639747cc80a31f720744127803d0101093e0f987ee82ff0e441849213227e05fc00882e083a303f40f090fb1e3105fe1c881fd03a1028e00480431fde3e644728e5d15d63f4c01e80fd06120e442e387eb226a01fa021cfef1f320024035810302fe0aa48a28ebb0f763ee40f981e301ce1dfc7fc80431fa6014483d80a3034a06cc7aa9007022a459c804821905ae0c2c805824f096d0b5e073810303e6078c3bf8ff900863f4c83d81a51eaa01441548e650f7a093e015826e814700247f7817f228a3aec7cc87bb1f7207cc0f182a901ce1dfc7fc80431fa6023c78c8041049e1e7c05182d7231e1f7a127c05101ce040c11287d304de00ac12787bd0d72243c3d4404381ce010a3bfc30907221dfa3ddcebb05523fbc86a8f190f7623961dd8ff88f771e8c11f82431fa60144137417f80123fbc7cc817f1f72451475d81e31ece3f4c3dd82cb16320b5c58f47bb9f323fbc0bf8fb9228a3aec0048f671fa60b2c3dd8ff91f723aec0738f9903c607cc081808f11ce23943de90dc9ecf039c0f181f30087010c178879f01453c9618b821923f53b0e10c84b69cd7158c27090aa9ccb07cc047806521b91f3e30884ba8f770c241c891451d76078c073877e8f63485c897477f83e648aa25ac3c3081905fe00483bb02fd022e020808a838b1b5c070417f9fde3e640048ff90722451475d81351fa60b2c028908906da485c601413584861e8c78c80a785a24352040caeb1fa5002604080091fe23e848088067060e023c09a817b014e399490c819b0342062c0ca8fbd205a3d9c792820b229a435c08b8ec306a645dc0ba80e5225240bc29590c503fe1ec481440a782f63fc405382a9055a3f6c028844721da40b4080819f1f79029e053817f0f9e3ef20bfce6b0efd029e80890271d861eec7f88307096a05ec105810121da40ac7b3817f1fe2023c0e280a68d8b207c3f240a7848a0c1c033885922f2029a0bfc6c502fe49140148174a057023c183806703f6063c1ac902d2252110c21890c5205645cc81450279cd61eee7de819f0f7539ae8a68f2503321eee223902c826b00247d090111fe2020409a8e6524320f447b38e6b1f7a07cc3dd82691d85407e3c691a28f77025407681f3042a01b4047830700ce468c3c690ef10ea44a41a987bb01fe40ac8f2817f1e4a3cce08b81788f7749143dd902b085640a2735d01107a23d9c73580e301e203948158ec3012a10ac81487c32062194c79947c3842a01b43e14f33860e449486280ab0f2a00dc03f4e6b87a23d9c10a806d048a023c183806723461e343c790ef227e1e6c8659129224a0b841a990d71e4a044c01d8771078239ac76181e722be04dc0528fdb09ea11bc1ef90271e5f017432584009cd7023c033809501f639ac81487bb0ca621d481881ff096e40ba735c113011e10bc2158425205a40ac813924509f621d40e38136826b00247f89011060e019c7d081351f7a111481580f503e6023c2198447205240b4245861110ea1f3411381e3228a3b0a3e7c0f50d891eee2438499248504d60048ff1202209147d0808f00ce04d415482ad21aa3f6c792843f00a2044c813908900923d9c219924f2052) (ReplayFast.packedGroup 6 0x72401c803b1d6a3b4c748910f022e3b540d3917723463b5c3c6848d10e9072612283070f220b84048806700f21e343c990ef10ea1f4c894912506a60ed48dc8269044a3b4c0e492390ee10f9618383170122019c8d1878d0f2643bc43a87d32252121c1a983df042a0f441da802902e60f9401f803900763b3475a8e910456069c76a910f0c163b4c76b84210eca3b3c24c8ed887cb0c5c12283070f220b748d1878d21de44a41a982e107be08541da8067012221d424383d1005205e40b987930fa60f9413482f11fca3f142038341127e1c2435b4407859a3eca1f2c30721de4494033809110ea091475a91e5044a08ac74881c9034e1dc476a84070c163b3c29a8ed687bf0c1c91e826907bd089e1dd82b5062e025407e830700ce02440d9878d10ea121c1e887b707be0f948f2822687cb03f487d43dfa43e3d1a1e8c06d042a03820d9c2b52345011602080450012010c0d98fa3056a3aa401c80790f1a43bc3ef41c78f1a46645758f9083673e8c15a80fd06aa44a4862879500f200dc05541a58e8217943b540458082010c183809100ce002402280fd020e042c2e381a51d963efc81b803903c60ad41e891e5226e01e47b58f2920721e3408b81a722ee21d4246903a834b0c1c122839105c20ad43c840458082010c15a8044826f1e5c42184be81033adc3d18f1080933a7c3d18ee6808b01040218307048a02440338009008a01240fe85c701023b2c01c80790f1a1e3c877913f0f36432c89482e105ba0d4c0e381cd05e2435c05287711fbe3ca423783c1026e13d41ef8f2f206502060fe85c7060e09148a68f29022600ec03c878d0f1e44fc86582e1038e02345758fde809300240218041077a01248888ecb04d23efa024c0491f7e479487d8f2880930c1c12283910f220b82022c307048a01247b5839105c21fac89a919900f23d3c01c804480930c1c90f404595d63a7a020c043001202040208e4b0206012479e81a505520ab443d8f911dea10fc222805115d63e947d4844708664224754804508f23eac7d38f8b03d6029427d83c30f3a208c1f241a580923cf40d981a485071b9c3b341b3817e0854081806b062e0c1c1dd8f8b03f23eb4168887b0366038425b84ab1f5e3e9c32991250fca0a0c1a041a5842a040c035831707763e2c0d2887b1dea06cc25981eb049f451475441b39dea3e2c04a8ea903d6239a0d2c103042a01ac18b8307048a024403382cb1f22069407084870f4a45148938ea905e20b720d2c0951d520bc404588bd034a3bd2024c1b300920c1c048806707763e2c1568f91087e11145758fa51f5210cc2238ea908f23e9c7d5848b0c224182024c049036707d404fc3bb1f15012602483bb1f1608941ac90250fa101268a28ea907763e2c0f583591dea1eec7d5879f036641ec7c840418082040c07e81071c5a39340f181f30206042c73881071c9a0334183809100ce0cfc11287cd10ea123c245848d1cee39b473a86610eca417a020c317060e019c02083bb1c9a07cc04f82a9055a395c5758e2d03c6089404887cd009221d204fc041077639340f98307013e390c10a806d062e093c71681e322be12cc72b82cd11cd093e0f98095049e12ca141c81f0df61b3a04fc317060e024403381fb249e0f4483582a90f5201261a087070e1639dc2478e7080830c5c18382450122019c02483bb013e0854141915f09ba0aa443d85c103e63c0c7d98113008241ec0d6843f08663f1c7e0877d1f851706154830722be01ac033877700a21dfc2e0809110ea121c070802b12260f84139477f860e091404880671e06044c020843f088a10cc7e08fc521ce3f0a3bbc2a9060e02440338fb306821c1c3858fe91fc6089424790da89bb085418b85bd1f6607cc26e45bd80d60b2c47380e1165a0d0436b86b689bb0854035831709ba3eca141c09d0505027e1dd8067060e05fc04f80910b7a3d1c21f844508663dc47bc90fd1ee516f62de8f67044916f6183809100ce493c83587a9088a10cc9188fc4813f0c1c122809100ce078c7a38115249e1ee489382dd087e10cc04f8fc10f423f0a113d24f1dcd012618382450122019c1dd8227228a3ad40f985bd055221ec7488113087e11147668ed3009249322dec3bb228a3ad40f9821500d60c5c14184dd8966137404488e689bb00a410a817306a643848944283912246fa113c3070122019c0bf82271d3e493c83587a9088a10cc769848b1d9d089e0bf8283049e089c57584dc844f1f1404a806b062e0c1c048877f04322c7c3bb81150b7a089c7b3d2510fa12c7e1568aeb1fcd1f165758799855a3eca3bfc3070122019c070848724a2448a26ec2ad1e9d0a0e04a817f00d60c5c183809100ce093c1e88f470966437410c828289670c1c048806721bd0a0e7bd8497091a3dcc21691fc82ff07cc0fd8f468103010c18382450122019c0048081020603f4083810b1c9639a47268e2d0b8e39c41c881e30f8a1374170817f044e000c89387990f4a12cc052408180860c1c122809100ce00240408fa31c961dfc7c581f7228a3aa41418f3d163e0d5411287d10faa1f343e99139103a21d414783a3090e193c3aa91431f5e1c1c82f4b1f83d63bd4448c04f20850a0e8a28ea90efe3e2c033835d163e3bd402081eb112204443dc879b21960a0a58fc35d228a3aa43bf8f8b03ee)) (q (ReplayFast.packedGroup 6 0x39b43d58e43022e085c29a817487af0d7489743d59c9a064c71b438b8886067c7d541918012040c024804102f60644127c04f05a243b20bfc30702fd06460c88f8b03263bd20c8c17b20f60c1c8a291bf0322457c78881931f65064674881931d69028e0248307048a0104004824f0322111405141918322392c1dd808c8323064477a844303323eaa1bac1992071093e0048049060e091412783750147028c725408d860e091404640a38776028c7344375814e0022127c00900920914033804102f606bc1278e4b1c6e06647398107244a39d41dd81ff091a04d4734424f80120104024830702f641ec1ba8ef501173e44156808b049d0dd60048041009206460bd907b228a0eec18381c70392020476581911fbd020612282ad010106be183817b1ce23cc483d8fe3055a022c8a28ed2809301040248e5d035e066c7dc42cb87ae0f5439041af8092397402081af01ca3aec0ca9222835f01040bd80491cba0684803818b1eaa00240ca8f19022e45dc804820902ea14ac80084971f3207fc284806311ca024418481350f5a0054074c82f08190126020804901d23ee407a90050886067c8034049801201040bd907b1fa6090c7cc8049009e03a47dc81f3033e061c8038f550862110c08b9001200a01a424581351ff208540ba8563028d04d6048830907224502074c009008205ec024907b1fa63e648a68ebb026a2392024c0411e3201240c98fb880930024020817b20f63f4c78c8f990486012475d87a311c901260bd804385a242a2020c0090082010c0248e6301da0ef47dd40b3a19a0a22024c0430082027c7dd80e701d1010e0208009009203b402183bd1f15010e020804901ca03b405b8043001202cc0d78eb4844b0ad489441af835e0eec76541af856a05fa059c04101c643ec0208049008600240d782b5062e025407880ed048a02cc05b80e300ce0eec7818fc5022600ec90882150f86223c7e58fc30ca644943ee877507863f0402b91ce835f010402480ed0086091405b8009013e3efc781839100760b843f5913515d63ecc157807e813f0ef400440498082010c00480491c9606bc7d191451d52039c04f41af844a451475480e71f1606bc86a907b1f220bc44874225844a09a675480eb088a3ea2112cef515d63e441aa834f055a48ea024c009076e01220f6c1ed01ce03d476941ed9d6a03ac7e241cd8552460a09cc4430375012609c80490086091402080b7011a07347df80f51cc90746168887a839b091405b80e307220b843f587ed2272206c3ef82a910f61ec209cc0490012010c1228041016e029c046c1d11cd101260218245008202cc05b80e3001204e40e6804903da1fa47948fbf022603d481b8aeb1fbe01341228067008e02343d780ad0ee211f4819842d078640d20f6c1ed0226443476580e71f7d07b678180e71d21012602182450012010405b8139039a451402481a920f6071c0e48113221a0ab47ef41c782fe3ca4765808b1fbd05fe122817e8093071c02480eb1cc9073673483751c6d0126122917d0091071e765917d1d3d04e609c81c7237e2bac0e481e10f3107261568f10838f04e41548245204e071c0e48e2d1d9642241568051010107261548aeb03920ab472b41c9809a42220e3c2450392451476581c71d3d07261228e691c86071e1c890d9115e0b8209cc1c7048a05fc09c41c7838e409c8a291111d95071e1228e6902ff0e441aa887d05c104e679481e11f7d011636e876680830104004804302fe01147cf82b502723afc1dd8fbb03e609a209cc2b51f3e03f409c80aa808b05fc0208f9f0086002480a830d03fa0ad41aa921f034e3d8c7ea8045061a0ad41aa81a71faa07f4089803b00f21e343c792130f362bac75f81e70391011678e80451d7e00e403c878d0f1e484c877879b050e00440e381c983a616a405241c783c63eec2e590d6808b0c3415a8355008a069e1209199219a0a1a0bfc009076e00240208e6302063e7c047804300ce405418681fd02fe0aa421f8445202e406c21990190786122c891911f081e194c814902082ff0104731817f001201040218f9f202a07240d38fd520f601441658ebf06aa040c0e38fbb03c610147b185bd02ce2c720d3c10305a2069a0e4c0411d7e010c0048f9f0632408480a835503fa0c34081808f00ce0ccc0d38fd500a2071c7dd81e3044a1f443ea87cd2272207443a828d0d9a0e8a0e3d08921aa0db478e81e71639069e1aa830d04820a1c3f0906b101a43641c58f63069e21ec78e417fa28a398a022caeb1fa901060218009008201140bf81a71d520ad401c8317060e01e43c690ef225244941a9864f06b23cf410a83b507763e2c0e381f91f5a1d947d786531f4e14d425581790062107a0e3c03903da1fba0d3c2b502fe069c0e380fd012a0c5c18390ef225244941dd83591f163cf40fc83d11f5a12bc2558faf0ca63e9a0d3c0fd012a0c5c80f83070122019c87788752252121c1ac83d11e7905fe15a81a703fe07cc0f88317060e0914048806703920eec0bf8eb51f9200e403c878d21de44fc894912505c20d4c32781cd076a1dc43b283c11f96194c3b98fc2844f12ac20f41c9834e0eec07e809503fe07cc05f81f1062e0c1c0bf8fc900da0f4425b84ab1f963f0c32987812249069e15a8227062e0c1c048806707760f94064810b07be) (q (ReplayFast.packedGroup 6 0x24064808a0d05b225d277ec09b012e177c2cf4eb181a2033c04d8097141a167c2ef83b51e7a3b624bac0991e8e25d40f181e71df925d67a3809501323a1c0f08eb091f7026c04b8f6a919323ec4ba88c1026623224bac12f025a25d247dc8b711de04c447d4f6b89c616827b3cf4f06ba3b7479a81eb1d353d8e2d58a129eab19643904f4f812a025c7c28eef03d63a8a788c0cf005205e40b98f111eaa3d3c2d58f62902721cc4094f639dce24627aac029019e3bd40bc4f4f9dce284a7a3c0950132025c7528f8703d63bc279ec9ab073a28ea797ca19073a2682111c49104453bce2b68ef29e03026c04b84e90bde168a76cc095012e3ace7598ed89daf08e47794eb39dae3c040f38eb29db33b647c44f299e0623ca78ec37b12fd3c4601480cf02f23bd478889a11e330dec4bd4f119e2216ac4794f118b563c0e1bd88ee9deb026c04b91649de7179430d496f86f625ba773c73b0ae61d4a76ccef303d63a9a76bc1e103c63a2a76ac31b04a20a82769d0cf02ad096618a8249057e0a8212bc25704b21c82767c09105fe2162766c24905860a82765c491078e10548f084529d8b18542ff4ebf892a0f1c32984149d77194c2094eb7822a20a275ac87d08d93aa6049849310e93a7e1868205224539de0c6815c9ceb18242eb4e738e5a1d6a738c1071cdb082c0704e69820e08340704e6586264132731c10100a243b2452c8a51125390e0368e429cbb189c320447588ea11c47464e578e0239363c4889a835f06bc2064e4b9d2a063473e4e4380e214f271bc4ad0ecd38b608480fb1d2507b624581ed08252f2e33a82a6965b026418e80e0963f1ad483b4aeb8222045473f482980ca20a2510c05d0069282e3a3872093bf033406587650de9272e17f832d179645aa16ec2ff04860bb416e490f841e047c0bc490d83ea441c0ae48e7862a0b141a048e58b06186a45ec6250c7d22be32b889190ca216a43ec4e90b39052e08c81d8828b052c00e814490f71b043ad482387de141a3f7c4e321551fa627185008fb318f43e2c85f10e11eee39d87528f67138c28147b18e4a1d3a3d7c2390c411eae22f808a8f470fbc28247a18aea140a3cfc4e30a091e7627183fb0a091e6e3a485448f331d241b8479187ea141a3bfc4e10a0516f62de89df0b6a24322dec90d0b6228842de8a0b09c61dfc3c7c5750a011dfe48685b707de272a3bec3fb0c991dde3a4816b06e11dce22f859a8ee31d240b585710a7d1c4e3a4816b0ace14fa36fc3dd0c791b36271859a8ce3423c386466b842207622e5c4d70c39171e36f80e08b831b7c36e823b01c116f62d5890c8b2b0f7423f458b8422010a27dc57509bb0fd428044b7896212ce2ba861888fb04940ec442188421402234c31d2099101e1a3839887cb225c43843d58c4e1aa21d2c31d22a90e2e033882d223e4314891800d05110dd600e826e869f195c435871284d30e441d2424f88d211b41e68484845b03c407280ef1d89088e1e3821d881e07b68f7807c83b7081c07341d1841a04248fc41cd80ca146c44c906d02bd072631886b2838f00fc20781afa3de4642026c04d0159064618c870909461bca09dc11f2409044e10780eb823e0762073c59503b5029e1669182814b0d5c0ab40a38b06187a04fc20106ba055a046c64b080210ec281408b89d2176c2cd408182e605e429381c080930464023c20703b1010e0ec81dd024e166a020c2ed048644c2004c009008201247f780431cc60ef40cd8fba8087040c0218fbb030e064c7b181d11e39010e0bd84452036011c07580431d7d011e0bd907b1faa09040338f9f20360ab402380a71e3901de0478067061a07f4863404782f641ec7ea808f02260664023834f203a10f480b80431d7e079c23c80a50f3a1ecc3ec8779043a04ea024c04102f60024024809f01c602e4040807701da03c407283bd1f163f1475a80950322062c0bf8f471f7e045c18b87c307a208547e5849f02e605d47e183530a12194c11691288103027c02080810116392c7c580f507163ea2045c081013e02e405a80e3009201040bd80090116028c0d78e4d011a039c1118317030e38b40e68e43012a01b408b82151e4a05cc0ba8e7506a6142489487e110a6162c2e941af813e038c020817b049e0022051c44507a9022e040809f0116393407a8e70811745140f64081813e02040458e4b229a09a2045c0a301030124183804102f600240408e4b1dea41ec04540818092010400481af07760f94183817b011a41ec8a281c701020dd40e443e58776110c04641af80120eec04f8009008201240d780eb060e05ec046907b07ca3adc15681c687cb01248a2808c8147012400483bb014e023204fc0410146027c1f2819b1f150f9604f80a3009201041f280410092028c04f819b02fe3efa202c63722550f9618382b50336480a1efc66b0ce21c82114c31901c106460ca819b1e0505fe15a817e814701241838067012201040bd8009014606447258e4d03e60f54114810b011a067c0c383171ce6390c08b821522ee05cc0ba8e7506a614ac736849710b24314894889f055239dc3848340845307cc183824500ce02440bd8e7107be39a40cf81871ce6390c08b821522ee05d473a8509091a18343d288750f52449c3e6885305c2174c0e5822887bf07cc122806702f604d4246848b1cea) (ReplayFast.packedGroup 6 0x17fc036806b08823df40c58e7892bb3af406c80d701aa257432786970ade11042c386f711ba17fc47186c3209525762c3868711b12526038806f00da3dd41ac900291f30a0446c48b591f222d249bc9371292097c131895c9d7b161c34d8eb19d4a3aae7558eb111720ddc45f4eb186f20df448f4eab9186248c1c1896a9d4f01bc75382bd05763f32753c06f00d6396c15b8e509d4b01bc03683ab06d93a7616290ed003e0a7a74dc793105646cc2064ddf8602458a51dc18b243928e63c082889457090450cc30f0511283625d8a05a30a20fa4fdc6310d7527b63348ecc93d30c848ea49e1819a032c3b286f8939f0f3423249b98e861da24dbd0a7053d26be2c881d4822b07ec08a815e8347068c0ba49a58b2e150a4d0c307051d2666091853102f10ffe1ff80590c9926562b486191c8641424c9c23b099a18724bac3ab034925be25486ab07b6119a4b4c1130a7d10862f285610c321384210853a92c325842d385ab174925866ef85b51771257e2ef88fe92b7256c4af8a5702622e7a4afc12d02662b9a4adcaa116aa04bc66f48b5916a231c09988be91f3256c476813111f1256e097812d12e524de4ad893704be26024adc26504c2247a4acc06d02ea00a4070495780de0a8401580e092a31b6c4a7c73f0ecd2496393874e923b1384489c7490e412406313863c91ff1d0c1d5876a91d7117c24148cd8e9214ea464c6bf0c521a92344c5790f6515ae42f888489e715fc3a940b3816601f2004c00909e627044b7899289e700244c986890d2e1a1c4dc895101a60344062809b013226f434d8925068213cc19582811fe20f847f589bb0de61a847fa44f3936e26f44a880d1018a006c0158925068209cc195826105023f32045c8450a3900b67b783551eb90026045800911921a24016856b0ea6240427989608ad723ac2bb85b512a913ce34f8f1101a6034406787390e6e257c37c83b512d21b241ce8f6f06b23ffa016c6891e2203440678099005a253c48982d90b021d4c39b83b5123a0e74466402d8d1215ac78880d301a2033c04b802d0b12072c2c087530e6e24041da8601133213cc16c89fb0b9228ea279c099012e3e541aa8f9c805b3c4401688ff05b213cc4a7c99d1203026c04c8f8889e7283447d85b513c100b61ce84f3005a3bf42da89e889e723ec2bb90631e5d00b61cd86890ad600b40148f2f09e61cdc4d287530c2a1daa47fc6891e2203440678099119a0ed439b8efd0ea615dc2da89d4919b3fb41ac8f5e919300240458f0312ce246479b8f1101a2033c04d8095013200ac04b89cf0142232416c8a3907c2233450981cb1f163a6c15383570c623a9c35d86e10769233651989cf01a2033c04a802d003623ec77e89e508020ed452083e3073a3b22464cf1101a2033c04a8099012e3a9474e81cb06ae284c75e8efd076900267818009144e232447d85a5142523267818009144e05f62d689e4801300244ad868901163c440be88fb20fe232447f417d92b605f484b88fe82fb00244ad868901163c440be90971193034c067809713da17ec4d0417d9e2205f2004c95b01163c4400488fb02fb3bd44a788c88013256c0458f11132a2334004909713d90026344809b012e02640048753019e0314014801b0b2215ec4808ee7047a050c4ab88eb02fa22da4abc097012a3e2c7a783591e6a3b72480c7530af623264648956919b26543a980cf018a026404b869f1202256483f857f12ae27cc47f88cd047a0b640e5821f1f0d25664ac909712ad25663448099012e0b644ac8ee711fe072c7ca83591e71256616c80cf018a00a400d823d028625d42d289069203033c0628029003625644f6907f1dce08f40a18900932b1cec39b89ed13e616fc502495b8a12022c78880d301a2033c0158097132a17ec4ad87390e6e0a9c1da89af133228641ce8f2f0396247250ccf6d06b23ff24d7c9af1412170c50c49af8b76172451549a58052006c76c8149028215fc0df843f0a01256e3a9857b12b526860e589999e7e0d647cd495b9e22022c4ca88c912b51a26068802b053e1a24153495b92b616944ac49958a12022c78888fb129e23244ad85ad12a923263a980d10052006c015869b0b0e1a4414f8273028623247b88f0706b23b824a7c0d3019e026c04b87170e6e17fc2d148f3864e0bea045c08b134a23cc4d088fb0b5a2662479c5a51349022e78189af129e022c2b588f3129e26544d9c737133b16043a9456b8ad61eea4cac9b30396162406980cf012a025c4ce86010b923aac0508f371329022e47980d3019e026c014801b0132025c4d088fb01163bf42cf85a10e2e1c6c3a985851d8a050c35c8eb09e073c0c4798f190b6a266278cc8fb0b562682781cf1d11f63c0c2d58f189e3b3ca478e8f031f323cdc2db89c49f3316d47814f91898e188279bc09b012a3cda7c5ce9b06b23a8a794c5b11e513e2638a86b89ef71af43ad4f67811206fa79bc4c709013bc62db85ab138d3b664ba8ed907223d9a403c861100d23be2b0877e82fb026c04c809711de0f8448982d91e723bc40be8f8691df23bc00d802b012e09dc48482651dda3e0c0be8f369ef309947504f739df2078c7414f67812a025c7b38ed89e6b07ac79a4f719ee2097c13289389ee3248413089829ed7026c04a8f478996120279ec6270c7d3ac64ba82d91d61))))) (q (q (q (ReplayFast.packedGroup 6 0x13b4390502f86fe32923cdc4ed02de1e6a799cf33037d40b61c3838514f140ae1c48bfaa04f21c435450258f621d3c3948cf2a04312c4242501f829a147280ec4c70b02186280dc3d1037540663608dfc90e721cc456875a9ce71b0c739501786f635a2486c06512190f961f28924a02b0dfc549501186f60e1c1c28a66a01f086c1df50098e6e1daa44bc8970e9d401e2a78ae087e713241f98484a00b15542a48cf0941b03c4506408d80ba0232040c217010140060fc9166826b07f409a4ffd81e2443a3c2c4970f093bd63968ef49d3703c474d4a3b856a28ea7fcc0f7244d3a7e0338e9e9ceb123473a41ed81e207b20e6c203039909a618482689feb0c048cd4ff181e2452a7f7c0ef20e13cbe0338f2e9d3b0c5474e49af83fe26ba75dc4991d7539c618b8e709daf15b476b4ec5841a3b12053c10b014d029610080a485b70c2416d4fed81ea446a7f5c0f3222d3fa624a9102914f124445348a3840a228a44fc30b113d226603488989f3b01747ce4f8b89123e2a7b8c2131ee13f9e1098f4e834708240d144218e8210824f4c21513d1239e08188e697970c8c5e54ee98cba3ba2073c21301cd1f8e18d87e29fcb06ac8374fe38ca628e27efc26505f13f6e2ba86209fab158c2804fd38aea1fa27e8c3ab13713f2e2b8853c9f93098445e4fc7862a0a9203dc07b0002003c0d74fc584920a8a7e1c2b5031622e27e0c3591d4a230a7d7c21d05151fe61e1803f056a0d647d7878d104a43bc20780c1051904461ac818b056a044401d87f902ae02f405a828d219a01e23fcc03b056a1efc83590c50f260a3405b87f89f7f433c8c84fbd8e3e0dca443c2bf110d3cce0bb8f3303813eee07f80ae9f730bb48b64fb389520c7c35786f29473087451c4faf831601fa7d6c241055a0a1a4d0c24513413eae2f7887c9f5301640a44fa78b4e16d42d98b889c5f2b8c2d58a4e833306647174fa58a5a42b27d1c56b0e013e864718dfd11bd3e7e30884be81f309041868286809b03e40264f9d859a192c12582729f37138c2ce4f998426052a440c72511021d627cacac315560dec58b4f8b878a11c42274f8984a241e27c3c30d06aa44022ccc1270b3242ba7bec19b01da01e27b8c4a70b2e17f27b7c63508ba1aca59fcf6f1ee22ccc1318b3e9ee3097c1308b549edf2c64594826516351bc604d806d06d60d8c853872107b600d2377c6ef01be1bc2457c625117a1b0c4574ee98e2a1c6c16390a7062a0a8202bc057015538e671c818b1dd13d7e2a685510aa637aa3c2c08f00d2143c0ff8785096928663298a189bbf09046ef4f5d8c2616242fd4f4f8b2e42ba7a5c1f501e620a2767d16b22f23b3a79cc2031e6b146c0ac4f2f812209143ba4f1d81aa008c0ec4f198e361412788ce4d0dfd3c0e1ae88889deb1b0c32a4edd848a458a75ec3072249069e15781a69d6f004c20a4ddf8556377a730c18903ea08aa72cc82b223e41ac891800b02b138d641987dc93eb189431e49dd861a47124b2c7b702ad250639287589277117c359492983f63ada493c7411e5123e64b2898d04ca28c22afc2650c85087600a80050439060e0c1857b0abd23562c381468abf060c2c3855f118e16b4468455f830615bc2af484980da01ac76e455f804605ec00c855f1092051c75280d901aa031c2ff823d00da3b6475e48498af6060a2afc69b02f63aaa0cbc07100da01ac737818b1ee9060e34d8f03030624ec037806b1cf6403415a84b100e201ac49984490d2e250425c892707de16b44944183927612c4038806d00d6060c34d89331e0614f449685491252112434b83ef128212e449341839e063bd4154893b0e9a01c4037806d00d6008c00c8183037a052427a81971cc2400c7ad80f10916157a0cbc2a900d600640128691056a0ab413a8e58830742740c1873b0e7227d477a88f8830742740c189dd0d0e3c640cb8f1c838f0f0c0e3455f8a26157c4248e9a832f1cec794418d81b20354038806d0bfe3c442fe418380e201b4011801913ea150479484d9028e060c343869111a9060e037806d00d6060c71f81971dc5060e037806b031a060c71a48d59172230c45f88d511b20d141318625117a1ccc86449f580e201bc0368019004a1a4413a89f51e5e22e445f88d504c63d2c2898fd09e5f0064012827500de01b42a889a3126625f450d815304c63d2a4fac019004a09d4037806d00d6232c496897713ea098c728818d1e953ca6038806d09c215024eec68711f23ca4797855713ba0a044cb4f2f93460a0450f4f299266155c4944f1d925a266c14089f89e3323e42a889a3143e0a0449948f9917223e4461495d80e201b40358e7b1c8e144c737493b92ba01c4037806d00d63c0c29e893b1cf6391c7308e6f06b2144c84e899a927725743a9895d1e061cdc39c806d00e214f406c80d700de1a5c49d86f7056a40348018f5b201e144c4fc8a010d8627f249dc7370e721c8c34d8697128e250449d86c321053c4627485409e07036406a8f029deb3bd406c80d500da062c0d08f7f1e071d4c3dd87370bfd3bd606c80d500da01ac3a987bb0e6e17fc73d818f1c8d3b7676c8edd03263b7e0c38e2e9dbb01b476c806b1c7b38f40c08e309db3066c0ca818b1dbd3b2614790d302bd3af6036806b1c8e061c7274e7981aa031c11e495d92ba035475e80d90ade) (ReplayFast.packedGroup 6 0x8a2966c3bf03221db2959c73f259a4b2c2f492b2a59b1cfc3b4876b077e1bb42f591faa5970ebc95c81051e6547fe55e92bf23fd4b2639b925aa58f17ac30e52c18212452295fd2c1257e0ee43b552bfa57e18549608752a58b08ec95c52c38af2140a960c737257f360c11c91528b8f1b742e34229935626a42d585b50b6e35846a48d3b09c6177c2cd876d08ae08a295ec4570b354aee18c8e68a5730ebc1d680e0a56f15e487e52b58bbe1872959c4a30ecd4ac6044816b0ae206f2452c8a50f614abe957838707122fba957ca99070a29b2956c0950136120a955c16306e51c6638b871902514aa675c85a0a54b169c2d989c6a0271d242a04fdd8e3a1c541b84fd78ce61c82763c4e309ce42ba760c26f0492428217ac2d905e921f62ed887c9b7f0fb427285049b5b36fc6f585af1b5936fe2d685b31b7d3ae604d92a485e70bcc8098ec705e23f72179ceb905da0bcc7604eb99d720bbc7eb4913a506244a953c62905b21aa2174c31305d1244e2748912a32f465c2cf4e4586260b9271cc20f02e906561be8383195d060671c8195030239121bac02f06e94a961e68034a0e341c41c2838714fd4a8e18e82e6a5434a1c632529f87b2119294ec37306de08540ba529b8e36193292ec0c924b945d61849174a53305ac8508799252f0c841505211a42216828bac39122e94a5619286f89253146c4945293872229a2948d21f0b414a3e3a392830e414a361b9928b82461c82944d28306dd4a1e66082d91a3540c63a49030a5070d2c9415285842e06fa941c34d00694a0619182a0a4ff28a450b85bb140149f60b5836c919b23343a4927b8e3e0dba91cca9d0b922a6a57ad23915fe172457a5279960616ec57e407b80d201ea93bc73d24e549d608d811d0e4149ce1a6836ea4e332c41bf8c009b9b091409a4af389e2167222ac4550a96156457944018032009c035807108021122571c4ef08cd115657185531b99093e240824f08aa41a2937c37724db0de453e526b908612f2934c7172155499e22586a8a4cb09941318be6a4c7189c3524e578d82395c3d852618b0647da7c8c5691f2148d691a82faa4bf16047c8525d819a180292dc5850ea5496626391fea48b133426180e0a02f405c681517da48a354a8a0d14122fa329a8a0c37b2281495e6ae837b19ed49560958502a4a7152c7004847908e1472838d071180149461309054a49b05341b652078606481a640c54f0aaa3202045c08b1125492e600837b182d42863a490a0a48b0dec6764ecf85fe3b3a82ac74f20aa3cf2921c5590a962bd2920c7a910a6174a72ec62709b61e0c42d88011cba13f41a8523f86f22c0a91ed12d1e7948ee312888ca47316fc2e18af290e721cc91bc6270d4d48d63fa8862a46709845324c978c52325a918c58720c548be1408656a457424c2579008a45317dc20c853ca37b13048de42cb8596107a913c53f0a8212ac2fe50b1889642c2911c32b0e0116562258594a4430fc423f521f894e119a726d1cb1c9a249290ec89b10d6195a90cc52f0e41282e3168a0aa42f0dec60350d786f6303282ed0d720b9484e250845708fd484625385fea41b0dec461520380da01ac0de520186f6268a8fec17506d947ce31486bf0d4d47be3958729194147b61cd83bea3d347a454f855319d547a62ad854f1535479619383bea0f341e42415021813a40828f0c37911bd47561e6846692831b044a04fd589c23f52548c38715213e561c38f94a39f15f428351598e8e45628e5c6c30dfd46fe1bd8d66a3730e1c55a51b386f635c28d7c625117a216c4308de910ca226c81c8ef50a1e24928cdc26504c62f82388c71106a1463e3a391858c661c828c0c0fd015545fe87d8e0b0b562f1a87dc5a50b622eea3ecc6270fb243ea67ad17f16a616ac67a517f8b4a16c45a8517d870e2ae28b9c37b070a303a402d0550e9d1906402885f06a24594320516f86f234fa8b6c3871491459e2d78bc0a2cb0f740958504a2c3342c8afc5b116b945568aa8b950b5e2f1a8aac5b70b6236fa6dccdb90b5e16c45c64db99b7216dc5df4dc1a2aa37042db8bc8a2ab16bc2d88b96a29b0d5443888690cad452e8a58ccb0b6e2d4a8a5c5af0b622d2a666cccd0b6e2d528a1c4e300ba01642824ddb9bb616942d58b9c9bb7376c2d88b9a87cb0f9487d51378b6a44da8a0c381154144de2d385ad176544c65fb837f194d44ae0978aaa9d3b040c74e47598b861d62892c5ad16d544761a287330f05446e14a836ca22f13a4466511186761c32887c4cb0c3944362658618866b0cf419a80e087e71d1420e853a815302a41f951078e6e1d9a881c055016143f611c861aa1f718a436486a4a1e312a40704da3a1e2368c5c285af1739368e2d885b71b4543c62d985ad0b6a2e2a873cba70b6e36b2872c80706a1438e24e8618a1c341543d84ef79dee3c140f18e98a1bf1274254870ca1bb152c5d64dfb8a9637ea86cc47b093a140427284e308d94336066846ca1970f9446450c7870a2c7285fc37b070a304a856caab070232c2854c381195541e6236849d090941ce024861aa0e30e2455544eb89d600d2830c43b0c31412e2638618a08f0ab432b50458e7e19e2821c6c31bf940f610781dea07721bc44186fea0731cb43618758a06f22f438082ab0cad40d61868a3aa06704cc0988a60a063)) (q (ReplayFast.packedGroup 6 0x275c39a8049837a06fc024859c8e6b01bc036836d07361cec3a389f91266151c821869913f919461bd899a8a3b1a7c379402d80761cec38b8977005a16e42dd897906b73c742ce402d940e1d0c4b5893300761cec038806f00da00b41ad9003128e3d4a1adc03b0e7624cc503802d0e8625ac4bb854f06b601bc03684db0a2e25cc4be8f5886b700ec1ad85ad12e50d6e39d89770e4624cc01d854f140e1cfc4c2874312d6249444988450e6a22fc28e802d00de15f4806876306ae3fea016c74312d61cfc4c289770a9e1c8c03689490ca61d3c449802d06b23e043b083551ed900b639f89850ca21d0c4b58723005a145c1ad8782805b1d8c3af873f130a194c3a1896b00de01b401649498e8625ac038806d12921d8c1ac83551ed1281e01d873b12ee26442e180d901aa17fc499854f00de01b445288d1873623441b6896a92fb15f44be49ef8ca62202423c8d1213e0d6442349338e7600ec499898d12ee060c39b85c31321251e3b183571fed24ce01d8947126616b44f149338e7600ec011801903061cdc4998587028e275c4dace79109116fe01d927f0b8616fc4f549338e6e1cf44da806d00d6008c00c83791266275e47185c31195251e39d8717128e1cdc3a189ad06f2237c2be90ab22a9251e38b803b01b20354037806d0bfe251c0c18a3f13fe275c4d6836d0736455c4df88a9068e20441cb81c30b3a169450849d786a60ddc3a5868b1285251e405873d136a1a6c1bb892d0b86251a405ca3f0b8627fa0cbc5c3032e170c038806f00da01ac4a48f751cde400c4d682b506da0e341cd880b22ae26fc3db90ef115243cc8948811080d26d64cd85c313612346037806d06ae0d547ad473b80761cec468898b8b62245a468c8d10e821d143a4898b00760dec478c5b111e1262e06c80d512d626444c289b50ace390c2dc85fd0fd20dfc48f83dd07ea2604312863d10b637a481c8699131526d64b5897d870222fa468c73b007601b40358023003223444be898d12e615544da88bf028e06024dac06d134701ac0118019126525f6468897d134626d24d3c37b134d26d63a4806d00d6008c00c89332419268e1c3897d91a21d2439d89ad1002480c8f048d18e921cec468898d135a0de42b888de91a31d24468896b070215c445f48d18e920dec1c38571118500ee8a88a25007627bc4be88d10e924802468d151144a23444be871f00de01b41b99200926705240de48d192fa454451289331446268c50f803b13de01c403685410a8a151c46885b9124a275c4498de9207228a44da85a7140d26d63a0807100da13a44da4a1b8ac63ca2468c03b13de45445128567070e23424dac5ef0a8924ce89b8699126500ee01d8a1f134744dc3458932916715f47ed489d80de01b42e6c71d0e2a0dca01dc5cd134601bc036836d073600ec8a88a250a1244dc49980d901aa3a9451485ff113a1a64511489d8c9e036406b80710df61b0c82186f70a22144c82045cf868e1e0a2e6d1510b9e2892205c43b0a0900ee8a88a25113a4544512806f00da17344be837b13460db41d5839b145226d41a3840b0a8e00ec8a88a250e5201c4037874f114a37f444985150d7a194c3c18a1f0c463fd22e6d151144a17342e7c37b12f91736038806d00d639040bd803b0a1222cc06c80d500de01844d1836d143606dc77283ab077628a42ff8f651eea03bc180922d0b9a173c85c4a1b80de01b44d1836d02f6102c03881b11e8a01c4036806b1c8203b44d1803b0a1244dc45980d901aa01841d58a290bfe3dd40fc85cd04561f443e69135227221d48cc912906023d347b08e651ec9102e8a88a25226e24cc06c807100de01b420586990d1625f45118a1f06f6268c1b683ab22f628a43618f7688174544512840b113b46244684801804600640a4440b80da01ac0de812b037e4544512897d240245445128729226e24cc037806d00d60db41d5839b077628a44da82d3068e09741a88801101237a444e875d0a1e1ec201dc50922a2289406c80d500e201bc0368f5300763d642878f5b0bfe25f41bd9036807701bc036803b1dc64acc0bd80711ea601ac71f9137126615f40d889d71e8203b48d1879710861a2c34a84410876287c50d8f571ea2102c1f1913a80774acc036806b025606f42be89d700de38fc01d80711ea644dc499868b0d2a110421d8a1f14363d5c7a8840b07c62832959c8d122a228948c4c38712f9454689b869b126544de4be838506ee0e0c51289a311a243fe2c3909ca06f3a944d14ff98c4a22a445588ad10ba21a43c490369feb1d1c33c4fdb87ea1fa2788c21907693a6e18f825705cd396633a9280915f1cb44574ddb860a3fe2134c1fd04d136061ac8ff49af744dc6ed41a3822e068a6b0c73d24b5355e18891889357019487f49a980ca3962133c35501f108a632990d1143106be0c28e9b20d6222c0098003035d069695f81a504523f6c6a44229a57e069495a85a71ac106964d584c504520694133422989a245446c08d57096208a435e89b31b06154c4d48d7b1e2224924d4c73f0dda13144d589a909a641442f591ffa5721daa3e1c5750c35069626984d1034a15a42f287c3064a14f420e86f2a2a34544883861320c545466c1915104513bce39f86ed0ed108a68ff8abd257e26ac4d48ef30b06134c26292b325960efc9668b710bd6) (q (ReplayFast.packedGroup 6 0xdec1c38b6b14aa22ac12e803b1152217445e8695177d00ee161825d120e00ec7399039073616e41b6927d02c6044c5d685c9235e2ecc5df859d0b3e09ac13683d900690f2634d8b26873f2c9c34d8bc707922efc28686d7073e0c9c5a9838714aa2cf45e28b7d109e220c38086c31155213e1a3826510ba200c2af835107ba04ac27e91cf17390e7e1e48bbf164e1a6c28686d7178a0e7c169869b16a62f1c1c3884e873f2f1c3928905164e240c13d8873052e2f0431286c3115e195c4358869115a221481c8e7323961c041028303073e2342439cbc716d60dec5a9484f8112295236bcb5306761a6c5e38725120e00ec1bd838716d629543428bc10caa213c169808511920e6c1d38b7d01c21b5c5e186c910e60b6459e48c986da41941df484f867619543428bc10c4a241c01d827b052a0a44164884f178623241cd83650dae038411a81bf20ae151c35a86bd1bf91b5e86f86d70d6523261df823501c21f8c36b86b48a1b2c9c34d8bc716a60dec1c38b6b14aa23245be83470f0e1c748508bad0e2a0dbc1cd86230a1a22ae3458bc08a1b1c947399043115222ac44688690a1a3bd2464cb270d360f245e38b5306f62dac3118bbf0e4a2414481827b052e2f0434c8bc5115e1b0c132865710d621a44568885207239cc8e5870110a312341029206909f1c94364865710ce217479e826516791e1e34c8bc48cab08bc2c7c3a9077d142e1cd827b06dd11ce43588ac87931a54593439f84ca2d4a194ce73225a22f2123c6290d821c941bf878711d221ec4a0820506521c04441888510de21a446486a70caa0c24287824705b20e7c1e48818848f0c241028247111a163c28784930c0a174c42883c9a23e0d6a194c7250d8218a43c3887b12820814474837f06560ca4158865710ce21a4437888511921a9c8e584930c12091c1a7850b0792163c2e9884f106611cc2274247871e091c8c5916a91d318a436087251cae1d3c158921c91ab2fe41bd8c1091a303dc24690bc908f40ec352480b80ba3ae2400c207012e0424884478381ee47d239dc06323411cd61608249053d08961ac82248ca3125c25a45bf8916154628984b48a2f0414035821923f113ce04c831b01c10d6e24883c708190d0e08f8fe6832f080c92341478c5e1ad2088c1470222262c01d418380de01ac00c802520a60b4a088c039022200ec1bd8ea511e1051e05692310071044601d85b111d902b601c8eb1015a0444752896a822300e475880ad117e0e0434d898c815b3a9446180ad06f21a6c46f40ad8d3626b2030c0ef00f901263c99190807302b4030804901b203542ff803b007226442e181471322151c088414780de01b446841118b86229201cc387007600e44a388e280730dec08888c30afa00e2088c5c30a8e01bc036836d07362292056c0610092151c5008977070a0dec496899b0d3223a44fe839b20861a2c4fc4061809202b44ff8061004600642bd88d4815b02b4030c06102f626d2056c06102f6012401d80230032051c056857b101502b6030812b004e00ec0c1898d015a03961bc89ac815b263451f806f00da0db41b9839b0686455c454880306a20e0c4a1869511f10186030803b1316161c0244061822200ea024c0d901aa17fc013803b00da01ac02481bd00c202b4072811191be275c0c140e58aa20602056c75313fd0186036806b037a0184465855b03010186036806b037a01c4037854f0302238c4eb895d207e40347bf8eeb13de0442024c801015a2804013803b0092153c2a88a3f09e6238a024c801015a280406c80d50bfe009c01d806f00da01844ae900d1efe0d6c1ac88e313620dcc78e891b0e3e01244e18fb10396285a030c0610b7d02b601180190292018405689eb0b5623f2056c0610b7e060c06c80d50bfe00ec01180ad01ca284448b90af032e194428985171f6119460368f3f0a2f072c4df435b8aa2062c7bf40e58e5e00ec2a7806f201a01b47bf8071207e145c42389ef01ae03540118019004a0504857817b1f6243cc3df90c513420b9481140ad830600ec4c6854f11da25e406a8023215e3ec40e5896c80c3138c06c80d50bfe0d6a016c499048208a2013c933005a1944013890b004e24440168933070e01bc03688c30e8e23641c2836d11720e6c821869911b9009e48888f70e76194439a802d007624cc013806106f600e2030c02711d20e6c4528782807316b44cb402782f6036406a85ff0e2e031c038806f00da01ac0308027004600642be90ab201a3dfc73d903f08ca02b485790491db63ec404983c7092200e407281fb23221e3441287b710ea103c14290f2922323dc01d89330e76153c2d289ea92170e1c47148f79e3a036439d80d50ca217fc47ac7170b3923a6037806d06d9194601689330e7600ec06c80d50ca225f42fd8f1d0e7e1d0c4a4889510de1c5c47b85a10896117c2d888f51216244495388e891ef16c42d788f692fb24cc01d802d134e1d0c1bd85a5133d19463a1803b0a9e194239ac02d007624cc39d85b90e6a1d0c4be85bb06f6267c4d3c71706b525f63a1865091870dec1c388c292e70d1c1cb4949924a269a39ac73b0e6a1cec2df85b9005a24cc38b803b0b860e1c4eb8049128f15f43c1c03b0b5a279a024c06d00d6012239ac5bf0b7200b44998717007601b40358a0106f6266c1c28387125a) (ReplayFast.packedGroup 6 0xac48cc87fb1bb546663298499223e44e420780151431465e07b830f0566281a4bbc47b12ed458e248848b1d223a4c04d85169bbf0c048b18ddf048a3a0c2348e868167000400680b2a327360473e4999a34638aa43bc179133204841ef48319cfa392c8e2434387723a2c0fe82011cfe0d0c73e40418916464c43b8831223e20ec2078783078200541e1846f00823a328c9c4a7013601bc0f883050dfa03dc24586cf0da21a7c3aa9193081e447c41f8783097e11bc301921f1ee200c473f81fd03e607ec7458e811cfa0c841b280e1232b08d40b95193878241a42cb8e7f03fa07cc4cdce8b07723a02362c7550bfd0106253809b060a1bf4245899b243e165c2c9869f1cfe02340fe81f303f63a0c7458e811cfa0104742865305561b3c3628288808301b40f886fd01ee0c841b280e1020238ac15e9151008223e4743518b801e0c1437e80f7091601a43d691b5108616bc25f518985ba46163f18e86a2d73a248a8c30501ee0aa45038e850dfa0b0c741803d234a01f289bc2a905920b3c742802d1d0543463e680f520f605ec0d68e950c2208aa499c43f1d1a10cc2228e8f1266194c1e190d101220c3c329889f09320aa41a988fd1d0210fc74683c300ce11142238e931d2a103c07a911f107e448c3e781f903e611dc895ce97068639fa884c6530786126420a4f55891e03c415e86fd026e468a32fc65f1ea914ce0a585028a5315c47b345218a521484390452d8a5a14cc85350e39db22bc286fc5390e4143269418798a17b05c4798c7490a7d3cb67968f31167204c45994f31825a04bc62c4f2d950e29140998a8088f311d4796447788e23cc423b8e9288e311e42388e90a1770c0c39d4a0581e228143c3509f830a0572841c20902e939662568e590cea00cc20f506583ea144c0ae4f9f89163e7a829c4710f0e1a84824c83d10661142820c353113d40fe02d81488f0f11c43c3503b81e212fc8d69190a06f126c87c5033905226a4009840ca05f08c430d502394b22e840988b569db340cc8958b5e9c7b16b42d88b228bfb17f47c180e083273b640c98e3c9b4f16d42db8da6a01f08e41df49d993b2152c2aa89f293b3274c2a789d8a01b17ec47f4ef782663bda801c57523ed3fee1fd92ac9fef0fd47ea47918aea1e424e3cff7139216944e34ff78b5216bc5044ff5803600ac13b49d581ee246a4e2d2a513aa16a44e24f8381a6033c04d8097232d0bc617882ef1e1527ee04d809913f53dce7b98eec9d5b3ab47c181e71df1159606980cf11f615dc2b285fa9d5f079c7574fe381a203141a04fb1a23e103a7c0c13d02ca159c0de4f1987f63c643be4b7d8e7e46125bccf8116fa16b45bc4f818b6216d46c644ef806213bc706c5a112ba166a6cbc80512012f1e5d385ad178d2ef62d885ad173d2dee5de8d970b622dea5dec5ab0b4a2df2307cbbd0b623832302c6050c1e420a7bfc4570bba166a7bbc5af0b6e2df21f0c09901360f827bac5ef233d3db676a8ee90d693da61bf8ca29ecb18340fc822a9ec316e44404f5ba32a376a57ec38715f93d66254859a9eaf433c0ad4f53870a29ba2a2c42f0a893d4664f837f17dd3d361c2902e9e8b165c833428b84820abc1454f4197ea340c1308c5c991f466c647825f18793cfe1c28a749e53432431e4efb80762f224cac5e313293bbe554826516153bae5d3813116b93b960b9802f054d2c2626982370c412bd657a9279161124b607b892c9dc70d1c1ccc2d9073121ee91e887a9dbf1ccc9174edb8c621b8435a4ed18b46044c2a24ea384c23cf273dc3d90b2611b248ec36f06e60854946891d02e92bfe57f85ab14a939e627185031cdf16847cc859a8163014c0584e4387f61402720c4af257517e63a085f90ed538fe25784a7039132ee274929e98c3318465d82d91a290cb64c882b9065926e632a83ab13720efc11a85c69c731384701c74902d61502389c4e10e2537d6477856118df016c2804c55873a0d241ca4a298e0e3eca512c119023a1672511c099063e4b0250fc1eb03c23a8a50bce03162215346fa4a118e2e49ea160c2c104920d94190829e940f12647f14a018dde1bcc257876a93ff0c7c17349fd8c32042430d41e39d0a3bbc0f18efa93f33a347428e8f093209041e1822893df31245ff826517cd27ae12f82611a25279e4f38ca704be31ba4f3c26304c231524ebca3312ce09944c749cf81c200ac14f4991807a26424e5c03d2321270e0179056936b00bc0a049b1886e18824d3d2750281267e0a585a084af095c172499b894e273a4cbc66305411b5e32586d6865b46541964991857201e24c5c39b201d25f62bc81c092f3048c0bc4977893a47521cbc349072d25b61bd8aa692bb084c0ec4949842e05da0c9c19304363b6476f494786ca0efa499c48f09323b42496c3052176376a48dc24305da272a48bce891d06464c743491183ea47ac0ab490b81220bfc17690bc920b43942af4903953e2a6c2e18aaa91fb481400e908891f3094418d829e91ef047c71c48f1894a0f4c20f48ed8716103c474c00f002a458a468c49b0da5232622f85a09157177c2ce487386460a92435c5dd21c6166a427c16b037d1e1e24484bc8daf017413b43db8e3616742d083db243d14362538464807700ec5a943c9915e0d54194439f852e0db201dc39f164e1e1c59383c9178e)))) (q (q (ReplayFast.packedGroup 6 0x18342fd8e96a40f07dc1818874a33b0d94745832306c60dac40c816302ce01b41a9809b09520384071919d1d2a06ac74092030b8a3a1a901c1f701220c243d4881b225e48060ec8e7ea3f31abc17351f781220c24891519d81c612a404d8073064605ec2a381c1020e3a2418182bd1dca1e543ff83310df6198c7d986f31d9a3f8634f89169033059c036817b06a6121c2168e2b103247dc8ce8e8f092212647f08e911d323a1404d832301c146760b5919d1fcf10ac7494819885a38ac05c80c102d605ec1a988191d26122c244848f1d1e3a4474c842311e23a343278675231a3a143c682b521de0a3240cc42d1c56121c0b5816700da10a47478fe7092e124424c8e971d223a643098819013617fc2fd8e850e86164c1b183230e4203844b786ab0cda133c500442d835a10b28aec42b1d1d206603980bf0182121c258816b02ce05ec1a98fe71d1647e474081c10c2617fc3aa83a3103244d489c915ca3f301b47168fe0a3c70c041838e8923c63a1a89bc4a30eca184c2ff4fe782d6059c03684870922125c24c8e911d2e3a6404d87651d8617fc30991f6885b06a489b8e931fce3a2c2168e8f09321ddc1928e98a26f05ac036848b0912123c7478e911d32026c1e988f1226e1d1c33a8083251147de0b591f7010e07028fbce2d233b122c244848f1d1e3a4474c866111e13f9e7f3810503813f9e7f381c09fc302e40608487092212647488e990136038418f83191d0e3a2412282b31fc20a1a7f3c16302ce01b41a98487085a3a3c248849709323a4474b8e9901360384191831f06323a147438e890562486c7f38e7ea26f026c246848f1d2e3a640438ec2944306ac8bb43cf879e2882772c06f132201e47418037049200fc01a83cf1d1921060bd81a122ee3a523e7c0f5078e01a4244809300d61f3c74490bb1dca20d441f912303ee07e40fa81f31d163a5c73e8e7f023e21047cf89df9d2a06b48bb4841812e122437d86fd1d323b0c4ef869f08a6162481e47cf81ea0f1c244806b020610fc23a91371d2e467442081f703ea07cc7458e7d1cfe06b404b8e951d861f3c74c883f223e0d6c20785090ca6243c8f0c3651d0921068ce817b087e11d48ea80f5091218443e788410fa608aa8ced1371d2e10fc23a8e8d02060b4407a8489088e43b474a801d0f9e20fc88f835b0b7e142473e9163842e05d289bc43f08ea03d4244860d097620fc88f91e106b53b9685d911f06b6142489c8ee503ee07d40f98e8b1cfa39fc487835306ca3a147d682b1050e3a0c11f805123393b9685d80690126122407a88751076111c07a84891d2a3b943e750bb85fa0bfc18083051d0e3a1474c82510592265a772c43f08e93a760348e8901ee0ae401e807d0f1a20948778e9d1d0a0c041209197050e3a641a984af09523a5c7488ea906b6080c0ff85091cfa243c73f4e9d9d1203dc15c803d00fa1e5c42187950ffe1e3441284871d3a193c83d8e99095e12a474b8e9101260d6c284851b0a1e39f474a81ab1dca23dc1b28e7f1d1607f485d507b9d120ae407b830522d61bf476a832f1d6f0bb47434e9d890e03dc88c8e9109523a6437e8041808212fa111c03d04452f7e0bc8e7c8eef125c8b18e9688e30aac7428447087e3a547468301031e0ac41ac84451d2616fc415882d20d643140ad8011050d0aae0da8e99020201ac20183230cc60b2476a82a1054a3b342238e87003e00ac1a58e831d2a43b484482ed1cfa0adc2898bdf0a7a3b0c3bb41b58d7a47e48fb8e7d1d3a3a24155817b1d6e3a1416491f90d7a47dc73e8e9d1d120aac0bd8eb71d0a06d424c810100d610fc74684b51056447c835883f08e20d4c1ab88f91d163a1c1058321216a273c74182b705da2f7c91483b488e301ac0ad815d15d607c41008203012e3a2c74b83210a2e038474984a708e21e0a75bc305093246943298359051a1f843f2906b105e3adc0ad4e9da3f2126421f8e8d096a20ac8358e9d02f641ec1ab9150a0f7057410091509d3b10fc746849923f2111c74a84b5105641ac83d8e83226e3a741a983bb1d16063c100815ca26f100c74282ad13f10aae080843f1d1a0f0c155844521da44dc74942ab820210fc74691f9093201ac01080511d060aac74284471d2a111425a8e93104e447c37e80f7224e20fc25e84bf08de11dc3048e97041a129c90f84f30d3e0b7474342ab85564424329882d218a28aa8fbd19b1d3206a421f8e8d078647dc8fc8499081a20ac4168853218a480474482d1088e41ec47e8e951d060d4c3a483bb1d160c447d68e8506c63ba4390852f1d2e08143ab8e74a4033a6424c91f9020206a421f8e8d0786103488f883f04121bf407b84bf0c0608f28fcc50923f239f48fb843f07863a328fbc101041206a40ba801d088a43b4749913705a23a228fac50923ea47e473e820923ed47e628991d4a3ef04040d4817511ee05dc4ac801d1cfe0d4c18c8325063e0c8c22290ed1d123a2c7438e851d260aa407b824500ed47d62578e9723c3143c8eac4471d29462e078807ca2a30eec7455137a26e454471545c58d5e3e22020c49910fe4464209918b1d2217140208e96a39f129c73d51c582ce0dc28dac18721e516661a983a907763a042cc81f5030e2bac0ab51ad878e0f1474784271d193b760488edca34b0acc71591a19bb6466e2228e929bb7) (q (ReplayFast.packedGroup 6 0x9441298321043218cc73d8b7d076939ee35a8e7aa5c33a0c73e85131d2a146c74b823f0056009407084a1094e3a4c748927b02ab0f1c034803d22323fc441381550ee94b7e33182511d0e09247418509006600ac01292db1d1e146c2898e971d2a12bc761876504323984762913702194b761288e8704923a0c2848033005600941858e9925ae3b0c74b851b1d1e19d496dc4ad083d4b5e1858e9905fe3a243318e60a5ab08540bc51f5a33610fc746836b06c63ba439080171d020d9474592bb06a603d48fa80171d0203d41b583631dd21c8409183651d160d4c08182c5062a3b541508e87003e10cc95690ed1d1e059c0349202a3eb193c33486631d1e3a64034848b07860c44207882b223e206c89183a3011e1d5c73f80e71d2d462612c8f9f85763a0a7b2c1070f7927e60788f64845b0aa419184b105920b1c16186631c563a241168e83007a1de4747918b0f1a1e4c89f87d313f2037474e84af1d023a5c7b2c19b1ec927e674483230de61a7c8c44779807a198c25884250ef23a3434f918b0f1a44fc41082dd1d0e3ecc748847709120f142284913858e3a223bcc323095a1bca25ac3d3013601c435e86fd1d1219a47748ed51f8e23c44898b1e8487005c74080f50806111c21f8e951d1a27e4164804b1f3e1bec37e88e71d11012e02583c301ea122c034883f1086447c2df84b5081e39f4284850f0c9e3a5c76a82171d0e0244121830b0ef21eb408792bb02f11666774836706be1c8421f8e8d07860c843bb80171d021f3c748840f105641ac2cc4fad8cc64a0247ec3c7081d11c63e78e90859f0b141df42ab86ae39f20dac4311d1d005e08084331d1e06d400b8e991d160aac74482d120510aae85d82ab1d0a0b3c238848b233511c621f8e8d05563a140da8e99217647d425a8471105a39f486288fc859f06d474c82cf1d06111421f83551f5a3a4c74687e509160f0c41791f50819005e96b92d504160b441678e851d06090400b8e8906023eb43f2882f036a3a64192877723ea12d496cc43f1d194b5e0da8e99064a1ddc8fa92d51d0a10fc74684b5105a43141dd8e89060211c473e88fd91fa06a41a98e631f5a3a0a96ac4331d1e0aac1dd8e88885310a47495205a09a3a0a09dc4311d29005e74183531d0a019c1ac8e7d027648140d48e7f021e05dc21f8433088a023c2848e8d1d1e3a4c025848b078603a400b46cf81be036c3aa87571d2e17fc30186170c263a0474a8189045503de18d8e8701220c5474483231d32019417e80df01b603dc24786fd0f5a1e9440f90eb0d9e1b4435087550eae3a4474b86010b12165c73f8aeb25a70e440ea52d1840201941ae8ec9224644cc89c8011051d3b26005800d1d914b3e1908ddb1d094afe95f80f701220bf48d5c5090c9e1074747806923554b3617e8315062e3a14745824506ba4b2e14790d302294afe74c8499083a3a3a95dc1f503ee4ace73e92a786ca3a2a945c1212515472603190f910ea39f40f981f71cfe3a2c1b2890e90ef090c18382af0511205e0818e2b007a042c74980e301920304244848b091a123c7488e8f1d2e3a6429a88f110ee19d41a982bb102e3a12730c1031c5600f40838e8102163a4c07180cb03ea06149538e851cc2122424592ad1d223a3c15082a711e20aa41a9850900f2433c84f4e6181c6040c71581071d024a9c742818503ea00f404880cd019647247478e6105420a9c154835300f243e43c683090f6e3a2c0ae835f06ce142416551c9820e3a040818e2b030a07d4048806302163a4c07180cd019206bc28d89cb0a123a5c3c68797226a21d442191f706163a2c74c87c90eca1bec8e485fe9cc3038c0818e2b02163a4c0838e81254e3a14129825500660614066841f0a423a544e586110f261f4c73052ad8912122c2468e911d1e3a5c29688f0a54f07d41838a3aa54b05ec0c2928982e639f293fc2ff05da0cb25efc5090a362f7a4f0c20303fe07e473e8e7f1d0204ec74e8e2a8f370c8401781250f361c848188745054d1e6e087802f029a025c284832100de19b415082a705520d4c93f815b0f8241ac417879325123a3c3cd8ec313c21aac1ad8e90a513084404b84ad01c210cc0718998a4ff39f40c7818b1d2a49ee2238e2aa4f320943db927906a60d9473e818b02b949e63f387db1d1e491e3278412a47b14d474b5171891a45c2918c5a10c0148b651d8e84a4531a7c173520781363a442228e9323cf10cc3e78e8ea3c7193c38386f6a36b01ac08180e0886b0d4c1b291b51cf9058e74b84350a1e3a540d58e8103f243bc40c835302f6018c07181631d160d9474282b523461e4c3e991e310ea003414351e383f2038c06680c9018e478c9168e9282c707e440c816b02c605ec03180e3019248bc90388751d120c34188810b1d0a3a64749919d0c1a3a44115920d0fa248a48f3522f811e480221ace971032209411a8e8100e607040bd80e3081a001c1e191911d1a1e4c3e9922f086a3a4a917c1f902f648b6306822aa4530aa415d8e8300ba486a75cc0e3018e468c4e59191056a3a0c01b8e8504923ae290ec073020e06dc40c816b038205ec0858e9301c648342118e8f223220bc3cb91a31396464415482b51d0600dc742921b8c96482a906c10b1d26041c74080e3019a03247468475231a1e343cb882110863e2c25d85890c06) (ReplayFast.packedGroup 6 0x7c406d89dd01f203bc74180a71d111fee10582151d02061473e45bfa5ba0174742806703e243dc0478e7f041e08444188e8a8a3f0d747454139a3f23a4202ec05d02723a0400b8209206e38aa09cc05d0272086c28f8e2b058a061c73e8215077d147e0cd805d8272244c02e80f381e603bc20dce81002e38aa02ec13900ba1fec89a841b02e30b24715405d82e204e402e851f1d1e0b0c74186690fb63a1c17f91a88a3f147c2df87b70272203474582c31c5606e4741480d83e2085410882191cfa2bac79a8e968b7f1e3420d8e2b0a3f0b2409c441b82720b1c1618e891d0603bc4c8417182720b0c09c8e8302e2244a1c6c209040e39f48798e7e82e305c4715803d06a6017407780790f1a1edc14981b91d150a4e105821504223a041498e7c837303bc181832d05da46120b8c139002e0b142c7413980ba032409c8215042e08247458e971d0205c4715841b02ce43b400f92ed132e23fc74c875714fd05c609c82091d02066c0dc813904123a040768063042e3a5c10a8e8b00ba07c406480db00f21e4c3ca91350fa620343ff8171053e23e41248e871d063ee48fb8e89093612341a08e990e123a4a0b8c13904123a0410b8e9700ba07c41a9817102ce29bc1c6822b0b8623fc83841b98272036c06a80cf007a00fc7418e8d04920a8414f874706c605b41e7413980ba39f40dc8e990b7e04e428f45bf9cfa005c74092eb08360d4c2df8e7c96fb19a4150451f9cfa01740f88e2b23562df4076851f1d2a306473b900ba0d61e4c8d14ed393da3a0a0dcc1b9132d39960c58e2a8ccf061c74041b99cfa032400f81b90cce106a0dcce7d1c5639947158e7d0436061428f8e9503724a4a732c18b16f9355e246873a96fb3a041058e8b041a3a5c1038e7f01b62df414f899706a63a6487987bf103a355a5bece8104163a2c1038e7f00ba09447438391045e29a228fce2b00ba03b40c28b7d1d32265c12482511d063a1c01e80790f1a1e543db87ff1cca147c7454e6583e2084496f8aeb02b12df6715818501da01740f88b7d02723b4c0008003007a26ac741830506163a247328e869da7061402e813901da07c4805807900163b4a805d1ab00c601740f880ed027246ec87b8e7f062208447454c199c56142402e80db1d2a4b7428885131d2e3a3c109820d1cb239fc7408e9901da27b409c91bb007a3a0a20dc05d0192036c14f88f9003e10cc8768e8f0836005c805441b9d0e0854107821702d206b47458e7f1d2e3a541c8850f183101760f880c901b60aa420d8e7d042a085c1048e8b1d2e3a04974805d25de0a9414f801f21da06b474a92e50c163a6424d8757087e19a474686511d1d4bbe15492e900ba106c73e80c902ce43b40288e83056e47d474452e9883639f41048e8125d238ac976c19f23a94ba680d841b85524ba420d8e2b03160172974c2a90192036c14f801f25d205ec87691ab1c554ba6154805d08660aa406d82a50cc63a3c154805d11f23a1c04881f11d32126418580171d02111c2228e951d26144c07a903288374ba432780171d020aa433186691d323a3c20d92eb8312475220dc43f1d1a0d4c00b8e81233612641e180f50836103c745882b042208648358aeb032e3a5a974c2a90192036c15082a5003e199e1a990ed02f616fe00b8e81088e10fc21984451d2a3a347478e9320ca41b42df405d81b638ac02e8ecd1f3d0176715806303e2032406d864f0cc619a43338e991d1e126402e8e7d042a083c10b82091d1639fc74b8e8106221d5c04780ed038e1e9442c8e8d224e215436886fb25d20a7c47c823f1d0e0b6c19583411d114ba606a80cf05360aec1b1816d079e3a0a02ec6631d3219a4747849925d64ba474b820d00b94bae71580db053e09247cf405d80ba3a02974ce8f0a36193c0f8835325d1265e06d8996a52738ac0f882491d0600f497592931d16082c10a821104323a0473e8aeb1d2e03b42888079219e0562949ce2b04924bac1288e8725da3a0410392931cfd4bb61288e871c5609249758e83007a03b403c87950ffe147e7dc851ea5d73a0c15c851f8a3e3a22974c15d25cf1f04417890ca5cb036c97281670cc60a92972c0c901b643b400f8996a5c708240cf8e808ca3143c32885d725c3214c41552dd9d2a392c0ce82091d0146ae0cd8e81041240de0c58e7ca03739f4104819b1d012df624c848f08523a3a486c51b082518ce1348e86829b1e343db80a482731af41a980c901b60a7c47c82a504923a1c7418091061618cc0a681391c5518ce1ab8e8a80bb0aa4715805d1f3d147e0649028883707c418884990836146c74b82131cfe2bac04789aa883726a44868091001e3a1c20a864f1da9017671580ed01b609244f68ecd1d1e193c3318e990932071c746805d0c9609d2149d0b71cfd055610d8887077d053610582191d0240dc74b413985260c84015801f002e43b409c8e8f0862106c80d4139803e0a4c00b8e8121da09447438e990616024414d8249064200bc327849902aa104c09c8e7d25aa199c22290a71d26147c07a8e9703f246aa09cc17b002e3a040a681f5135203d409c8e9282ab00bc28492d51cfa4b8428d82191d2d01ce1288e87012209247418e7d25ba0c8428d8e97043208fc327807325be3a6424c92e10c663a440aa8e931c5a042c7408e89057243e2319c0cd0536))) (q (ReplayFast.packedGroup 6 0x3a1c745878d21de0ad43ef40a78626029a030c2b300c107c632786531d0a077e1638ed4809718340fc8e8f0916077c32786531d0a0b4422382591d2a3a0c328804b0d863fb20efc60d03f2086c2dc8e8f0786122c07884b10022103c415911f10a620fc7f684471d2a187c28786510ba61b1c2c481f10f0a27c473f81df0a7919667468e8f0786122c034809b01e2004425386591d321ed474087fb00d6040c8da91d123be0c5c7428e871d16194c0fb8fb123ed1fee04d84a70cb23a643da8e811d1e3a340088e2b0ff6193c3298e8504b20c548e88ee9058e3a0c02f8ed51f8e0a84743802f1cc239ec3788e7c8ff7122c078819b038d1ed6747848b01e2004400b81071c5647447428653061e175a32cc4a71d1e3a342588011063246d471584490e0e196474081071eca474409a8e7d0ff23a1232cc7070022129c18c91b51c56122c07887b50c9e071c0bd81851cfa01b429391771292007401881230cb24a3a3dac03f0786122c03480f11f661f247438e8b012207dc184873b22461e9489a918d02f6061473e918922ee3a140878f2e8c6703c42588e9108ee122425d455d8632452228fd1f71d0d0a4e076819d2321081e24c806906160244103820504ff06d4745420781e21264034830b012221d43c6820704fe194c74282591d0600f48c4807c84ff02441858499040e01a40788859218a1eb441788750f1a00443bd887f121a104c0038e7d0a1246448c4817b1d0a41040bb420780d203c43d6882f10ea1e34008864f0ef621fc48684130552001c73e8509232205ec0ba8177005e00741a681230576282c1398e8283e303c40348017087e3a0474681f9224106d607883bb1d0207e486d89f8826b04d4742813b862a0b1c1a04135827638ac327848b01e201a400886531d3212bc18c86f30f921a7c74581b523be03847438097048a04d473f41b5861a01b473e8201147504ee00880171d02481c3e78e91094e47448da8e850632194c74c40f99352103204fc01105fa0c148da8e8880bb43144d0401181f23a4c07882071d1e01747428011091a3a5c10b82190426083473e8e8b1cfe3a041ae809f1c56061485b80f5a0d61e4c10540bba31a3a3204fc2071d1e04ec02e8e8501f23a4c008848d1d2e086474582171cfa0d741068e8104262bac078861103122442008c0f91d2603c40f880f51d02004474582150422086473e8aeb1d2e18340c3809f1d2a144480081590f82212c2da855c813f027c71582070369004607c8e9301e209fc04f8e2b017603d474082071d1e0174742806703e20c343d487d3002239f410b8e970c1a08ac21892e31d29004602e8e8500ce03e474980f1017607c418691232272081c747835d051e004421889ab041f062474a40bb81f23a4c07882071d1e0174742808f017639fc1078211042639f47458e9725a2144409d409f81ea3a0407c8e9301e201747428293011e00040058e7f041e084473e8e8b030a3efc04f438da3461e343db924e852703d474080f91d2603c41038e8f00ba3a141498e990cc21094746838d061a0c1c1808e8b1d0e3a2410c87fb14523a5c8c684770c1a1ed21c6c0f91d2603c413f805d1d0a07c48ed429381f23a4c07882071d1e0174742806703e246ac1879123226a082e8c685be81eb03e474980f100ba3a140f880170412082c7158e7d206a3a2a078c0f101ea106a13fc2071d1e09fc142c4331c5509fe1c6805d1d0a0c34142827f1d161fec8058292871b081c747838d0a3e16fe2128e8c8a3f4b7402e8e8500ce07c401f918d0b7e1e3414087b710ea023c0058e7f02ae083c73e438d840e10bc747420781f23a4c02e8e8500ce07c406e80db0916081c73e8215041e085c1048e8b1cfe3a5c740830d011e183407a91230f5221d488f881b1076147c715917109761bec1c6850f1d2a203474c89dd0c9e1bdc3aa843b1d1a00fc23b873b1f660a0431949dd881e0f0c21d8e8c901b03e4749851f1c5601747428067040e39f41048e8101ea122c1078e7f011e07c410a8e8b061a448c89a911f2356194c8c88007081d175e15a8a38871b017474282071cfa0854745830d03e2083c73f808f01f23a4c1048e8101ea085c74b806722e21bec24587a910a6448c88f860d01ba036c1c685d68a3f03e4749848b040e39f41078e7f011e07c402e8e8500ce082474080f5042a3a2c18687a910a6448c88f82171d2e037406d91710df6111c74a850f1cea0e362098ebb0eaa193c37b8e98840f03e4749848b00ba3a140f8838d1d2a081c74080f50a3e146c74b821904263a2c73f8aeb061a0d7404789ab030a49ea28fc0f91d26081c740848b01ea06bc715838d23a9081e07c8e93091601747428017040e08341058e2b1cfe3a5c74580f10a3622821c6c0f91d26122c02e8e850a260e347408017040e082c7158e7f1d1603c4450438d81f23a4c0f880f50c2206248f5818900ba3a14832880d0a3d03e607c84451c5503e607c8e8b04323a5c3fd82151cfa0844575820b1d0203b421b842b1d1a3a3c01f8fbf1e7103e602e8e8503e20c3407c8e7d041e085c1048e7f1d2e3a0404780ed071a30643e689dc98330174742806703e221d424b915c93bb08ac305899788823a521c6d01b01f346ac02e8e8506ba0c340f880f9071a3a040768a3a81f3017474287bf218a0ad402e8e8506ba) (q (ReplayFast.packedGroup 6 0xbc39086310c5a0b9c743824507221b2c16d82e10d423a443f687a91dba43d415481d504e61624741906904c23a5c3b787571b391fb6018802300520044243848f08ce46f474946cb811e027c08787ed224e43d43d281d5093212542c48e8f20ee3a422d1c1fd00ce023c1c889a11a521f8489c881b22461b2c134422390b22074897417184463a3c0b883651d1605bc1b5811f1cfe048c011802900221fec07180f101c23a4c24e84a309423a442d18e991d2e1dbc2c887571bf2143c4cb47fb84463a3c034811f1cfe05c41b28e8b03fa0484091836b0e420d4c047809f0ff63a644268e930916216440e802f225e3a1c35689fe909b047c73f817106a60d9474582231d1e1fec74c80230052004496084a301c2042c4a347fb80d207f4047809f005e126442c881d225e1b8e1728e868cef0b24715866f858e45aa111c11f1cfe05c41b28e8b03fa0484091836b0e4205bc1a9808f013e00c433792db11e2107c74c8e91090e127c2558e931d2e168c3b780f10b221d5c50a918682e3048c090802f054e05c474781df8cde19dc39041718246048401782a710ae3a6414f811f1cfe027c2018171059238ac37181df03fe3a5c25384a11d223a4c111916a8dc703bc489466da452114a0efc857059238ac74c84990552193c047877a82e300bc14f81710052008c00880e101c6048c090802f054e215c74c8499053e0aa4327811f1cfe023c04f81df0ef50c261618e8283bf00a4011801101c207fc0f98e971d0238b4734916a816f00440cb815702be3a5c28485130bfe3a5430a8666813f0bf41848e99005e213404f8663054d027e1848e99013e3a3c0ef884d0182043c0088353069a02dc327866d0dc21b8c42b9031024613c473e86011d2e4b9c0cb40b786a6213405e80b705fa043c01782a105520b1c74483031d160d9473e817103161fea184c1df109a0bf401786bd060a3a2418481c90b330b1c15042239d1e0a9c14f88870c9e0aa41688e83044638aa184c3051d12213417e802f06120b1c14f430983be0c2c74386b1060a3a241888e8b013e3a3c42680c1017a02dc17e810f005e0d4c1a6836506ce1c8473e81271cfe0c2432789491c5611142cc8e929293062c0e381571d1a41ac7ce879313963a0a184c2a104b20aa41628e831c5600f40c591ba813f077c42683091d2212d474c8311013e3a2a25ac031005e2f2c33a86ab069a26a204fc02905fa008c00883091d221294070884d005e0c14744809f06720a7a04fc02905fa00441828e89111e3a4c1848e91094a008c73881df06163a1c358809f109a030405e80b7021e00741a9834d06ca0d9c81887211cfa064c16584f102ae0a5c2a187c1096a11bc9354309909a00bc4a4834d06123a2c1b289c31d320c2c82b8e86938739f4018867525b613b43cd812886130d340ef884d00620c441848e991d0e19d435689a9a0624b6a4a4c44b03be213417e802f054e2f2c0e441df909a077c74c830b1f123a1a0efc84d05fa043c0178949095a12bc2548e8f1d2e3a444d482a706a6077c73e851b032e41b41ad41df805e213417e89a9054e048c1b583651d163a6c0ef49a992921bac32784a91d2212bc74b84ad1d1e213417e810f005e00441738e8706123a2c1da89e906a6073473e4949909a0bf40118029005e004407082e71d0e0bfc7448663067b1bcc19e82a090af19b47eb484d9d0a0c34745830713863a1a319c4a90d563ad22e9c609091a03c44218857097611bc2a184250b123a3415785d28ba338ac304848d01e21094746918d055e1e343cb884d1086174c89d858908de150a290cfb31d0d0abe038860901e2080c0ff81f9040a39f473f8e811d16025c08f81a1231a1e5c421863307a612947388e89055e142420e84a5007e182424680f1231a40ec3c687970df61bf442688431d3244ec8bd846f0eaa150c2c485d0855f004420f81750cc205ec7aa8e9884ab018c03886090a8e12340788011224621d489a883b231a44ec319817b1c9611bc04d83d3094a150c2c492410a12107c12a81770cb60074278928e84ab018c30480f10022448c92091350a22463473e817b02e9094e157852d1d2e094c12a85211d2a182474c82511d0e0c2c048848f01e210942198e8d1c56018c41e8b1f09d2429c29c8e7d1c96080c85c918c907b123c2588e9108ee18cc35083c520910abe019841f11e24b6c24384ab1d223a6474b82af1d0a094474386a1085e10cc2128e951c563a3423a8609078a412489d42af89563a5c243842f0866109474a8e2b1d1a11d430483c5007e44ec506883d055e20cc741845104961a847434911861e146c32992ca921b019403391e11cf9212e2478499092a3a4c7478e910136223a406ce8101c63a240c281f506a6004415e87b50ff7402c0ab47b5821e076457541df86123a1a009c201226a019407891f71d0e1e34412800b002621d418683031d0a3a243da8e2b03be193c33a887f1d1d1ed616286631da91e16100806501e2061432886c70f1a44d441287b7213e055c284800b002614f474c8e591d1e122c43f91f70c9e3b5474346c781e24642328c20100ca03c40008007000600f40ab8e830f82441412c882f0c9e21fc74786751d3214f62478311224501de0338245012203c415a835500ee44a473f91391d3e47dc74b82011cfa047c42091a28437) (ReplayFast.packedGroup 6 0x1fec0e984d70e421ab41da8e8706a605bc12291290fba44e4893883322460b840e7836883a7004411081d31d151fee00881210246088474584cf0dea3a4432783df0fee3a3a37ac6ab03a61c82267c66d036a00a4011801101de038407182211d1605c474281230242047c04f8031252a1bd432783df0df63a3c3fb8e910ff6119c23784cf1e223a4c1a9848b097a470c14647f7836a00a4011801101de038407181711d0a047c73f809f092223b40f98e81002e28e471547d7811e07fc3b0d10106a60ed2336c1b50052008c00880ef01c2038c1108e8b02e23a14033811f1cfe023c0918121013e00c401787550ec21d943908e9703fe19b474884931d5216443d487ad0fee214c41c85d90a120da41738e871dba193c37986fb211e0cc474443698d3e18c422992db078e3a3a0dac1711d0a06d474784330d9506d6014801101de05c474281b51d32469474491b50d9506d6018811f0242048c07780290046004407081711d0a197c26b80e304423a2c0338e7f011e027c08781d30e420da43b28e9703fe1ea43d690f5107206d4748866d8d561fea1b4c6f70e0e0ac474441d38ec20da41da41b583fe0f1c2c881d281df05c47428067023e39fc047809f021e121c07781b50cda1ff474787d71d0e24cc36547fd8cda05c474280ef036a3a1c2438067023e39fc047809f095612942568e971d223a640ff85910f5a20e47f491ad0d970ad4715466d82e23a1407781b51d0e121c033811f1cfe023c04f86cb1d1e12ac25284ad1d2e3a4474c81ff0b221a843d688390cd91b2e0b88e8501de06d4743848700ce047c73f808f013e043c36587d79d3212bc2548e971d2207fc2c883c70f521eb487a883903a7074c2db844e8d970914243811f1cfe027c50c86530fca3b7441781ff0fae3a5c1e384a71d2103be1108e8b0d9638ac07780ed1d121fb61dd8e808d9703c48cd41b5890e05c4742811f1cfe027c0da81ff03e63a5c74084af0956005c74c8e8f1c56194c2eb41b5890e088474581711d0a019c08f8e7f011e027c42c91230f5a431488f88390b1a3a6436584a5094e12747478e971d26194c3eb80150786286474691a51d1210fc0da8e2a8faf121c20746cb823e39fc047809f090e05c474280670f5a20e42c6802f05ce3a4474c8487011e027c03387ad1072448c88f869f0cda164474b84ab1d1e194c47e466d890e114c1e383c50b7e3a3a2c6c487005e12b425784a91d1e3a5c7488591078e19b2110c1711d0a019c08f8e7f011e027c087802f03fa088416d87d721ea163424384ad095e12a43d68e8f1d2e3a4441c8591135e0f1c1c885a308a5163611081230242197c0148023002203843eb90f504420b6c08f8e7f03fa05c474281230242043c018802f09ae1ff42c68e910fda0b9c8348e870b124b4a2c6c03104421ff43f08e8f05b6047c73f808f013e07f40b88e8500ce048409180290046004407084d70f5a20e43eb90f5021e00bc1e386cb05ce3a1c1c8858d03a91b2e03380110d3e114c2c488370e421ab436548378ebe14dc30047fd84420b6c08f8e7f011e027c0fe81711d0a019c0188121024600a4011801101c2135c3d688390fae43d4087802f1d2e1ff47488591135e0e4474382e70d5a1a7c3908453078e3a3c29c92da8ffb39fc3f687fb8b3a11b23f6c0670d3e1abc365cdcd1d0d135e26b8e97092e124c7478e910c674b6c31990de89af00443f08e8f09163a4c26b84911d21135e36584cf09ae487c4b786d50e4214dc2ff47e18a6a4b6a3ebc22105b6047c73f81fd02e23a14033808f0246048404f87a90baa3a5c3eb848b09123a3c748853507be23c23ebc1210246088408f8e7f03fa023c04f81711d0a019c16d87a90052008c008848701c2175474b87fd0fc200bc74991fb020a3a2471582b306621bec7f38e8f09223a44365864f1d7a1dbe8fc8e868d971bcc37b86ab0ebe1c822eac48d092e150e7f38e8e85b7008c014801101c603c407084a31d25088608f8e7f03fa05c4742809f021e008c014802f00223a6416d80e301e20384749849f094212747478e971d22194c3ab85910a86143c74a822110f220dc46888a70b471a7c1738e86844303c474984a11d2e12747488591017243d442981d30baa180c1108fe51d01150e75f92e111450b6e74c811f1cfe07f40b88e8500ce023c04f82db0c5a21643d49123218a214c88f85a30a12150c7478653082a00548ee45438a12047c73f81fd004600a400885350a563a5c74a8757114639d42c485911d263a448de85428b47047c73f808f013e07f40b88e8500ce18b43d6883910b2215486286cb1d2e168c3298e8f11e210ac74884251d2616447c58e8c8b471d5c0b88e85013e00bc468869f05ce3a1c4d083530b451b2e0b88e8500ce047c73f808f013e07f43169123223e21648628031044e3a3c3298355051f1f5c147462d8242047c24d8499092a3a5c7478e9120fa23c216dce9902e23a14033811f004600a4008864f05b61d1439f874702ee168c31684870936123c74b8e9320a217fa316c69f0c9e3a6473f81fd011e027c42c87a910aa1f4c36987571d2e38fc0bd81fd004600a400880e10bfe180c11b822b1d01168e08f8e7f02e23a1404f802f05ce3a1c1aa85a285b7193c74c811f1cfe07f41cd81711d0a019c04781230242027c0878031003a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8c01484b101e2012474b8525086638ac72580f5017e07d410081fb1d023a2c73f8e711d121094746918d0f2e210c10584bd08de269423b420b8df61bf43e48e9882b300fc0788a05097a3a4423789a481eb00c40da841f00923a5c2928067086638ac72580f10a1239f408780f502b1012607880671cfa080c2468285006206d420f850900ce39f404f810f0416056402488288417019c81b41b581760d4c0338e7d005e037c15383591d0902ee0338e7d013e043c05d84870956129424f8e971d223a4c101809301e244cc2888121885e3a5205dc067036a41ac3c984331c5602ec74281211d12083c0bbc0f304150486014802f0022048418a91d1111e212c0bb8e92817710cc71581b520d61e4c3df90c5013e088405d8e890172048205dc067085e109472580ba83b7076c03e4221856601840edc005050d06d60338e7d04423a2c0ed80b5017e080c0fa81fb02423a5c7408e7f1d12005c09281271c5606d474282b306120aac7f3430980ce39f408785090a4a392c0ad42ab82423a2404f80310022107c32783df051a3a643f286fd1086207c25f86d10c061b120dac0b5064206d20edc0671cfa043c0ab81db1cc908860338e7d021e08040ab81db1c56083e2178e4a83b7005c218820f1d0104860338e7d00ca027c087803103b60c5418b83131d0a3a2c743820101220484184912283bf434c4d041db80ce39f404f810f004600a400880e1236a038c0838e2b1d0206140fa8157135601268358001009106d60338e7d021e00c4017820303ea07ec74b8e811cfe005c0ed81251c56077c150841f055214242928e4b1eae468a0bbc4891d323a4433a84b5067905c603382aa8243441489c815f0c56268208ac2a7083e0d4c284811481df1f2c40e83d680cf027c0878031023e04840918e7f011e03bc0b881771d320c64192831f06463a247458e871d0a03cc1c88067044206d474787e11d2e18cc74889af092643a20dac0ef02ee3a6418c8e8906463a1415883251d160c7c74387df01de05dc74c83231d0a019c08f8e7f064a3a2c18f8e870722091418c8e8901e605c406f808f013e043c01887dd2272449c875912305c20754248869f036908860bb8e990246048432f417781de05dc744831706260c547458e871d0a08843ee83690c9e0d544d0436984421f7407781771d120c5474283171d160c4c74383691d1e0d5444f436981de05dc74483151d0a019c0b8811f1cfe023c04f82210c5a1e94184c0f11fcd088608f8e7f01de05dc74483171d160c4c7438391062a3a14122817101be027c0878031224e43ac17081d50d3e1a840dac58908da3a420bbc0ef01be048c0908031005e05dc74282211d1e06d40ef841f02de0a8a0dac1771d0a06d471582bd023e39fc07783211d160c6c743839101e6246c1844221821e047c73f80ef02ee3a141908e8b06363a1c1c8817101e6023c04f81b51c56018c24c87a921ea07542c4881b057a0c9c1d0892d0eaa1d5c74983bf20b63a5a0dac0ef02ee3a14190801723c905de0bb82b3234a074c715417781e606d474b849b02ee38ac8d081d388663a3a0bbc17100ce047c73f808f013e448c88f8859218a00440e98e8f0ca628648808015000a0d4c20a90f70a1205ec0bb41d382e2047c73f808f013e1cec01f85be836b06d424784990a8506d603380f302e203bc08f8e7f011e048c090809f006221643ff90c5036a3a2c0e98e2b002e3a047f586fd2335074e0b8811f1cfe023c04f80ef01be00c40e98e8f0ca63e1a0e9c535083e193c8ec41b581be0c747438245143206d4747417181de037c065811f1cfe048c090809f0062008c01480b503fe07cc0fe8e971d023a2c76180171ce20c8474c8e2b1d123a1415981b5140e3a3a077c11f1cfe048c090803101de135c747817103fe3a5c0dac5350cca107a0b8c0290046004407780e10b223a0471681d31d323d94744848f036a038c1108e8b02e23a1408f8e7f011e0da46ef459189ae3a3c0e98e990b22123c7f34591823e39fc0f9836903a63a640da80290046004407780e101c605c47428067011e027c017885910aa164476e85a30da50da626b8e8f06d23a4408f8e7f011e048404f864f11e214ac83e8425085610cc74a8e971d1a3a4c12a8e2a8b23047c73f81f3011e027c0148023002203bc07080e302e23a1403387ad1086135c74783691d22074c74c81210eaa164432786c311e241f42158e971fda3a4a2c8c1711d0a047c73f808f013e00a4011801101de038407181b504421d8474544d783a63a640da80290046004407780e101c605c4742811f1cfe027c329849909ad0da60e98e99036a00a4011801101de038407181711d0a047c73f809f092a0da4747865309af135c74081f311d9135e07184cf802e281c715436986d203bc09181210062133c20f873f0cb61c82267c3690eaa074c74c84950052008c00880ef01c2038c0b88e8500ce047c73f808f0242027c284907d1d2e07fc2c887a910a617621b4c01104423a2c1b4816f07690da61b48e8f03a63a6424a844b036a00a4011801101de038407182211d1605c4742811f1cfe048c04f8031083e193c3eb92311d2d0da60e98e9902e23a1432987f683a706d40148023002203bc07080e304423a2c0b88e8500ce047c73f808f0246048404f80310cda133c34f86f51d22) (ReplayFast.packedGroup 6 0x266a0efc4af0eca3b120eac4a71e8907360948e97017639fc0188011012600047489191094e165c23287970bf611bc42191cc832f01944d587ad0f4e0d4c4178007054e193c43f408d82523a5c0b880bb1cfe049c0248e8f00ce39f4032809f021e00c40118029005e004474981d109423a0407081f5020a38ac0c281970a12144c74a86130bf616242cb8e9101260f1c3d287a7106600fc01e844f1d1a3a0c237808c832f0124747809f00f505c601180290022038c07880e109423a4a094c02f039a3a140b8832102520d4c14f819701e6244a0cbc0bb1cfe16e40b8812906a600bc0e68e8506420a9c093812510ae065c74380911d32193c14f80671cfa080c0248e8f0a36019404f810f004620a43d68677105e3a4c44c8e91030e20047404197929e0e92094c1cd1d0a05c419080671cfa080c0248e8f0a3602ec73f8127024a027c087802f032e1f04417812922660244049800f1d0e3a4420a864f1f120a9c35883670e4104a601780f30252077c7444171839a3a140178e8b02e207540798e89062a04a40efc64f0b31075674580491d1e043c0338e7d02e2065c3e0882f220a073474282030a3602ec73f812500ca027c017913323ee003c74384150636193c09c82a71d320dc43cc87430eae280a0e6c285039a3a240248e8f03aa3a6432981df00ce39f4101851b013e043c0948ec92265077e0248e8f00ce39f40878313062e3a1c745835d03be065a0eac1cd1d12019c73e820300923a3c28d809f021e0c6416d8139226607541ae820fa2a23a0209cc02f0122024c09c8e8683ab0734744831905b6019c73e820300923a3c28d809f021e088a0e6c0671cfa080c0248e8f0a36027c08780f3039a38ac00b8e8103aa3a641078223830e20a2107c02f0122024c7438e910d5e27fa0eac0f300ce39f410180491d1e146c04f8653234a03ba0e6c0f300ce39f404f8203147503be1c588e9082902ee07781cd1d3202ec74280671cfa07ec04f802900220c6416d81d5236a28ec71541d5839a3a640338e7d03f6023c0248e8f00ca027c24384a9095e1eb47488e97105e0f1c28d840c81df019c73e80bb1d0a0d6474480ef01763a140248e8f00ce39f4011802900220754745820f090e122c3bb80e11c5a38ac4448e80841f3a240ea8e8b01e6073474c80671cfa07ec04780491d1e027c08780230052004489985090a36144c74b8e95095e3b0c3b291371d8a111c08641d581de03cc0e68e9901763a140338e7d03f6023c0248e8f00ca027c0118029005e00440ea87a510b222841118833103a142428d8e871d2e163417380e10d3e1abc74883c708a6162492e8755074507560248e8f00ce39f401180290022121c24580e11d2604147168e2b1e063a02077c0f3039a3a6405d8e8500ce070c38c8e7d03f60124747810f0062004406f8325063e3a2c743835d072203bc11181d5092e124424585891d2e3a44749846d0dd218048a384ed2279073605d8e8500ce39f40fd80491d1e027c329849904d20c2474480f323420734715835d041e3a2a184c26901be012474780bb1d0a194c0338e7d03f6043c0088313062e3a1c7458245259a0e441ae89110a12144c44f81cd1d2e3a543ee80f121d63a4c7ae81d484d3012474780bb1d0a194c0338e7d04d20d64094426980ce39f405d8e8506b207360248e8f0932019c73e81fb013e023c03287ad105e216486280bb1d0a194c147412980923a3c0338e7d021e008c014801101c603c40708e930942127474b81cd1d2102ee01780bb025203cc74483150b3104a605d826900ce39f4094831b06423a1c7458357044504a61848e99011e019c73e81fb013e01940e180bb04d21ea483580491d1e043c0178011054e0a841a9834d0cee44cc0cb81291d2614242898e9709e23a5425086130bf50c2604780671cfa07ec04f8065038602ec13487a920d61c640248e8f021e00bc19182a706a60d340cb8e97095e02dc3b2837084d3012474780671cfa008c014802f0022121c24c849709163a6474b8e9306464b048fd82a701c204144068e2a8177070c0248e8f00ce008c014802f002202ec190826906123a2419e829f06a60d3409484f109da0da42438499092e038474c8e970eca49721b4c0671cfa07ec047809f021e26ac889818708350cf61848e8901760c8413480671cfa07ec04780491d1e019404f86631d320b2424c82c31c5621d4741878d03162642184c02f06120b1c8454309811e019c73e81fb013e02ec190826900ca012474783091d26122c3d4906b086a1fb2184c0bb064209a404780491d1e019c73e809f004600a4008810b1e4a038474b8487125211141dd819284d3193c0248e8f00ce39f40878023005200bc00880e301e203cc0708e931d12128424e82c721163a5c7488353039902ee03381c30e3200bc05d80f31d120b1c845834d06e102ee0338e7d0c9e3a2c3318e9902e201940248e8f093207ec04f808f10b2207443a87cd021e44cc28480bb005e1b8c111c0671cfa023c0fd809f00ca088a05dc1fb063603dc7438e930d9e09a2024c049017619a474242ab893e3a4a142c06706b239f2107c317063a3a2474380f305663b7205dc0671cfa0d6405d41b5856a3a1207ac0671cfa008c014801101e901260248fe681eb3c940858e8b23a20d747424049806206d420f80671cfa)) (q (ReplayFast.packedGroup 6 0x17671580b9017e030403280670022017418c91fa80cf026c748849122b90196037922c80bb3a047158e8900ba121c00880e100ca3a14033880d1c56061405c80c102aa3a0c331832d0fb63ada033ce811c560194742848700220174070876500ce01d47b88e9109223a3c33a84d522f501d600884870eca17fc284805d030a02e40248aeb11160ed4835835f06ce1e4c15e8ee480cf00448284065817202fc0608a3a80bb0c8c1928e851e063a2a024c03100923a3c05d8e7f024a049c02e84870932125c248848b1d323a5c7488e930b2e11b423286ab0e421d7c2638f7080bb02ec73f80671cfa027c0878023005200440948e9700ea017405a8e99027212bc07080651d2638b490781051d023a2471581851e95019602e81291d2e02d474c813902e201d40338e7d013e043c0328e8103ea088a032c0b700ba02d474c813902523a5c0b88075011a3a140248e8f00ce39f4032809f004600a400b8e411c563a2492480f5105a20bc86287970442053c8d140f580923a3c05a8e9902523a5c05b80171c56019c73e809f00ca01d402e8171027249241ad83431d2102de05a8e99011a3a140948e97004600a405b8e81002e390471582b31d1102de02e80b51d3204e40948e9702e201d40248e8f00ce39f404f810f03ea06bc41492eb1c5502d60948e9700ba05c403a80bb1cfe012474780671cfa027c087801d004600a400880b51d12483c74980b7055203d474081f5035e38ac8da8103094e43b4748817b012620a207ac05d02523a5c05a8e8900ea019c73e808d1d0a05c404f80491d1e194c9689150816f01740948e9700923a3c0468e850ca605c403a80671cfa027c07781f5099e3a0205ac0491d1e0234742865302523a5c02e817100ea019c73e809f004600a48d280ef03ea3a0400b81d11c56465c749405d80ea023474280491d1e019c73e809f016e01740a88e990ca64b447458317063a3a2474391a5259e3af474987e5105e3afc8848e9120b23a3202ec0df00ea023474281291d2e012474780671cfa043c05a80f101e63a4c74480f506320c4c0af8e991d0e1efc329805c82a301d40468e8500ce39f404f810f064a0c7c7458e8704020d748f840b780ea023474281291d2e02ec73f80671cfa027c08785971d22024c05b81511d320c9474582012381054605b80bb1cfe04a474b85971d22162403a808d1d0a012474780671cfa027c32992d11d963a2c350831d1d0d02de06f807502523a5c0338e7d021e02d407880f31d263a2407a83190626057c74c8e870f7220cc0a84075811a3a140948e9700923a3c0338e7d002214242898e9500ea03c407981711d263a2406f861301ea0c6418985fb1d323a1c32989a11c6a054203ac0491d1e019c73e85131d2a14240468e8502523a5c04f807503ea08047408e8b002e077c7158e99056a281a03ac0671cfa0234742835900ea3a2c0248e8f00ce39f42898e950a1204a474b809f021e02dc0ad8e990272077c33389aa80eb012474780671cfa144c74a8509011a3a14032809f021e0d7405b815b1d3204e489187a5135644d489c81cd081201d4134c1db24f501d60468e8500ce39f4032810f04fa1dd403a927a839b019c73e809f00ca448c89c911f011a3a14024828f1d1d056e05b808d1d0a012474780671cfa019404f865302b6448c88f9139051d056e0248e8f011a3a1432986bd02523a5c05d8e7f0062008c01480110122024c2de8e871d22129c2cb846d01c249743589044816f023474281291d2e02ec73f80491d1e00c400880df016e02440498e871d220c7c2cb846d1d3218043588653208a16f205bc0b71d12032c0468e8500ce39f4032809f021e007489189ab227205ec0ad8e99063e3a1c89482a9056643b4715415b80923a3c04f8653234a0a3205bc08d1d0a012474780671cfa019404f831906263a647438653012243044d0408d82523a5c046831b1d0e0c8c74c8091013e0c5474480f300ce39f403283211d1608043d6883902a221d43e68859103a037c0878011016e3a0411182010a1217ec30086030eaa08ac0a983a282a302ec73f80491d1e16242cb88a71d2102de046831b1d0e024404f83151d1203cc0338e7d00ca0c8474582010f5a20e41918e9901be04a474b80bb1cfe012474780b70a12144c74a861503aa419c7488589114d02de00b8e2b011a0c5474480f300ce39f41908e8b04020c6c7438091019604a474b809f021e20a40bd92251c9502360948e97017639fc093812500ce39f404f810f004600a4017801102e202dc0468e9910ae04e425782a701c20d4c89981f504023a0474587650f3608ec2ff408d816e02340948e9702e2012474780671cfa043c01781cd1c5605443278413105620bc835879704d20a7c1a9818b02b509a60338e7d0552065e0c591a282a3073471580491d1e00bc33782a0816f02340948e97017639fc0248e8f00ce39f404f802f0a12144c74a819702a202dc74c81cd1c560614740861503aa3a447f886770c9e0a8205bc0671cfa065c0a8815302523a5c0b880bb1cfe049c09280491d1e019404f810f005e215c09c84af054e1ea483580b70eca1d0c1b84197832e38ac0e6c0bb1cfe049c018801d004600a401782c9053e0a8432e928e832f012474780671cfa142404681291d2e05c404f810f005e07340cb81f50402) (q (ReplayFast.packedGroup 6 0x3a5c32c8e9080d301a48cd415d81e608aa034c15d002e3a04024801100d207e40f98e971cfe14d474787cf1e9e3a42034c15d00d23a2421f81db035a3a5c29a865883b7005c74091e71d2106b60348e89002e3a04903801102ee3a6421980691d1210fc746801700963a020bbc4a9063246d20aec0171d020124008817902ea10b40d68e95086611147478e9302ba1f3c748817700d23a24168843f23ea3a3474283c303b63a5c30f850f186a1034156882521a23a0a0edc4451d26005c2198e8f1d021f3c748817700d23a2421f865882ef3a040fc81f3225501a603481d282bb005c74080490c1a18444ef8e9680d34b6422380171d021f3c748848b00d242ec0788e950c22067c0ae822b1d0a1f443ea87cd056246643ff887511da0cc474c80910c9e1bec290415da176005c7408e9505921f3c74883c3091601a4078819f01f239f40ae8e83056e090c74c866310e63b5495d890b1d0d03e60fa851301f10576024806b01360144124803507b20b2400b8e8100220b043788e8b1f8a1cd447c817903ee198c95f8e8682ab3a3c742830100d203c424380490022376c74c84a9095e3a4474b8093078e055442c8875224643143c6911f081a2f7c287835304d23a520aac049002207e41018e811cfa005c05b8e2b06b620b441790c50f2e468c0ed817b02a905661938e9909523a442578e97078e024c11f806901e2121c024801104f609241288e831d0e0bfc176815910b2448c7679179223e0b74206840f0d462f7c28c85150a360d3c73e838f254d056606f801113c2049e1018205256502ee05d84ad058e094c5be40bb839a004405d4115802212ac08a8315039a02ea08ac42f0956018c7448127083e142429a852d1cfa392c0bb878d0f2e44d43db884304fa0aa414782a7022a0d4c73f815d017e0804745820b02b216fa147c0f106420c6c1918e8b1d0e3a6410080910a7909f615182a106a60c840ae82011d15049e078803307820f2c1e98e8d1d22122409382a91daa4a047438e990dfa414a093c3cb1d1a00fc1e98e91095603c403e8a050dfa3a64191812680cf066c95d80ed06a6018c024801104fa3a2418a92031096019c74c8e93050a3ff42458489091a3a547478e911d2e19d429288f0850b0aec741866304b1019e0858011090e019c8e8427d864e262a111ce89057a066c95d835301e60124008809913163a2c1b2836706be39f4772878d0f6e1ed40ab41f19d9a3a0a0e6c1071d02066c0e682c71f8d07460408e96839b0964741803d020e3a040858e9300c6038c06592bb057601e4163913505423b549568e8723ee39849594191a4fe3a1a0bfd2bb045505c601e80e3052601f474082b9020e3a220afc049002214242898e7d06ca05e20adc2b3060203cc0248011226a44e48d1822102f6392c0aac35302e502ce159830101e6018c32780b310ea123c3308e9882a33a3401f82b30416281474881398f2e210c2a382b3060203cc47884250a123a342e98e970a6a39f40948e8b0416360405f81fb02b239fa094ce7d040220c2093c79710861e344108489084a3a3423a803f140a0f143c184510df6147474c41258c5e193207ac03d060a03cc503807d1d0a1e34037913f00220c1416e8a071d0e13cc74240b98646198c4ab407f80fe3a24079870509460044222842b088210dc7158e8f1d2a3a3415e81a123460f0c092878d227e209487780b90212049c74281291d0e026451187bd01ea39f405f8550825304242518049002244a411283531cfa05e43de850900ce1032093c01100de198c2798ecd0de63a1c741869f05b902e62228e2b00fe1c1425181291d0a049c05c4129888211140e08e8100fe3a2471582bd01e63a540d091a30f1a43bc0928049002204a473e817306a644a47438301033603cc1a981a7240904a61ac8888824f3a2415e8e810336032c07986631d9a1bcc741869f122e1f6c40681b9256504960798325063e0c8c7458e871d0a0d54158912921de1e342228e2b021f06848d140f580d601b48c98e2a81733a24079801100de0c8c331895709e60b0c37982a91fc101fe05c86611d1e198c74284451c56193c22084371d2a3a3401f83c30022068415a87f900fe39f43c6806d104a0194033840e8173110405c40bb858e255a05cc4a30e0a417c05c806b00da01bc7158e7d037a392c7e08e848173128c382905f20c6064434f810b002201948ef809707c23a1c73f869d088a0b1c7158e8502fe3a2c3b288ff001102de02480110a12143c0ba81ab1d29027e18a829f06ca39f40c5809f1d1e0a8432780110cc63a6442581c701da1fb204fc31516f9023689f86bd00220c8404f8e870d420234747866913da3a0c16e8e89058e0a840158253111e3a4a04fc495016e3a24163809f1da902de049804901e6027c3ed8365121a39f443a81fb016b19ac73f409f904a193c33488fd1d1d02361e38821092a229c35085a908a101d61e38495104a103c3298e850c9e01a4410913f0126012400880751d0e229c3508589011a3a2418a82c7054208fc1708391215e39fa046c0f310ea08040fe8e7d207a39fa03ac3c7092a209420786531d0a193c1ad850900d2024c18d81f11daa3b34744916b05523a0c0798e9310ea472474084b11c5a2084412806f0022081474b84a109e63a1c1ad88a70a121f1a032c10b0ab9) (ReplayFast.packedGroup 6 0x3a6401680751d261bf4247831b1d0e02441908e8b05fa034403780f3001e38ac024801100963a0c124807700fa3a3c00b8e97022a193c20e829d02f239f410080f6802f003c7158063009208146ab8875006e20ec00b407d864e003c715916b00fa3d6c8c5407d849201bc0078e2b009200dc01f80351d1a0fa49054077801e38ac15e802c80eb0104016800f1c560af418d8e8701220c8474583231d320bf4079800f1c5610ac21b8e8f1d1a12641e1803f00fa1cec3c6820503fa07dc41280751d2e39fc740840d1d22185c28481d4809700f415c82ed05bd0106037802d001e38ac00880411d26442c74880771d1e0af4025407780823f9a025c0411d2601bc016800f1c5600440258e97094213cc0708e8700fe3a6435080f51d060b0c76689fb127d012e248809300823a4c01680f3001e38ac03f8e99060a012c3bd873b0c9e00f40f8404b801e38ac0248011024e08141018e8b1cfa02340b9878d234d01060168327001e38ac03b8e8f0096193c3318e9922d6010415e800f1c56462c01b803f007a036474640418dfa122c0078e2b01e61e343cb882510860102025c0771d1e00b4193800f1c5600447668e83007a0ae48c587950ffe41ec02582a102b2255a025c0771d1e00b41938ecd1d06003c71582b9007a462c3ca87ff20f63a64079822d0df6012c74380a70fb5012e17f804a814f01bc0168327001e38ac00884f304463a747404077805a03cc0078e2b0cd227b408a8e831d2e00f415c848d00ee3a6437e8137024101de016800f1c5627b474182b90cd2004425687790d32255a016c00f1c563a2401680a71d2601dc74283150cd202ea03bc00f1c560ad40538e931d1200b40388135001e38ac00880b71d0603c47438ebd21de1e3409d80b91d22026c0708319062e3a64745848f00ed02e605b8e8301e23a1c74481351d7a43bc3c6813b0172029c749802d00e2003c71580110896122403b8e8b062e038449e865b0cc21aec74c86a1127d04ee1838091014e3a4c744802d001e38ac0318487095601dc13f8e9681e302e40538e931d1200b4038800f1c5600448ef81771f3a129437d8e8d1d2200fc50240b7814e3a4c744802d00e204d40078e2b002202da05cc0a71d263a240168071026a003c715801105520b341638e831d0a02de05b878d21de21dc5158e871d3212b48ef40b7801e38ac01e918a814f3a24215802d9d1e02e403f8e99014e3a1421b8e8d078600b2053c0b900fe3a6405b800f002201bc163831512ae273c8e891df13f6025c04d8e871cfe3a4435089bb07223a2c1b283bb036e064c46d402d81861264114802d048a3a0c0538e86817302dc747813500223a4c09d8e9101723a1c04c91df23a23a140368e7d001e38ac88c882f0f2e03c40e98ff1061a3a2c1dd88490365074e0fa8201041d02e67478135001e38ac749813b1d22446441690c50172074c74240b985aa3a3c09a800f1c563a4c09d8e912232209c41980b700220b1c77480b923a21aec74c809706161a844538e7f1fe2073c4dd41d3856a3af209dce93016e004404d91d11d0a3a3c09a813b1d320c6407080250ede122c0078e2b01e20c1c2eb4189a3ee44e44d0417786260d0209dc00f1c560c3c15a800f1c5603c450340c3801e1b2a05bc1351d1e02dc06f800f1c56030c1a082bb056a3a0c74282710cf60962061c1351d1e02dc81484871d1e003c715813501863a4c0788781043a3a6450c8e8502763a442538e97040e461209dc4871d1e04d40078e2b01863a4c078821d0f023a6450c8e85016e446488f882f027620fc3cb86fb231612f401b803d08ea036690d8e82818704d405b80df230502de06f80d901a6003c715801105520b341638e831d0a00f40618e9914561f94877882f0f1a3df4740918b1d2647ec24e8e971d22226475f80b71cf9030e0078e2b007a0124008807f095e3a4c74b80f103da2f7c1a980c2826b05dc09a8e8e82ef3f9c0bb8e85031212b474c830f041506b62588477140a0f148c586bf0f1a2084228418980e2003c71581ad059a3a0c01e81771d0a090415480490022477c7438091060e462c3c690ef050e08941a98e7d02f214d40e98e96826b05dc74281ad03123a4c19d800f1c560b34741803d055204d48c58e970f1a1e4c87787d304ce27e410741dba54a3a0209bc609026e462a0d6c1771d0a00440ed87070e160cdc74c8e93061e194c7478071085e109474a8e8d0416477c0708e87035a026c41e83bb0c223a02105c4ab094a3a5c748809303a5076e0bb8e8520520d0474c83170626194c74781ad9d0e3a2c0078e2b08563a4c24781ac83a71094746842f1d2a003c71582af04a906b610d8076831301fc74c865322b905de163831502ee460c74941778c9e0b1c76a8e870022062474c831512ae05dc747800f1c563ba41038e97026a129c35c8e910d42003c71582591d060b1c15d8bfb17ca1a346234189858e40a20bbc315001e38ac05d82aa81870a2c01e80c281f3429c1504069a47a39f200bc03507960f4c00b8e8c80970bb419740178f0e3a42007c1d300963a2485d80691cfa111474980171d0203c48ea848b03ea062428980f9001e40ca07cc18901f1012e00b8e81240e05dc0258e9882ef111474980171d020044219817708e23a3a025c43f1d1a111474980171d0210cc747804b0f9e)))) (q (q (ReplayFast.packedGroup 6 0x1a474940179d120034284800501c603140078e2b00c60124008801702e61d241b283631d160c0c15e80411d1e00b43c68ee51082066c74b8e81092e049c7168069a49200048c5402d80823a3c7448017002201240b98363001a1d2428480690c9e197401687210a5e3a5a034c815001e38ac008804902e60af41b28e8b06060d4c00280e30196018c7668e8300d23a548bb8e97092e049c4858ea907463a1c74887570b8a3a62034c00f1c5606840dc4041801e38ac74480110092005c0b983651d16003400280cb0a563a540d081b91da5005e0068005019605ac00b8e8f0a6214e48538669054d005e006816b02f63a2400280e30196003c71580170f1a26447418249053e00fe15491a2802f2094006816b02f6142400b8e97001e38ac744800501c6032c016864f1d9a1f6c0c88e82805b125c4128412802f003428480050196003c024852f0a6e02048538e2d054e122c923400d800a038c06580c7018a003c7158049002205e40ba817b1032005c747802d1d120034742836506d60d8c745803f1d0609241e78e8d038e193c766403f82f6003c0dc8e2a801b00b474480171d1e0124008817902ea20640bd8353000a038c066800f1c56018c1598301007e194c0308e99021a08dc03a91a302b61e348778163050e17fc006876522463a2c0fe9200807f00b47448301001e38ac15980171d1e0124008817902ea206400280e3147100b600b8e8f009200440bc8175103205ec1a9800501c6003c715802d1d160d9474282b523461e3487781631f5e001406680cb0ca63a643b291e2805b00140838e81002e3a3c024801102f205d440c817b06a6038c06680cb001e38ac03181f7005a3a1418681a71d0600fc32786531d321c1c8f182cd00823a34906918d1d2244d47d9851e8083192c34e843b20c500fe00280e3001e38ac18681a71d06041c74081f700c6071c7468f9d03123a1a016c005020e3a040fb80171d1e003c715810b1d260124008817902ea20640bd80e300c6073432781c7243a3a347488eb9233a44d474c922f0a79005e2178049002205d4002800f002e38b40e04017809200440ba8005001e00b400b8e88805b003c2588049002205d40028327046a043200bc107038100160078e2b0092004401680411d1e01fc749803f000a12ac2568e971d3207e41018e811cfa005c03480751d2a18247aa4017807e0104747800509563a5c1018e7d001e38ac024801102f606840ba852b1d29001601f807f1d2601047478071002e3a14016800f1c5600440028e7d040207ec1018e8b1cfe3a5c59680971d863a1c74c86fd00fa01dc7f7407d80823a3c0078e2b002e3a1401f80051cfa0804745801100e22cb474380b30f1a43bc112400580d201fc749807d00823a3c038802d002e3a14180800f1c560acc024801102f205d41a9817b01661e348779129050e0a3474380050c9e0264478839301c23a44746831f035a3a62059c00f1c5600b400b8e85056603cc8d140a7821e3a52034c0411d1e10740348e8b007e01fc74980411d1e003c715802d002e3a1415980f3014e39f41018e970a4a3a5472591a3084a0542053c50900fe3a4c03e80411d1e005c742802d01e6003c715852b0a6a3a5474b81a10c1217440ad8e91107e12ec212847480d300fc0208e8f04020814034403f80fe3a4c03e80411d1e01c401680171d0a0c040078e2b056603cc00880a71d0e02cc746803f011a1cec3c68093001a43bc7488287094a2cb41aa8e8a816701042128e8e814f01f401680171d0a0c040078e2b01e6018c0489123001e38ac01680171d0a0acc03f8e93226a023474680411d1e108c0ad408d807e462a03fc04122b901f60208e8f1fce023474b802d002e3a1418080f3001e38ac159807d00fe04a474580411d1e01c424784891d323a4404d8ec2811b00b400b8e85060203cc0078e2b056601f403f81291d16010474780710022123424d84931d263a647488325221501fe0208e8f00fe3a5c246842880ff010474784230a4a3a34214800f1c5600fc05f80411d1e00b400b8e85056612248c58e910f1a02cc478407d80823a3c024801100fe01f40ba407f80823a3c0248011103205e403ec5350baa3a5a03bc353009200440bd814f251101d60d5817480c3194c025404180823a4c01680171d0a0c040078e2b056603cc503804b80fe3a62020c403005a005c7428301001e38ac15980f30022465c0aa848b1d3228e432780411d0e026418f80e100da39f40258061012622c474886991f650186031887522461cec924878d227200148d18153050d012e10080611d15010600b8e85001e38ac01682b30602122c0798a390c9e465c74c840302aa012412280411d160c9402580611cfa0f4404b809b1cfe3a440ff81f3078e3a5c740876514424a540ad869f0fd620d417081cf08a50186192801103f639fc04b8f1d01c1012e00b8e85048a0244245800f1c5600b418082b301e6018c024801110ea448c924878d227214248d1828702f6054c0254041802e3a1412280910916003c715802d06020acc0798063009200440208875224649243c691390a12468c143817b06ba012e0ba8e7c8083122c0078e2b005a005c7428301056603cc0248011040239f402082870fca43bc3c680612346001c0bd81750a1203a2020c01706aa3a1200bc0410646) (ReplayFast.packedGroup 6 0x3a0c74c888704920afc339835f0021000e0098e8b001a3a1400180071cfa003c715800b1d02061400280e3009209443358e7f237600dc01e8e83057e09ba009c00502163a4c0068e850006001c73e800f1c56002c74081850002030405e80e30622194474c80790f1a004c4b2400d800201241868e8b016a001c73e80050006003c715800b1d020614071838c8007003c71581b50002003c71580031d160c0c1888e89050a3a62001c0010182003c715800d00063e7a005c001018200140078e2b020e3a2418083031d0a3a2c005800d0572000c741400b800200140838e8906063a2c17f8e87060a3a641808e85018202f40038e7d001e38ac0058e8f002a1e3493c850902be146c74a81df1d2d0056002800f1c56001c73e80e3032d002e00083031d160bfc74383051d320c0474280c1017a001c73e800501c60334062800f1c56012433a87e706be0d9c165818b0a123b9493c878c8003001c73e800501c6003c7158001017e002c00a8e2c801700040078017000a0434005915c802f000405f80071cfa0014071800f1c56042c7498015a45a002c747800f1c5612342478e971d3219d408a400b800e39f4002800f0916126424b8e931c5a3a6402e8e9680070014065824905520a843a380c7018a003c715804906be0f3c15e8e8d013e3a22000c005018e03140078e2b009200040058e8500060aa4006835f06ce0af415d8e891d060924008c02d013e3a32006c2a9000e39f400280e30196003c715829f054a42d474182b91d12042c08386691d263a047478073035d000e0038e7d001e38ac0c58003000e39f40fd8e7f0002012433540038002002c742800d000e39f400280e3001e38ac03190f7000600f44d58e8306a6005a006c049011e02d2005c00f1c56001c73e818b0002002c006878c8017030c005400d8f6e001c73e8049249e02d2005c00501c6003c4cc4001800e39f400280e3001e38ac0318e8b0402000474481071d0206140058e8506ba069c00a8e828017001c73e800f1c5600140008e89020e3a040c2800d1d16038c4438e83007a004487c807900160532008c00f1c56221c741803d000a001c73e81071d0206140858e930402038c03182a911f23a1c8fb91350d8d0006006800f1c56000415c82b3007e3a0c1248e8480030014071800f1c56018c0038e7d1d1608040009123227221d43c680111d0a0d741104011801a003c7158011007a3a0c00bc249000a032c161829e8023001c73e8e8b0402003c7158063000a038c88a8001801a3a2c0038e7d000a031c0078e2b00920244049800100163a1c74880171d06092c4058e8d007e00443c687b70316029201fc0050196003c71582a905660a7c7424011800a038c0078e2b0092004404680791c5a076a00bce8b001e38ac0038e7d0316003c715800b000e39f4100800501c60d5c01f400d9d16003400b8e84807f055c8678990802f005c0478e7f009200440ec401786a6001c73e8201000a038c0078e2b00c6448c8828017000e39f4002800f1c5601240088e2d1d0242dc9004017800e39f4100800f1c560d4c00b91131d1100b612483ce802f00140078e2b000e39f41a98107039a3a0414b8784802b005443a89ab0f1a000c8c84015800a001c73e80e3001e38ac048800b1d0e055c7ce906b1d1a1e4c8c6400d800e09ec1b64007800a003c7158007020e3a040cd802d1d0a003c71582b5005a3a1400a90ef002e0d4c8948e87001a1d240028007020e3a040858e930196003c7158e4504ae08fc29182871d2a02f47fe402d801e38ac0028007020e3a0400b83651d16019c74381cd0536391200bc007001a00140078e2b002e3a140e687450059005e008804902e600140038107001a003c00b8015104a001400381071d02042c749800d0a12038c0078e2b0092122c75d835b08263a64748864f14523a1c183807b03f20742016c011009205cc00a8825000a001c00685090196003c71581cd110e193c741803d005a26dc8458531047e3a3c40b8412805b00140078e2b000e0734327810b1d26041c0068509055207b400bc1c10a563a3a00ac005000e041c740800d01c6003c715804900221e3400a8e85039a1d1400b8e950a46429c016908b254a00fa016c005000e042c74981071d02003400b8e950a4e3a5c30680151d0a1f34071800f1c56066c0bf4017801a00140078e2b000e005474281cd0e8a1e340838e8101c6031c0628049033a05c48c68e831d1a221c1248363079d00563c6800f1c560ad40028007020e3a04071800f1c56066c8d14007801a001c74785351d2e14ac74a800f1c563a2400b8e8505660014071815b0fa220fc00a8e93091a182425d84bf084a11d437e8e8d1d223a6404686610271005600680071d1e14d474b852b1d2a3a240078e2b000a0424740819d03f2182c0ae40079d12005c7428301001e38ac159800d0a12001c3c6882521de00b40308289002a1042016c00d0a12001c3c688251d12005c7428301001e38ac00282b321de01240088e93021a122c2068015050e0d4c8ca4007801e38ac74480171d0a0acc00280e30092004400391a702e5001e0078e2b1d12005c74282b3001a142400280e306a6001c74b8527014d001e180800f1c560acc0028497005a07e47408e2d2316088400380e90fc900b600280e3001e38ac03180ef00c2)) (q (ReplayFast.packedGroup 6 0x2111ca9118cd08862ee859e82b705740ad40e781ce3e6428140578902015c23f421d89ce050210dce430e361df2100c3ef01d106ee2be8822823715f43f740918ae205ac0dd884f0402022401784ed0236024494c420f82d614a2105c5e72179081e21c884e840b3b648718ba9025a33a2101c03100420522100c16b0376213c027814883931b940e441ff81a24a0c3a490c3219107f62708500825f07f4775812f025a339a0fecaef14be04cc55441fb9b0e16c45bb41f99b3616c45c141f78b5e16dc5e241f5975216c46f641f38b5a2d4a0f8c47d212207620f6c1ed1129077e0ef817283db20441cb41e78bb644320efcb81026636420edc4e90bde3eac3a0896883ab17dc71b41d39f32011c30f4109827a04fc01a400582120012048c745012107463978758839f116c27741cd847225f203cc4d300f101d61048074838f02548e941c58ace38e20dcc4e11be906d61a6928c83670dec93741af8696463a0d6c059213506a60a0814500b61fa20d3c22f077d068e38b8fbc833b15dc30c4199898e48820c7c4b10e0506161ce9042808b17cc022417789b2407c020417382e6341c2d88b5882e705dc68d899d02e634640c285b902ee346c39b8d1d0e723454391818f17f6061c3488d0e831f05dc34d8d1a830f1b0c7fc9038830315dc281417f8c4618f20bbc185030e18540bb818f0302068c0bf87b3034d06060c0818482ef05dc55281870476061410683811956261c4c485530ab233bc67185e311de13847ea83e701c237d41d390752191061e0bb8aa50332061c0c785530ab233bc6718621086e3f520c3c177030a066410b817f0bb605d40c381170f66338a0ccc1870331063e0bb8aa507122fec1c08cab031e34740c285b902e6067468c4177834e08e40bb419d914a22041cd86c306da0a5c68a419787ce14020bbc1850af2065c0df821716b218840bb85ab19f5065e2bc84450c41022e045874e83230a5414b86f2831f06142ef817e831715d47ed41858322061466885b3033106160c881a70ac2264c0ce8bfb031605cc68c81851a3a151c0cb8d1b0f6222544088e4d1a2a063c5528b590b5633ec7cd84e31efe23dc0d4839f215106a60e189871312084465e80e1229e0e9c65541a7830e338a0cec1971a36063c1c48aa4833315d467141978b0206465ac85b50b56186467d8ce30fd225dc366418f847223920c5c187096e338a0c4c6251dbd061e2da8b58830b06140c385811a35061e0c388ff1955061e0c283810b062a920c2c987131227f430d8619047223fc5528cab030e00148838184830f40240c2c3811a3500162518004829f053c28041738d2e346c0b98583154a1a64815417389a205cc30c41778fd21ecc2718977133d05ce268817702e617840bf41778bba05fa0b9c1730e1a261c4c4908e82e71a5c68d85b90d7a05dc2a38173110234720b9c5df19f605cc2d38ce282ef05dc0c08cee82ef26244c38621041a1af434b8d1b0b7205dc671854b1102170468e41778d7a1a5c68d85b902ee22040b98d1c8303176c0bfccfb0b562d620bbc6971a36154c11c8aa482e7261c4c485eb0b8e15d40b8c23b0c41058e38f834b03b24aa20afc63f100e04e20aec15d1c421b24712415d8d821b0c70f415b9c4638a435f8e268087010c2cf41598be60a0a040c32b0101055e37081c882ab189481c84731de9054e35c86b3063e1bda01ec6c3007905461ba8fa8829f186482e861a829b1b0c73984730cad04ee2bb87e882730d1c1a84137a0c645dc80440f986e20dcc19080f8826b16c459c412982d61e2c02892831d81049e1a4888c824316e481c41158bde13a43b9410f8c1240e2083c26510ba200c388863e81ef188c3878f7b0d6903d6008871b119103ce269862081e3122c0d740ef80ee18e4846801f028103a6271845f1cde1412007c62f00220494475824b00aa003a071c66310e5036639f85e90dd61d9a061d023018604bc0998aa281872ba40968ce0818303ec05740bf8d8248da05ec6d51fa102ee0d4836c81731cfc3b540b785b247ca05ac11d09d502ce167836c814f08d485140a5852a0e9c93e409f8d4e204c1ca4093882e1d2427083f7084e4a0c7c090a1214e00d2048c5712411023e01982e505d60c7c7b7408d8c6e0042040c6c31f463f2203fd2350c7d01f636c81c480f70ff4282405180b201440de4079846e028a03bc03100420502039c073025e04c45ad4073974a04b467240619ebe01842ac855b1b9d01a604d806f064643c2033cc37070633c2030cf5f00c237fa031c4c7090901867af85571bad017602e8b0715de152457d405d80ba490c572405d8aaa401a025c04b1e92062c727404b8336061c7234049870a2a9a020c7170e3e0dc201fcaef070630c201ec6250dfe15ac31e403789c61c943d985050a8e00b61ee8d96802f0d1c1328ee305b23f7c0f38350802b1384721401385b23152008c45f0d71003e05580cb01fe4214173400d978e16d42d88dea80171c7438a836e800f06040c781a1033100161928e6c80071bbc37b84a90d7100060018353001a3a140038e7d0002001400588871d064b5c743833911f1002e007800b000200440024003801e002c000800500060046744810d060a012a001c00d1d0a00040038e7d000a031c062800f1c5601240e680131d16000c74392d70616) (q (ReplayFast.packedGroup 6 0xfae60f85b716450f7e2d98b2087b7036c064834087b3042496143d78bc21872105c4e10ac2082a1c9c3a907250f4e6c5854f1b190f466f6854f1bb10f3e86e8b9c8797484c2ff43c78e860ecc2f5876a878b295c56b80a115190f0e1e18dd10aa62ba21e1c5590a962be21e0c5b3171d0d6e2be87b306b61fa21dac5b71b490e9611c926087472fe41c38a76853b0a747cd40ef81de269a1d0cd03070a30f21cbc5790f5d0e562718e6e853b129c2718f990b4105b63a3836f06e20a740b6895880731d341ca8389007229d21cacf3f15410e4e0b3836c871f0e3c281850107d604221c7c4e5054e04241fe850680470e2c011438d8b6e16a45cd438b98de140a1b9c3731532154c66c43738a96156454d433789c60cda0f9c5b503e50dae2f58171855605c4070436991fe12bc7e843678ad2022411c884e800b179400243658bb6445a1b1c339077d0d7e310861b0bc20aaa1aec38715cd0d6e1f3810886af16d42d38bb480f3497403c434f8aea1fbc3d981a9023249d431883da86870d34955433f8dda1bac070433d95ee0e1c6764337a28646da0dac1b52539000e00186b4866b0ea40b3839e86632ef42da8bbe829f13840a741fd8ac207f20a7c8ef0ac2053a197c5db04890cb62658620863b0e746f4880f213216e41cb81c31f350c6e16c80be862f1b0493142e7867e4252022c74311fe01142fa82af05cd0c4e2f5902e81af0f7406b401185aa0042188c33906660382187c3ab1fa201941df430d94021da2185c85b10da48da002c0050ecd0c2627187b31156177c83943078f66177c182ca2503510c0e012836c80f701ec01a430180f60b2a17fc3ab00120b7a17ec5eb05eb1bcc3b642f18aee418a0abc45f02ad0a1621f82d281fb03f4057401980320a12030c01900c1001600c80048493006412441ad803206b2084c019021107fe00c81fe8253006409441638032058a177c0190669024e00c8092816b006405a407d803201f2032c01900c90bb600c928e85d700642fe42e7803226e2170c01923fd0b7e00c92b885bb006496242db803219c2168c0190b8d0b3e00c92448597006494142c9803246f2161c01923bd0ae600c8ec2855f006484740e180320382155c01920a100d600c8034854f006482742a58bbe1dca14fc5df11562b8c2cf42698c4624ea0dec0190e7e03648ff418d873625ca0c1c0570156008483441439e7a09a443141398142072c7bc40e588be162c2cf40d591f60f6c063c019080902b6370894e80e3117c3b9859f09e20762037c5df0c3501b62f7853e80d70fac280403998920e1c5fb4027822e05d2012d28b02e9008e0a08502803300e400c80ad213a1a6c75540198032008c01c814101ca035401c807100de01b401388bf11863a940d1889d0e9200942a38540804f0064011803902820e1c01c806b00de01b40138849018e25aa06ac019004600e40a08139028600640118039028201bc03681831d4a068c44e80250a8e140c152402580de01b4012836d073601ac19d803900e203543a386790d7a3e820c1c8c3117d050e00c802300720504072c98d0072237c035806f00da21241dd836d01c904e603583bd109104462ef8766818f0eec1b64025804a00e4063894281af2014321406b81ae0094088891f00de01b4035802300320b4c34a868b04ba26044c288bd0e4e218444d874f0a8e00e445f8141000d044606b8025070e0dec0c1813880730ae40888039055e063209cc92311723a9415c803881af2634012894300de01ac169869905561a2c12e8a3d146228dc45e862510b6218c40480d7135a26fc036806b027244741bc812b09f2237c0de89e281af01bc036836d1d4a0e6c1948a3e818f247c1c388b8804f0e041bd88be804b009406380271436044206ac8df11ba238c82188d8818f031c0128110818f009414f82a7004600640a180c701aa08f406b42a780de01b40d182a6853f0094154829f00723aaa14fc2a91d62063603685711345035e42482c2804b035c14f8019031a008c0a08025055209bc037806d00d61a3416482cb116a3b847198fc31e0d0b2e1de900285930aa449b42c391be0e1445f40d78552035c0638341053f0a7c1548019004a09ba14fc29f056a3a9a160c58121390ae62c1806d00d608e40df42a5854a232c2a588c6831b08e40c642b38256057a157c563124d0aae34a8691128506368019259055500e6013807100da00e42b8818d1f950aae2c184d10d1a1002153c07100da15c480942a58ab2154c4e840ad8b0e15bc2c080ac853f01ac75382ad05370ac472942938d7e1bfa147c6310dc24112146c93b0e361dca145c4e30f450a2642d8863101e1fd44048016850f3e5c1ac8f3a837b15f40de4285a4ea13fc0d642839902322c2a58c8484ff1f14931427d991e3d020f5cf731d5a07ac0f08ea084d31fd417a42678142000212cc593094e4a7a030d04f0a090176030805c84af04747d442558c42083430c41c98c5e07240a940058ed6186c002861884a7089c22442518b5e16dc77d424b846e04320fbc1f7172616c46de42498c6a18dc084424589d214fa121c5b7159d09060008f2105de3c9a11fd0e70b6a16cc5ca422188c20882116c07314ba04cc553422b9e363c8c37e8f1e845308a41158ac10a962aca115c54d0ab23562114cab11a86154c6a5422585e2) (ReplayFast.packedGroup 6 0x3741d782f48cb72f542d88e1c8cb337dc2da8bd48caf2d0c2d88c9287671d0c1d941d78bea075c579465397a616dc6e242318b06187c11846519cde119c90f80dd02961672327c74306e2458c3b5453f8e2e1e82108c61d0882186a05ac1dd0422084c3b54035806a02d408b853e871b3e9c1c64639878e0b42047c0c7011e00d2285c3290a1622ba118c0e104620d7a1d8c7430762456a31bc623063d0a4e14990b1219512be3128656882712bc0a941f5882607d223fd1b108fd0a9615285b50b56320a29cc53908fd18d631a85ab1492154c5b34635956a154c6a743d387a6152c2aa8d948ac7158c0ed4529951216ac52242a59672169c59d40e58bbe0a9407285288c672a2c2d88a4481eb0b540e180f48c5b297c2d88b068c570f0436183f6887b16e435e828c80a7014c03142efa28a10f40314237846e178c03e82ee8c3f160c5844615a50a3cca1accf4306b23eda309cb110d862c5a2e0cdf70b82364a22ec355115d023e047845c8c23032c06686f68b7f16fc6f085ab174d0c7e35c831f0d65183e2da8a5e8c1b16b4527460b8b5616c46d944638062118c7064609839e3e0c01a46039c3215546f942e585ca000a2fec559099d17de71785b50b4e294a22ec45d0d71179e42e88bc8bcb48442ce45d9887a12122ebd055117a2c3223cc0df019a0d0223bc47708f23caa2eac5c7077d0c7e18f82e48ba71ad435b809b018d146e11d82d081db146c07645d18ba20ac415a8e668ba3397c15e8ff28b8f032c06d823c8b8b0af415d82b51f9909fe13f8f3c8b830b6464445bf8b6a169c5dd45bd86321bca2d1c7490ada05ac19740ff81fe3c62253c5af0b5216dc5d940ff87f636fc83c80550156033407f846d210d0e361c684a71709152659c85b718f1147e2a485b70a3d0a7e14f85b70b522cea14fcb370b5631ea088c3c70e86177c08880430952119c14f803103b1167e5af85ab1a0116662cc8b510b4e2d322ccc5b50b56336a2cbcb5f0b6a33a22cacb250b4e2c8a2c9c85d10de24042ca92628a470fbc29145918b5616a45c5458d984616dc593458b978216ac7034589964e16ac61c456b839e0b2a2aecd4d0b6a2dd229ecb6b0b56356a28cc5190b5a16d45e1424f873a39ca036c4e90e8201b20f3c12b0a79060e2b6832d0996079c88682370306093a2abc8fb138d154670285ab177d15362c1867d07e20664263806311e245142244549969616a45a84543975a16bc5c3449f893e33642a78cdc8a832d6c2d58cfc85df0bbc386453d87ba1e7a29cc8f1089114de1ce90188a67138c9488f9a8a6316ac569452f94a616a45264427884e291a296ca4f0a962942295c5b10b6a2b92294c7170ed5149e44a89248a4b0b643649236845b1b0472b90191282214437f4073845a01cc57644b78b6a12da291c4c70f1e11fc8e784b28917108c5b185a916d1109e2d58a9c830f122c5c440058e820012078c72d030d03b607680f08417082c213435b91f60d6a0eac74103a9058e1a681628a433b1c29942c7858e3db21e1c3c3142d147e2d58cc8879f0f3c2aa854f173114761ca846701ba052c14e45199bce16c45d145138c1e16942d58bc88a2316942d88bb489d713ac70a4505966a16c4636405d8a8e188402e44ff96e216d46a444f998d616d459a44bf86fe12fa279c387155d13c655b8387194913be58285b114ad13ae2d88bcc89af2dfc2d88d9887e715a41f944d595ce16d452b44cf959e154c6cf44bfa17e32b225ec96d157d12ee2ba87e90fde138c4358e7907ce119a10acf33042a06fa20ec5830f5d106e20e85b7083512de2d98a4c87e713a42ed83f2896b08e492c44ad97ea15545f7448d891a15542ad8ab088e712b42398d44895b15542a78d42894f16ac6d04409894e16b420444a79bca16c45d0448b8b4a2e2a1e0c48b1b4e0f02252c4a5169a16cc5a544a58b6a16dc6624405880a2e8c2d98b90880b16d42db8da887ef10141fb449f8aaa152c675449b9ad216c45b64499965216dc61244978e521cac6a944958382045c0df449394ae16dc56b43f79b5616dc5d242a787ee01642834061854e065c0a0803507ce01820cbc57d0a0615f40cb810889231cac3938d72891f15542a78dd288e7152c6a843d187a2155492941e383c6287c7578f84876b11cc1da442d8e4e10b2246cab70ab235121dac3b5173d122e6d38ba088cb11942d885b71a6912262448ba90b662e5a244c5b50b6e36ba243cab10b6a2922208c4111a8a16c45b244758b6216bc59044738b6a16cc5c643d784660f5a238c3eb08df0dfc1ef446596c616bc5b5445b8afa1fa2229c3eb08a6116c1bd8b4c88b716dc1bd8cc488a716d42d9837b16950fae1f58d310b6e2d921f5c5b50b662d8a1efc3eb0b6a0f7a198cbbd0662378a228c5750fdd105620a8e3d1859113e11c9002886b2cac2db8c26886316dc8b3442d8e521cac6aa414f8bb6053a214c5b715b1004e0b98c63197e004c69044278bce053a211c5b70b5634ca20fc41f06f60e04532441f97d20e1c533441d976a16a45c6441b8b5636d220bc20d01c110562da85ad164d104e2da85ad179110462da912487670ecc8e2440f86460dba0f9c1f3169a16c466e40f98e3a03e2206c0b3036d09ae273826a881316d45e044058b6616d45c9426b84da09ac01a4401854e0f621fec2390381))))) (q (q (q (ReplayFast.packedGroup 6 0xbb681c850f1de901de03b8cd70b6e2d7a03bc671022204840758ccd04a6147c23584e30aa615d43d084bb07160f9c03b863105d9094e2528387048503ae09080350ad212941c387490bee176c274887d065e42f40754243896e090c52740bd8242044418188ff0bbe3f4405e86bd0d3200e41298385070e29c42d48a6a86070484088869900720c0c36c90710aea1a0c3398677870a0e1c53585b7148519ce1f385590ce32a5c2db8a468ab30e242a98bf087cf1ec428f8549112a1fa4312885d0dbd0ec695783730a9615647a94303806a1b62105c3ab0e8623fc0ff8fd10dd20a541d8830283ff0a5c1cf927322c500d62ba874903fa082c0dc877f07ce05040178029022e00d40ff85e302e1152666785b716ad12f611c80890b0619ea090c4bd047204842bc8397256e1a9c0fe823908dd14c65f8837f194111c68b9913082430484238452f8d622fb225ec121083d118e1cd8327201d10e62a485b30b6a2cda002c547000a172a090c68b0242118c088874d0d3905fe2bc814f0fd210e430a412188c6044422981210a8e14bc2a3817f08420c1c338417fa282151c3a6866d0cee12f4298874b085205fc338c6710c6905fe182817f0b72216c6f4903882ff1ecc3f481a907ba05fc93a4531829e19ca090c45308c615d4090852f84724adc044861508de07f2090c1210cda0c1c33b852f0b6e14c2090c7b10ce6224c33b8429060a37a409084bc885310a452c467787020e1c5a385b71939172e3a6822986e60dec114459187721db219cc33906660024070444d84721132272c33b0012146c226c44d077d118e34c83a5083f404420f83892029113636e876500120bfc16e85ca83a7138c2314187894e061a0e4c5a50b2101ae272806a82db0d340b640938126071206fc0df0391046608c81d2860b0c143d9427f85b232e2129c1730cee094c1308bed0b522fca129c25304fe0b64659844d196d19de62b85a918b519761a2834718050c262a383090ced16f61de86aa8a3b16c45aa424b966616dc62b408789a6021c12544ed8ada43f2176c8fb09c60bb20b7c74902de13b491344e78bba118436644dd89c2159c26e446b998e16dc5a7445582561a2221bc7c904b21aca1fbc5750cc90c968f483850cb903e638d80f882231a540888474861b0c342de85d485f310fc32642f382920702088c32505f204441d383ab07520bcc1fa8ff70f221a5425d878f0cfa1c5c38d871f09ca139c23586d10282007c150891c85e719f417940799fc60d041af807885e70be4192811107560bca185d02d02e50446350867d064a0be434681110dc60c2a179c68d0d2a091a088c2f3064a0be4807830b12ea044422a85a9086d0c2e34a83250d1a091a179c6a105e60c9417c868d06163f441b483190cfa1bca185c2f3064a0c9c1fb42f385e6160c28e42f38a3a0c9417c86e504f20ea41d382390616199417989550b66254a372d00f0a3b1a5436c409184720242162c2c5037d0f3673c87b30fd20f3428e44cf89c6133a1fbc40507ee395c24446e38e863f4418c830c841308241b646e18c3a18842b0925c8db34abc1ef8389096d1b4e1a582a088eb452c1c284748da315e495b83971cf2471a367c4e10ace1d240b59226817702ec16946cba4e6458c1b6462b8bde23fa2fecf8925460dba1d8c7150e3a0eac1d8830c8a4308e41698947036d0c9609283f5064902ee05d83be899f14842f24325864a368a251c7e30532000a192c12507ea1a541924437899e17f42a58ad0864b0be425181250c5e0f8421b83f907d20c94237841d05960ee431586c78e9248643cc462b86e64abc1c384b68093012453d44a3824a0fd434a812505f218ac7e884a308dd18ae3468125087619f421b83250f5e16e4838862b11011b161df836d047208cc023887d02e911be21d89b0864b10dc83042f9864a11bc1f542f785ee0be2237c3250d2a11ba357c5b11a0912fe25f86ae864b1a5435083f50d1a049433e86b90d8a0c941c28c050b6e2c72192c6b90d8a2fa4192838908b62a4a362c37b06fe2fb45fe817317f2107c25c86bf0c52116c423844d17e50c966528cad193a32a40b9832519451aee1c2837b18111ae67a690d717e91ac61bf8c9c8d5f304c1bd8bfc8d5b186c1df82190c01146e119851a8d571c34310825500fb08ec03e46a7888a1852351c7e90c011a861fa929b0f1d1a7e03b851c862708e42c180891dae0c4a33dc6150c350c4e1898f328cef151c77e806f000a08e41b9467586f632e2339c48b0ce30dec28f466fa3663432336c74d1f2a42b2335c6c3171d184617f83be894708cc11d866a82a7117c49d81530c22128c02b42f7856e0bda0fdcf7703f5091e1e0848907be0fdc123840481e709fc28c408b8e52022a027c04f01e519ae1f08668861703047dd862084a70c2c79e40a384a6028a334c6e90dce03821ccc34907310c96314832483ab0eb47794115822a0752192c6bf089a12e442341d58e8213a42f78f750ed60c9437981d509523b42333c667177616a45ca46678b6e16ac6db458d963216c45f0447588ea1632332c2ab0c41198e26f923a81ff1e7407f46619bf6379a32ec65d0ab6153c537465d986a154c53945958b4a2c922a8c5950b5616d461540f3a1aa03cc87642f582963e6417a42fd81b603741d782fc8a2314442a842f581b6) (ReplayFast.packedGroup 6 0xdae087845f06d608b61bd81f28273043c116841102720c5e2a387ee8273100c3d8889502721412116c10f08be0dac20840138806043c116837b08a6148c00941218f622254449886f062e0482009c0130a8e115421e401382e61d543d888950862204429b801288a708b41bd810f08be0dac3d58431073a0f2c21ec4b506e510c65a485b5196908b61548403021e10f422987b1112a226c44987891bd210c409c8c7318ea25344a5822c827321bc42e8139195a05cc18d8c9a88631ec444a872509fe13e482a843104ca327a229c54708aa1fbc22944558bb6412a21ec10f08be0dac08787ab08a610f427c4453896a172a21ec10f0f620f2c44a839b0fe210c464f8b65070e0994083848703de23cc807443190ba16d45a3855f09fa041a201c10f0d32107c21886b908061ae42d890c7168d10c6265825904721ebc35e861d0a8e3d82211c3e50d5e2d5a201c37f06f60f7e2d88b1a879737f421e88a486d739e406c854721c10d863f7857504250cd65b08b6716d22dbc26f86250b9d0cce5a385ab194509fe13f8c5c863b2d2416c8b3285eb138c2ef879f1156264c0de82f485671af42c9429989960a6412c40e98a9e39ac67940d989c6117c0748e0d07ba00bc31b863c815b02b40ea80d906d50a7e5a48b4716a22d5c5a783490cc506960d28d848533146c95a425b89960964842807d08dd096626583d71ed60b9c386805708ae0aba0a7c53d0b62053a109c45f09c639ac1f786cd1192084c1e542498b1216c42ca41d383a616942d58bc483a738242d88bb8832f065c2d285ab1679065e64685b11675053e2d28b6881f71204842805701f611ba090ccbf063a1502087c63b021d01f6119807c821f0484087837b08c90486087814f009a097412481d3021e053c026819706f634f40908d41049b07548268eda82430dec0908c6916c61c9412688831152114c1cb92b7096216e438184630eb909361bd810708a61154211424986f62d8c69d8c691a4a076e1448f3c83a701340cb868504e1065e087814f009a0974090837b1a7234943938625117a057c42d812b03b6074a087c14f0492096464e8381152e06fc6678ccb12e2013412e88bd10c2217444d8699124a334c2aa854f021e33146638cd70e8213841268196849309240a782598d1606fa124c14f193a013412e8ccf117a216c6f4825919a60dfc5f6838104922a5c1898cd684b31a640df414f8b6e053a124c45d1ce5053e124814f04b60dec1c3838516ea292458e825908c9096e1bd85b316c909260a78b5f168e0e04523824906fe2c6c8a582599dae07ee11c92b70af2022430a414f83f60dec229838714920e1458e875504a208e495b85790112122c0a78614849316cc5a64207892a3ea20fdcb4706fe2c6c0e68b47009a097445e885b08a6147c18e8b4883ef15842d185db0609079e14890a08127024c0fe41db8b9e136496141d396c604cc69841c99ea23f54298410f9152220c08791ca838b189442f8869208e22f20dfc52f070a0dec6024077a4960e14938404d80ee013423a4077809a044403b8db882ab0dec23940778d1601da06ac37b155901de03b80d502aa153c2a3804d037e07242d8854303b62e220dfc5af02ab03542a3804d2296055463e8dbb1b0e0994312815f025607246d187b31b650556026914b02aa16dc59e415581aa151c02682651b4610c425381fb0c4a0acc3d9412186f613ca06ac68b01aa01348a58da30b5e16c40b18527171d035634580d5009a04846dd8925112a058c6d1412181aa013421885b7124a2cf444a82650bcd01de02681111b7201dc0268dc080ef1a6402681bf00ee074c345872503ee18142d8866a80ef035434c81bf0a8e01dc1bd804d03a636f463e81211a6a09940aa8db1235e1a2c6dd41559392029438981c502d616e420184ab014e055407083351b75074e02682a904a107363458b56837f01346e080d500ee0aa402687b1112a09440b1c1c910ba058c2d8818702722cda0b1c85d18fa36cc09cc10703ce157a090c38715a90356026914a817b33a42d98cd680ef368c026c12100ee013405e80d507563f4480783190c3e0d0206ac0bd009a01dc11c812101aa0e5c95b85790942039c07e86ad07b6180207ec57909c623ec34487e9079a17840e983d90716058c124866505320b8c12d40e78af2081c0fe40d5809a12941c283de817b0e9403b404d80ee04840888699009a02f41d5874311fe0f1c2ef80b51fa20da480780eb0d7a0c9c19980e1138a02240e6812b0a3e106c06a8701053e041c44140d592c627344de89150272283a05ec07702420d9c06a80a3847202242c181bf092a07040b3903f0406052400d80bd074e0aac34580a2809b03f402640d584720e5c95b857901ce128404481bf039a12540b3813f0da2180404d825901aa0d8405ec583047202240df8167201e0ccc332404d81620134290407780ee02f21f3c51f070a0e1c1b1ca430b5629c205ec6770ce20e245f685b7163501de05e812106c601da105c20b01c10d8e1d580eb06d223fc2ef83c712ea147c1c3820b01c23bc445b40eb84760d8a03bc077070e03ac53085b715bd03ae03b8387022203ac249432fa39640e425885b9096503ae03b838701d602f41818265065e1a2c214432f865e16dc56891af15b50cbe52e91af14a10c0e52285b71509)) (q (ReplayFast.packedGroup 6 0x7641108311201e0e6c23480f68177002431d80a7096a1222053c239072e4adc0288579094200b404783c7061d023e11c86ad0c020e4c0b382c4805b4adc1cb84a10bc20c4480783a704610026004822d001200b4022c24900770e1467a402d8c76002413881aa802f16341c28011966616c462e4009811e00442a380090eaa00b400b874902d6029405392b1041e0224117922702de038412b903f083201341648448805b151c00b874902d6029412280a70bda17c4070401780120a0c24f8265079e16c42da86991b9e37548d7868b081100266bd80090a8e05ac05284e90c56380c79880a704ea12ac20b400985060f441e7849f07a609947e883ab06d223fc2fa8311077e08d4334833f005a0a240044011811e01146bd87b1112a217439282a90022079c0f9801704ca02ec01d85b5190902ee2d68134802f368c82a863f0a32188c22f831e80230aa43d888951022200c3f8885d03e6368c5bc80bb007616d46428265020e005c31f81e90a32188c00884068177368c3d888931bd2225442e87250b5a16c45cc8b3903a2099435e90550c7e09a428c4045811e35ec04781f50e8601147e883ab06d223fc35e85f506220efc11a8669032249cc50880bb1c1a097422580f2811f18ec0288163011e06340cb8cf504ca1d542a382a904a2061c1c7834b05323bec2d590ab0d321c5c0e9850b0d16381a14cc5b10b4a153c5d541878c16061a0c6c7550a8e06320d5c11b0099023e31d8051011e151c02881ab031b0d6c1488393099d058e31d80510532058c67a808b8f622254408885d0eaa0aa40cb8b7b04ca09fc08388bd09b21c7c0458efb0b1607a40c6915881171ec44498de90b6216945d5808b176d058e14c81630236452a0b1c7b1112a1d5415482510236058a14cc63b00a20a64047c5131fa20eac1b488ff20ce17ec1df839302ce0ecc19d8291057e0644206834d009a04fc04742998c7601440d58299039f34342d88b5e83571d0c1d5836911fe0cdc2fa804d0622073c0d580bb05220e3a14cc299168a16c464a429989c609fc44a874f0e522ec42d88e0080ff099417d807f0fe61c3c44b408b852e022a13ac20f07a106e60dc88ef028200bc13b827484ff217408391650abd08de3a38631021e0c7a0c1c56d046e060a0f3c34b03cd014673584e10ace05ac3a4804d00a246da045d1570b860e6c926808a840b1d3c44a885d1b2e157c0b94073840a01cc19480c284eb39ac02641b187460e241c28aa283570efc0d881ab00820c041b8404980920e241c38bfc845b10541c281f2844f00ac00d8274843b1d3c812872915f9042614b8747077e0e7c93990828017002c33c407b89c6073c0d7810900f5083643388a905d907260f983870a56183452a414f874e0382093c5f7070e1662087c02f06960a4494e40e9a1560874411408d88261aca016c48f0cc1004e2f992bc801322f479e8602800b02342a3802d06f6004c087800500d603a40048127029e0724116811b07de39ac044820d08921a2c96d82270ecd083626484c105c217ec1068614845b39ac8f441c989ea1ae42a783ef0391069634c841e824f043c1bd8309045903a6087812701d219ba002c08d005a0dec0878013000a07ca093c4030cd90236016837b0e56043c093808d0e9e225442e886f19ea138c06c81731b2e0f743cf8e6f08960f5418e85b104fd0236093810f0a4600b41bd810f011a039409383810e560dfc3a78895062e039421080090d160a7c2d58a9d256e0e5c2f484cd05bd0236093802d06f6004c087866d00122d7c2cf85b1039e138c33783d9256e0e5c14c808d05c617841674127805a0dec0f982f5005a0dec1968173034a043c00486270e561d3c6cb88950b320484218886f0bbe049c4c981bd09ee316405b8ce0834b00b41bd810f05ea07cc0d282af083d0cb6016837b03e6043c17a802d06f603942cc42f5805a0dec0098ce905ea16b433742f5821e004c25a866c85b7117c73c414f8a8e49a2016c02d029e0bd4087811b05b50bd6016841085b700b408784f105b6156c21e848c85b700b40a7810f082213c4009866d0402454c16d90550b6214141328b4685b7158c39491ef070e2aca157c23909963dac88792c70bd20abc22682da834b132c2729110805b043c25a810f00260694002802d0cda108431a40059e6e12d4002866c834b043c25a81a485bf17ac16f8339201d069622e802d002619b420f836b08421a2c216874f11260ccc2d58334805b004c087832d034a117414c866d060e151c01642998af20e5c86c8e78805b043c2718f7f11f6004c33685df13260b8414c8723005a0bd222ec403090e0e1c5a384538b6a327a201c4b5021d0cb608780e50f5601dc25e866c846f132c196910d04aa08da009c45306f6004c2018cf488a7100c009814e887b153c7358ab28807043c0098403045b0dec1c0822c8807043c00984b506d616ac8b6833286d746e4651431797e616ac58d42b18b320e142a8422d896a109a03ec33b09961c3435586bd00fa151c8f68dfc82730ac445740bf8f62226c3c4889510de1c9482a86c11cae02fc37f82b713a904865ad85b519c9004e09c837b06fe048400983df0d7104e6090813882ff08e495b817f072d0486009810f096a107a009c403021e004c09c837b06d605cc11684e3006e39bc22583170241) (q (ReplayFast.packedGroup 6 0x184051808a811b09940ed408b80c21a6c001800c80fb44b44fa407b9a164014673406180c200b62bc802d011d01860468003011604f409f807b1cd615f404490ab07de018429c87170e3e0a4426084c906de0e4c0a7407b827a01f403d917e811b06ec045c07d00ff000c8aa407d8afe427202ec47f090500de313826509c639bc0fc844b068e0b64320902680131dcc22f808c8007000c004863b003600ac13b8f370099002600481c90006002447d8037070e233c2d288d2806f25fc2d2897a8013000c00d802b0c76002413980a5001208b4004800311f60112004c0090c76000c00d802b002309dc05240098006006c0148011006e00244ec40378022000c00d802902924ac404b80cf013600a400d802b006e274c2d689f2806f18ec13b804d0e521d3c44988451af6168402186090b720eac0bb4011800618ec00d802b04ee23ec0268e6b002200dc14c89f2806f153c50485ab120d004647d80d3019e17ec47f8cf50116144a004c1492561000e00880090c76000c03e8547006e09c41d8804d098e18642ed8126806f000c004812700fa151c0018011001201741b98387000601f40048037002101762ed83650856186201bc0d70a8e090c01b807f017e099422a82430a8e1d3429685b50d32131c5708aed07ae017430c91af047617741e180e10e8e0e9c0ff407d80060024093800900fa00444af90710f62225442e8725000618ec138804d255e16d459f90550c8618fc18583dd0c4603da03ec0030012049c00180110012257c053807d070e165c25280f30f621eac44a8173086221bc074407d848600dc03f80bf0f5601f2053c01100060024053838701e6257c812889510de12942cb843101b203a40b940f3966616d462c40e9894a0b6418d923702421af412c40d992be096c1e5845f046e0e6c0a98fdd0e3623dc46440a792be090c01b807f014e02fe52385b51531029e3d8889510ba01f4132810708be08dc45e80c280ff29142da8a8680fb1ec444a872504ca041c82a8a5a806f29842da8af08007002431d80030a8e00dc138804d00fa39ac06c83870ab101f6008863b04e20134004895f03ee138c43587e90f6639e416d907107ba11ec0d4844b061618843ec823b077205b40d8403780120044001863b0a8e00dc029c3ef01d2014c41140378372151c02682a704ee00bc08781410a7d005e27187b30716005a001c63b006e09c40048011009a000c1c38389163601fc2d580a712be07dc838902517d62254437836101e500de004801101ae000c1c380371666092c2d58c5b06c212ea01bc0090022035c00183870c7606e40b19025112a21bc01b851f00fa05cc05f85410676132c159870c817f0c6c05f407d8a3e035c31d81b9204a224c6f4889b0f1201f42a081670b560cbc67c8237021211641d383a90772038416786e082131d1c08481ff064e0ef40c7861c82cf2d3c5a885c92072073201bc0d70c7606e4812889510de2174271803704ba450c13b8f3d117a06bc0b983610a9100de06b804d06c205cc01b839508960f941ea926305b231843608685197d058e0018387204a2254437800919e6167c1118b5f0e5216dc66b8361198605cc102862705b20f74354879f08960e52001c0090c76000c03f80bb02c641c439287b120aa2254185885d0c7e190c31183dd04e2013407b80d882c70024008895f01b30d8c1c284268177099491940038176002400887b1112a217400183030a52036425d40038f62225442e872501ae18ec0dc8163084e099413f88bd0e2e1c6c38f81b5052a1f8c14b85d7085201f400141638f622254437885d09c609fc54a8a470b6e2a5c06c80f382e6189c01b82d924ce0e5205dc009002202ec06bc9751fa20eac1b483c701d618e410540bb8022002431d8223155606e4530821d0b56225458184e304fd004600481c9002233d4004838715fe16942d88a5281672a7c1c48bf4814f2fcc1c48a9c8023002431d84e300221d0c7e883ab11fe17d43158337009a0a2c0138e6f06e20db42b580a900d101fe03f8a8107122f6a03fc385070e298a008c4e30022151c1c587b3001218ec00bc1a9005e09dc3f7804c8023138c004863b002209c483887250f62225442e804d01b20c2c00b925104fe0f7c5fa4011801201fc05387b1112a217406c80b30c660e1c00840b38f62225443784e304fe05cc01b8e6f0896108c1ea92630d0a0b643608cbe814f002403f82231cd6087444a84e304fe073a03fc0090c76013412e833722861c8c13b802f0282035c3cf40098c76002403f8271014b12d4026407f801203cc03f8547011f059c11c861b0f5e1284047816b014a213c28b80b280ff03cc00481670c76029c05d87b1112a226c152859910ba1e242af83dd071a058c4b0816f064e01fa0b7c239201e19541cd83a7059e42cc452407f8e06408403f416787560da41e38311201d058e11c81830676132c887925d201e0ae488840f38c760024053823901e6151c30d87af0bba1784188900f074e0b3c28b8135809a081c1fe40f38012257c31d80a7017603cc25a84a481e718ec05380f3096a10e2079c7b1112637a444a881110ba1c9431d80a704ca041c2af90550c7e22f41ee84fd0c4603cc07b81df174607a40f7897308c601fa07bc45f210a23ac18f801f236103ce02683c1080a1d1c14b83930686) (ReplayFast.packedGroup 6 0x42400580030d2a385a087c6951a25042634a800b0006041e2d88bce816702cc1c2838714e50406617838519bd03f61c38b5481f718bc0a940f7825e051412040eb98ca0e0c54740a19a260e0c58540518006014401c409380d6086c1358e428117000c5e74037a102488a012c1eb055a078a005c691213a000c2bd83308007009401b80030c76002c04b801b005202544a2898f044e0e0c13188e1011608e448c81eb029223ec7b1408b804a022c005c00b0142039c04940b181620702073c3c704720c3c20e4093801602841d280a10016039c049809081cf00dc00580ad004a000c31d80a104e212d411f84b504720e5c95b84c501fa1802056c3db0ca9028e04880e7072d008e011800c8143000c012800d000600940058023a2fe046c8aa400b8046002c012800301e502762d58cfe80170094001802316ba028c632803717fe002c0568173250e189c751885b10c621b43fa86a905ee112c04e80a11e8e3352056c0eb0147008c001802522c1008e012800b0006028c1c18263004603dc09780ad159503de07b80eb801603a626885750b7a400a011c023151d02b60af86250d062c42051c025006e000c5988a7d025a2f9c1328c1d02be18943418c4a804703a4565400b804a000c0518023155202b40a2812f0006009401b8bff1a3e18ec1388c6504c20cac78a8f0b0d3a06840cf87471c663be408088e708660eec814800a815b03ac01280030046028c01b8bff1a3e18ec6328261065603ec6918cc1028605cc056869c81f7000c0128d1f006e2ffc5ae805f1a2e1d1c2d5834f19fd03ae001802522c2008e0758383004a000c52f80230b6a2bba011c02501d60e0c00180f700e6028c01180fb162e1d0c1e383691fa20eac207817081f70e0c012800314be017c58885ab0e8e0d3c58040f781d60e0c01280030c5903ae01280370006033401b8003004a028c59885b70b5630a43f78c3a814700940758003014603ce06c8ce681d7028c0758003004a0e0c076c60f15dd03ae01b80250006028c066cc310b6a2cc2051c5750145031e2d58b5c814f16b467340a38146000c0129161070618b2051c025006e000c03acc410b622cc2039cd1f07062c52025cd0b07062c1a012d0ff004a006c025863b006e089c06290ed01a200ac34b868705423f8c05d404ba13a16040128037009624d42d6892a809724d484e88bb018a006c87680d301a2033c47d856520fe24c449789590b7608f402540258e7a2674012405f8e5a1b0c0e288850e020adc09c40238e3e0d340114025a13a161c34b803700ea029c84e844700be0ba431d82710e7a0d4c23c83db019a031c0a280eb0d0e425c220842f014600942ff819301e603dc1cd80731dc23be478b8e331e2603b478740f78e7a01040f885e481e705140ee8af51f6a3e4c7ec8f1700e607848ba40eb828a18ec13e8b3f011e098415d821f1e5a38c2066c03700ea0f6c053909d088e017c31d873d018e05143439097004a064c5218a6514d2298c0468a78814f1cf42e3906f23ae0eec7b283db06e20db434086d280eb1a5c03a83bf07560e6c02f80370c7609c484e80c7028a03340758687088e029a075c1450c7609f459f808f04c20adc10f8f2d1dfd03360a2858f213a1cf401b863b0d0e425c2238025032629b42d68a72818f15ec84e40758b8e427401b8687212e0ee403a40a780e63c2c15e8e3280bf1a5c02f40758e7a01d41508209014d01d6017834b00e902ee05d85c50536394205dc2b7055a0aec72d408f8176023a02fc68700bd023e53182631501017e01b909700be3f441d58061250249dc09b836c80c300bc1a5864e80bf427431d80370af6051421d8447212e09c4047801f003a017c030847907b6417c72281c702ea173435a40618e7a018494e871d0199023e01b9097011e11e41ed905f076e0b1c053408f806e425c04780c7019b1cf4066834b09464a72066c06105ca036c066408f869a00dc84b873d005e01840da85cd022649dc1d4808f213a15ec2f28d7a80c30a8494b85d4806f000c31d8061006e006c014869b11c2263c4e08919028204b404a801b013200ac04b89d712ce09dc0f58f091dda08941c883bb1e1903a6589808d14bd03662da8b5c819b0e9c05340bfa1ca22f2012c025211a05d2051cfd107560da4186407f86d2403201bc0a3006e1a6c03f40a7a4ee47f203fc0030b7e018400180a5025e051411f80d70c761a2c05f807f014e0e9c94a82cf01c208ec173862102b60bbc13c8f231e0a38ec2e0819b0c1d02fe26383d6814f03ac03f80e106220a541df836d14221b14089802f003a167405582770c2e0a14242407f8bba115c0214037814600dc05380030976148c33340378d36000c8bf80a300fe000c14591610cb600dc32b40a380c2000c05180d7014a018406b80030d3645fc10091548147000c05180a50d3602fa02bc0cd08b2130c02b40bf847e16fc22f84c701f5029634d800c8147028c05280a78aee4272052c06100060294029c57500a5029633384e309ce15d43d083050352045c2f08171074e446a051c0030d3645fc109915480eb01d41b8408f8e7a1c6c38f81b480c3018404d80950052006c0158097000618ec0518d61047224644eb8277011e07aa051c69b00c2022e001808a811f05241ca8f628117289c2d28a1311f605f2030c08b06ce)))) (q (q (ReplayFast.packedGroup 6 0x2a34550825f14e9006e685801b188101ee24f807a80f305140a0811d0a01019e22f839d00ce1af414686b70b720b5484c916918a901d6001800508e101ce19582610285019e398839d0eb622a44088c5501ea453a006c1f3001a000c1bb8410801b1054006800306620014052400d882a07cc00184110d260dec006406396462fbc0968a6c80af2f4c02b85b11c35015e32980031afe345c1bc84b5162101560018c0106f2305a028c00306f2352a00fc01f1369012e4f7804b13d64994632404b989227ac64c40498092216c4fa40498d861cc46f488651ce60d542574041982a49b45ff403999aa0ddc69f403580060012016c07d207100ae1328cae8053099416b401b86ee35ba00bc5db0c3500567778a8e8023102c2814007805e007413b4003805a000c33e802d0022001c06980d1019e03144ab801502d6014493e81a307560bac3b84015805a00543468002802b001c016800307c2004406980d1019e026c3798fd1002a358411c86d1003606641234015800e00b40018011002e00547fd8556802f43fc01640038022001c001898312720e1487f8a3280231a2c003803500220f840148367002d00a606980d11fa20eac379833b201d005e003801107c200d411c869b019e026c368868f002e006e014801b0292034c06886f9012a025c4c78a4113ca057477b8918802300d4003869b003600ac0018011146500d634a869b000e000c5168a33006a00e478085108073001c0018a1d007216b44ed4039819e23ec3674035800e000c50e80cf13ee153c49288931bd200d451a807f121223ec2da89da806b00a400d809903a21b2435e85d3145d00b60038035005a00e40208389070a2302020c8e10706263a01cc92111760e1c4a2402d8d2200b201ac695005b000c00388d713060e1c1c18a330d3624e2013d2972502424a00ac22d0019002e396814c800f00540058051005a0054003800b096a01341d2827101ce009c0a88067083900b60058015000e00b400bc239096a160c0448134802b002c00a80d712ea3f441d5804111fd00560018007002e00e43468007002e002c00a8035000600e40c58252806b005c00383e7002b002c00a80350ad2115201ac0150006001c00b8039001601248388725006a0ec433e83f1036203ec090830a806b0fec7e940158016000c0038017007200d400a82b0806b002c0038017008a0ac200bc00b000e00d402586950006005c1da404b806a1a54001841a80030f1400040358d2a000c003803500aa13542da80fc806b001c01a800b002f15d400b40358d2a00d40018356806b1a54003800b00060154001804b006a0cf202ac35d19bd012e2848127008b131c2ba84b30a46095402b8600800f002c022800712ea3f441d588ff01ce01063a180611f5a1b2a003c0070cfa012a003c04b0016001c02084dd01210106003800b074a002c00382390096011405680270082160c03a805500c611e482f834123a20b0c1d38a11028e1074472860100ce080c32840678b0611141fe40638b0608e480783a70cc901562c180cb00f2021a020c00b009615340034027815a0e5c95b84a111661802003c04b0d1a002c013803500ce001c7c8823e800f0114033800b0162009c01a804b008208ec01b80c1046608ec02a83a7077a001a02ac99501c1001e2b4823b046600d40a2812f000e0aac2628617088a10ac0a2812f0e9214ec4668cbb1daa0c8c06f80f702b6068471d40078ad21d2430c85db000e398c87682f9044a007c01083f90e3a18bc28684770bfa1bbc1158dc8800f001c29a844907f20fa432282cb0d8d01062b484c703320fc403184550c3248542f1802100aa04942364027808a019c01380ed019a0e0c07940278016009c80180270016011402083a707520fda020c3bf07b611e423782110aea1a8a013c00b047608cc0258045004e0e9c07083f50f2215d4155878f21aa052c14e84b31f4a1122013c23307ea1e443c780270081019e160800a80a308e4051404b80160114001804b0d0e028425a8bcf0b6e370a025c00b008a000c16080a1074a1a7200ac5610029011634a800b00061a6c01fcbcf0b6a16ac2db8df11c1e11446e14037806e2a3a005c03f00a216b4022800b0212000c957804b02010146005810900060e84059804b8ae2022c0948110808b002c0848ff700a100fe01f800b0212012c11688b30089012e09b803f801604240018039027a00fc3468048807f0c9483887b1112637a444d87890166000c01c803f0cfa06c201fd1cb0c0e40e201bcadd028a04bc057826714bd002e01b81090016000c01f8e170096019c075403f806e042400580030b5a01cc050803f1fee339a075c08b1b5900fe0508ff7007d02c60758be681170fc433e874902d615c407c81290c9901d68a280c1016100de0058023006e042400580030d1a028201bc03700e7002c001807500e6385a03ac5b1011601ce0068067916645fa01bc00b0212000c050867d0006002c08480a1009604f409c806700ea01cc07580370706458201bc613006e0742025c04b188104f63a18fd1075623fc03086cb0cfa4a02033c06715f504e66298d2307062c5a050c0a11891042634a8139000604246818387160a04de0018db9026e144209cc695000614740848003070e36e428884ef026f046c19841218e9e226c3c482928213) (q (ReplayFast.packedGroup 6 0x31405580630d0e030a031c69b01621eec055806b00c6003411c80c080d7418c03580b1015603241bb869719ca017c3488cde819330cc1bb8ce8816301ac06480d70d36036406280b081b316d458d40d7819201ac09883770d3601fc062c2390189035602f8cec819313d4006406b8156003484e806b019204cc0988a49047216cc92f8b62819302ac035909d16ca04b4558800d0472497c1f540ab8ea61c5c92a406b8ea604ac38b8503213a327c2da909d168d0166055806b00b24adc11c85470192035410b8f6681ab02ac0358059256e0e5c25082390a8e035406b83bf05fe0eac082861481af016403580ab01924adc1cb84a100060ce2064c0ab00d601642a380d701b2032432a40d9872e08e406a8fd107560c3c80787091fc5035e02c80ab00d64adc1cb82390a8e1a9a064c0c901b6113c1a040d5a56e0e5c8e386d121b20f32055c0ab00d6016400184bd0d7614c2055c06b00b2152c00184bd00f701ec0558bee80f7000c1c2837f193d01ae035874d00f6000c0aa406b80b2000c06b854f01a9017603580ff07f604fc3f4805c81af000c06b80d90d2a14c206cc37b070a1a5460440d7800600148be40d580ca0dec037405981aa151c04d80cd0c96016428340d58e9a000c114408180060ddc69c406f80de35bc04086971ad902060378d6f0d2215f46368d6920c61a1c6b88d6b01021a6c606406f800a01bc6b440d3a446317a03cc0d300f2026400640d381a24274556800b0d36034a03cc037159a03443438ac705821a6c556807f050203545648691158a035c457405980b201e201bc0d101b226cc01b40d98b62292a06bc2630015035634b80d081a70ddc03f40d19596002c00180d4819f138c85583cc80f301e428340cd8436044202ac055019a2c842d48b24819b16ac2db8c2080ab15dc3f483dd00aa033418285b90d0e10d401680d0819b1a4424c40558002015403fc05114fe032c03f82f101ad014603f80cd14ea000c533805101a602441e480ce81af29cc2d88a4281a71a5c03f40cb94da00342d380ca81a31a5c04840cf8d0e29da066c69100ff01fc53e40cb800229c2048cb2f012216c461f4077800601da049cffb0125022e0458d1e815b1c6c21b4091815a29ec11c8091018b3b9c060c5851ac21884353861a815f08e41cb86a7256d02460488c50815b02b40018c12815b0de45fe40ab8006485a032c0650156342c34d8bf480cb01940568d09015e34140558d0b06fa2a7c2c3869120c6340c02f8d0c81630df400540af81561a1c68540ad81561a5c68540ab806a340c037c0030d2a1ae2034c0030d7101960018ca4808b39ac022403780ca366c0018d2719721a6c01b4065800619d4693403786ee306a000cefd0bbe02b4000823904660b7411d804301c240243b5876d00d21ba418c87171156011c017801d006202ac23380370c3201941f8848480cb09dc2ec82d300cd00de05685df000208cc0218efd05ba1db411d80e10dd21dac38b88ab008e00c42638466800302b42ef92b500021db426982fe80034ad42698001015a1842000d2b500de02b42ef88ff1dfa1c2418c810b068201940de82ff05c217e417e90090e2e039445580af11ca243c3e184430d2a05140c98037000a256c00040ad8bbe037405692b5093a010a056c0dd0bbe010c2548590813302642be857b0aea18b2052ca5f013f16ac58040998af615f404c809a810f086c1fd86470a0e0ffc03c400b819a2a8400580a5016e2aa203fc74d00cd002e03f8067010e41fc005408780fe29940438aa715561a44550809f1206031204fc087154e01fc53286911542027c2588aab001606742dc80c4813f033c03f8a650016021c5538aab0d0e2a8c078803d2472240c1ee813a80ff1a6c55480a50d2a2a82005c07f15420294554869b00fe2a840528aa91532002c54b83e3010e2a9c5558a65013e1a1c55186c3015a02c204fc07f154202945548a9900162a5c1f18087154e2aac54f84b9007a030203fc6910131002e04f8aab0016032c5558a9b0e5e1a1c80e8aa30b7201fc067c691154101fe0438aa7155640e43618ff90d362992005c0cd1542027c34d8a65010e2a9c2b78aab213a1a1c5498aa30502189403f800a813f2aa4052809f1541032e04380cb15420336348809f1551032e553875512060294554869b14ca031634380f1154503063438aa2816f418c2c080b38af60032058c2c1152502b60c4889113e9029631d809a813f1d3404cc69500cd023e0018c4f011e05ca04ac37719fd00e601c8c28811f0ddc6c1406780ce025203ec9e717d22f741328c0e80a3023c03e404182f60144020406782f60102028c10f012e027c0018caf00a2348c66085ab19fe16dc0338098813f000c65780511a4633041ce834902e64a84313809f0d821b2468f868500ad0276345805680a345840bd809700a215d4183809c80a3036402840a385b20d2439986290d7e02dc8a6809e81430e74660402b9aee00ac63b409b800600148a0405180a2339a04cc00322de3352020c003083e0654001841f008101162ba87ef0089025e04b837907022d7204bc00316e60e1c5a340958006107c55481b31581022e04586950123000c25f408b806a344202ed0790156433402e40878d2e000c0d28aa880ff2a541ce8003152500ce1bd8b54804300cc010827680fb) (ReplayFast.packedGroup 6 0x457c02fc751001100e615483748047008c028801b06fa002c01c84b5001900e6028837f0d2e006c154802319ce16cc01c402380a20dfc00d869706fa002c227802280a3006c001802b001601440208cae80a3000c00d8b470552014402dc5b7037d0146001801b168e00ac00584b500b5012600d802b0091006e1c2801b016e0ddc1c1800300821a1c5618abb0d2e1a4455f805f1571006e001837707062b04154805100361694006809100dd01461bb800300a2352c1c18ac1096a16cc69f405185520ddc0018b7307062b0404885ab00a102562bf800881230ddc001817f0236119201dc04100760aa403e80030b4a006a046c21900cd01f6037837d06ee002c037837f06ee010467f406f800601f46b1806f1aca02346ae802700be1a1c6af408d800601bc3488d6480df000c037407d80061a5c6b2806f870a328a030c00524ad009e0378061004e01f434a80510103000c1c2837b181501f603e807500a101f6037807d1c1e000c1bd8d5c80fb000c002802b001e0c4c87d8e0a80c3009c67f8061006a33da030c69519fe2fcc0018f68804f1a6c03080090ade161c0138ca30b0e002c1be8bf280c3429434d802b001215bc2c380270196161c1bb8ab4804f0eac34387370ed6018401386ca80df01bc70880091a02000c6b3806f1c22161c91f406f9a02000c8df406b8be63d643b6405180d630ea01bc03700f20144037800300d6031c1bb85ab16e501e6028800300f20dfc1c2833280f3000c18b837b181616ac58e407380062352037cc3b0b562cc2035c003012a359201bc69700d61a4401b406ba45640248318051259215cc2fd806787b6069a01bc7372126000c071922b00a200ac03f800b006e0ddc55a88c5157e2ae41318a8304e2292405a80730656072c55e8f8d1f1e1ba415a83db236a3922028c00100a202cc831405180ce0004028802280ab000c6968cc106ee307201cc00300710146000806700ea22cc00640158056003e00a8a8f1616003c589800b14be02340684015801e2c4c3468b15151e01e40018067158219fc0518056801f03b4037801516160fec00780a4802b297c0358055162e005452f8157013d00560018ac100ae18ec0058345002a02fc095812f00a201be52f806b8b6e2b7202aca5f00aa2b743aa85b50b562bbc1b08b0080ab16dc52f40518132208a027c6990d1a01d2024c0090b0e002a020c587001100ae01583790702010434d802b06f2013c02483de809f00ac1bc838100820154032402b8056013c1c3817b00a2027403340518056012400186870d363042015c02b00a2018e2bd800880a30144015804900061a6c2da8c0680ab160400440518092000c58e869b005705ec0338695012e013c1c3812d000635dc01586250006057c696404f8092000c5f4869b0092000c5f4817b00821a5404d404985520df40018383168e05ec03380090af6114a004c6970092427402880090d22329a004c049213a0144004869b17d10026027804900a2418c84e8cb100be0022028c04920c6018c0e7804920c6018c02a800b00a212d405e40638d221a6c02480550016013c00487530e461eec035806f207222b43c486c300fa03c40318bea80fb034c5fb406f809216e42e190fd00c901ae06a8bf080c718941a4824f1152217444689f509be136c1ee8bf30fd22fba02ac0490d361d4c1be817b0e2e2c6c2da85b117de01948558054809f013c024909d195a002c1be869b17f9013e024804f00a22d6c02dc5b100c9013e024804f00920314032404f8b5a3392024c697009e016c024909d0d2235d202dc0490012018c84e862500b61a5c63a826502be34aa02dc697009f01241bb869b0121012634d804f00920202027c049213a1a6c348804f15720e0c607404fa13a1eec004805b0d361a44035804f087e1b0c1ee87530e4618944fa802d10b621744328883041a12bc77a870104f614541938f290ba21972024c691009e1a6c03e804900b600243dd909d00d600341ee83ef00de170c01685af1a6d012634d8691009e01f402d83dd00120ddc0248c3d0b622ca202dc04f20c6016c34d8377015601f462185ad18660fbc6e040ab8d36016c040c37706f201fa03ec7bb213a43f411c843f0c29016e3489063213a35e4004862520c64274031869b182e098c0af8d2e809f1d4c38b9063213a013c02d85010ab901ae604805f1aa5016e84e87530e2e018c004804f0d361a44280807d00b6189402f815f1805016e5b685b51a8d013e34d87530e2e0de41bb807f018a016a004c7530e2e0024027805b8a020032027c00900d6018c343909d0d361a441ee805b009e31c41bb8be2809f0f740408c11009e3112040c5af001a0fbc040405b9ad6384c648804f868a099448240098012013c028c7bb213a02ba027c69b00d61d4c38b80090a02060402d8141005e1b5c3439063213a013c151805101760ef42374051989a30441bc8050801300240358687213a1a5c6be8379018a2c3a004c6910df601ac3a987230e2a1a1c83187bb213a002405885b501562dbc5d78bd116820d1472e400980d61d4c38a87170d0e418c00440b180d61a1c84e8d7306ee1a6c62240ab878216d42d38153176d00265d08def1b1e16ac6ee80091be60234643400980120f02035c6870a921a1c0358ce124d21d4a035c6870b6a2d5a031c0ab001a))) (q (ReplayFast.packedGroup 6 0x1400085b7005e005400e800b02564b0c0094009802e00ca000c0110072008c0108045000a189400c804309c623ec000800d006e0d1c132864110e21494074800880170994014886310120d440018345001500860088021000a006402184e30002011400685750f421e3c1ee802d007a16e425881191f35008601885b7006900060068043000200842db8026804700942db8022803300fc008c007096a00360068011007500160028018801f00140074045800a015a021c0050ccd00fe002823e807700148aa4039800a31fa01bc00519a900d60028dc8806700145984031800a2f5a017c0051685009e0028dca804b00146c44023800a2e0a010c00517b1007e0028c28802b00145ae400b800a2dca004c0050006002c009808f002a2f542d58008802b001432d40098012009425e400b800a1964003800517aa16dc32d8dc70af20172003c015000b0014010837b006a3334010837b000a007c026802b0016000c011806500b6160c11c808904da12f47fb8006804716c400f4005800a1a54010837b0056002c25a8065002200d42d68cde800b00841bd802b001612d400880050e9a013c045801700ea01dc256867d00e606145f54021806a000c010849b000600d4010809b003e12d42db8d3680431a5400f80210b6a01ea010c00300360044459848a803f000c00f803516da005c34a8b1c803f0dec01a8b55002e1a5458d401d87ba16a47e980088033041c01f8e168023018c00880230031004600e80110135006604380118afa0064008801d003e00840498068804300d4288401f80221694004401d803200448bf4019896a014a009c09b0029004601187ee8013000c004801122fe004400480270eaa004c5dd80450b6e36da009c011001216fa008c061002e004434a8bf28023018434a8080801300242bd8581002e1a6c61c85ad185500160028078800f125417940058d2a00440018007000a106c25a809a8023000c00380050a21001e00c80130bea001c00e88fb003e1b543af86db05a20cdc02684e3002202a408d80ee803f00647e880050002405c00c8fd1000a000424d85b10065001e00c8075002617d42f985ef0032000400f804d00620c4401791030042001c01b824d007219a47e880051b7100e60428235021a0efc187876325aa02b40d681b6806f004c00c801f009a001c4ae80210a660072018c01f009a00647fa401f805e000408d800c802723fc00c8013003e1dac0ac83af00e201341388007066e0bfc7d481d90136021411a859d1f5625e40db401f8026007c00c87170ee601342ce800704e2011c16683be803f004c38b8773009a00641d7803911e9004e47f8005003200046dc801f006e00c435e876d0ece0b9c38b801305fd00de00080370b3900c600f895111fe001400c80010386044c018874100da13a42a2403180b212443a7889510de204401b859b093613ac26b844b0075007e47f80050032000401b859d0386166c22580310d7a007c0ea8115085a01643a78895093613ac26b881110de00ee1cc8c970d4900c647f8005003200048cf876d092e01641cd874f093607b426b401f800200dc00f83af0086115c01886f28073001c0ec403789c60032018c3af0b3a11f432f402f8032026a00fc0b90ed61bcc38b806a8033000400680190046033200cd143116623ec271800100461ecc3f48e4307da192400c801f1cde050434f830504de075c230875f0ec60c440a383bf0b8e4132011c02b0131006e00b802b00fd005e028837f003601248b0803100a20df400d800b0af20024018805106fa006c005801700460dfc154898f04720e5c95b802f011a0aaa018c05106fa006c005801706fe01044c7800d0472160c017835f00622d72017c321062a0efa012c5db09d90076000800c802f008c028837d00360aa40058017005e00742be88b308b6033c0128425051d0076028837d0036002c00b809506fe007401783ad075e263c01d823907ed00be00b805106fa006c0058023055200bc01b8239072e1f0c237808d03fa471a01bc05106fa006c005803b005f006c028837d0016000c00b817f012a0dfc8b040178036005c032805106fe00bc84b80a6802f006c028837d005e425c1bf800b047215b45ae8017006316ac03e402f80a20df400d800b001a08e400e80030b060854222841c804b010434e401d8092007401c804900a20dfc00d82a9006e348c011837d001e009411c8b5d00ce01540ec839d06b20794143401d809201441bf801b131e0df4007802f003a00c4025840101e5012e024803980a20dfc00d9160804b006c028837f00460aa401b837d001600e4773805f08f201bc0b482a9004611e4028837f003600dc691873101160df400580250cfa09c40258d1301220ad41aa8e5510f6040c041817320520b0c2e9409180a20dfc00d82a9006e348c0508fce80df3b9c691808b00ae417c14086c301423ffa02fc05106fe006c1be800b1dce0efc11c9160807301441be801b0016009415480230006019c0bc4025803a047c08b803900a20df400d800b02ca00940b081230552017c84483bd0175017e028837d0036002c154803700be179401d405f877e01441be801b00160aa401b837f24b6348c02a8b5d073a4604759402580a20df400d800b06fe017c037806504722d741df9181004901be028801b06fe) (q (ReplayFast.packedGroup 1 0x1c0fd801e800b00240008019001a000c01581fb001d000600c8e6b000200341f9804280030064008804309c6003427d80190022010c2718045001a) (ReplayFast.packedGroup 0 0x10d360004020801a8003000c00880050b6e00040068019002e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38201 : (runProg 6 (evenMask 217) (s38201,get4 s38201 0) p38201).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h28 h46 h64 h94 h96 h100 h116
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u93 := (R u126 (R u96 (R u94 Z1530 94) 96) 126)
  have u90 := (R u126 (R u96 (R u94 Z1539 94) 96) 126)
  have u86 := (R u126 (R u96 (R u94 Z1541 94) 96) 126)
  have u78 := (R u126 (R u96 (R u94 Z1542 94) 96) 126)
  have good : Claims4 f s38201 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3563,Z7612,(R u1 Z4 1)⟩,⟨(R u7 Z722 7),Z4618,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1763,(R Z5087 u90 90),Z1763,Z1763⟩,⟨Z2453,Z5801,Z2453,Z2453⟩⟩,⟨⟨(R Z166 u36 36),Z3826,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z926,(R (R Z4768 u86 86) u90 90),Z926,Z926⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z5268 u86 86),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u116 Z2697 116),Z6886,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4092 u78 78),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1135 7),Z4881,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2183 u110 110) u122 122),(R Z5396 u90 90),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7073,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u28 Z549 28),(R Z4290 u90 90),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u28 Z1404 28),(R (R Z4975 u78 78) u93 93),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R u100 Z2285 100),Z5503,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3326,Z7291,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3620,Z7677,(R u65 Z23 65)⟩,⟨Z773,Z4655,Z773,Z773⟩,⟨(R u100 Z1845 100),Z5140,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R (R Z2506 u110 110) u128 128),Z5866,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩⟩,⟨⟨Z267,Z3868,Z267,Z267⟩,⟨Z966,(R Z4793 u90 90),Z966,Z966⟩,⟨(R u71 Z2012 71),(R Z5318 u90 90),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2735,Z6918,Z2735,Z2735⟩⟩,⟨⟨(R u65 Z427 65),(R Z4128 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1172 71),(R Z4910 u78 78),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2217,(R Z5416 u90 90),Z2217,Z2217⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7114,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u28 Z566 28),Z4340,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R Z1577 u32 32),(R Z5016 u78 78),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R (R Z2346 u110 110) u125 125),Z5709,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3378,Z7347,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3692,Z7831,(R u1 Z40 1)⟩,⟨(R u1 Z814 1),Z4732,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u116 (R u100 Z1861 100) 116),Z5176,(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6757,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z316 7),(R Z3988 u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z999,Z4811,Z999,Z999⟩,⟨(R u100 Z2057 100),(R (R Z5338 u90 90) u93 93),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨Z2827,Z6978,Z2827,Z2827⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4178,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R Z1231 u86 86),(R (R Z4932 u78 78) u86 86),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2239,Z5463,Z2239,Z2239⟩,⟨(R u121 Z3056 121),Z7189,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R Z598 u92 92),(R Z4416 u93 93),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z1659,(R Z5037 u78 78),Z1659,Z1659⟩,⟨Z2406,Z5737,Z2406,Z2406⟩,⟨Z3430,Z7462,Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z88,Z3780,Z88,Z88⟩,⟨Z877,(R Z4750 u78 78),Z877,Z877⟩,⟨Z1911,(R (R Z5203 u86 86) u90 90),Z1911,Z1911⟩,⟨(R u116 Z2645 116),Z6815,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u71 Z333 71),Z4044,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1049,Z4859,Z1049,Z1049⟩,⟨(R u121 Z2112 121),(R Z5377 u90 90),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2862,Z7039,Z2862,Z2862⟩⟩,⟨⟨Z520,(R Z4240 u86 86),Z520,Z520⟩,⟨Z1379,(R (R Z4952 u78 78) u93 93),Z1379,Z1379⟩,⟨Z2269,Z5484,Z2269,Z2269⟩,⟨Z3255,Z7231,Z3255,Z3255⟩⟩,⟨⟨Z653,Z4576,Z653,Z653⟩,⟨Z1720,(R Z5066 u86 86),Z1720,Z1720⟩,⟨Z2431,Z5766,Z2431,Z2431⟩,⟨Z3503,Z7540,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3570,Z7620,(R u1 Z10 1)⟩,⟨(R u71 Z736 71),Z4624,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1779,Z5093,Z1779,Z1779⟩,⟨Z2459,Z5820,Z2459,Z2459⟩⟩,⟨⟨(R u100 Z187 100),Z3830,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z940,(R Z4776 u86 86),Z940,Z940⟩,⟨(R u7 Z1981 7),(R Z5275 u86 86),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u116 Z2701 116),Z6890,(R u116 Z2701 116),(R u116 Z2701 116)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4100 u78 78),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1143 7),Z4888,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2189,(R Z5400 u90 90),Z2189,Z2189⟩,⟨Z2914,Z7083,Z2914,Z2914⟩⟩,⟨⟨Z553,(R Z4300 u90 90),Z553,Z553⟩,⟨(R u28 Z1414 28),(R Z5004 u78 78),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨Z2295,(R Z5540 u93 93),Z2295,Z2295⟩,⟨Z3335,Z7298,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3645,Z7712,(R u65 Z28 65)⟩,⟨(R Z782 u32 32),Z4670,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R u100 Z1849 100),Z5146,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u57 Z2518 57),Z5872,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z286,Z3882,Z286,Z286⟩,⟨Z970,(R Z4797 u90 90),Z970,Z970⟩,⟨(R u71 Z2019 71),(R Z5322 u90 90),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6926,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z436,Z4150,Z436,Z436⟩,⟨Z1189,(R Z4915 u78 78),Z1189,Z1189⟩,⟨Z2223,(R Z5427 u93 93),Z2223,Z2223⟩,⟨(R u57 Z3021 57),Z7139,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z577,Z4354,Z577,Z577⟩,⟨(R u96 Z1585 96),(R Z5020 u78 78),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u62 (R u46 Z2356 46) 62),Z5713,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3386,Z7383,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3729,Z7837,(R u1 Z44 1)⟩,⟨(R u65 Z840 65),(R Z4736 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1866 100),Z5181,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2596,Z6765,Z2596,Z2596⟩⟩,⟨⟨(R u71 Z320 71),Z4012,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u116 Z1006 116),(R Z4823 u93 93),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨(R u100 Z2069 100),(R Z5365 u90 90),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z2836,Z7001,Z2836,Z2836⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R (R Z4190 u86 86) u90 90),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R u57 Z1248 57),(R (R (R Z4938 u78 78) u90 90) u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2243,Z5469,Z2243,Z2243⟩,⟨(R u121 Z3060 121),Z7199,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z605,Z4528,Z605,Z605⟩,⟨(R u1 Z1677 1),(R Z5041 u78 78),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2413,Z5750,Z2413,Z2413⟩,⟨Z3446,Z7476,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3787,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z888,(R Z4754 u93 93),Z888,Z888⟩,⟨Z1921,(R Z5211 u86 86),Z1921,Z1921⟩,⟨(R u116 Z2649 116),Z6850,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4054 u78 78) u86 86),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1073 u86 86) u93 93),Z4863,(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨(R u121 Z2121 121),(R Z5381 u90 90),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2866,Z7049,Z2866,Z2866⟩⟩,⟨⟨Z526,(R Z4252 u86 86),Z526,Z526⟩,⟨Z1386,(R Z4958 u78 78),Z1386,Z1386⟩,⟨(R u100 Z2273 100),Z5488,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7258,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u46 Z659 46),Z4588,(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R u100 Z1741 100),(R Z5073 u90 90),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2435,Z5771,Z2435,Z2435⟩,⟨Z3519,Z7556,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3591,Z7637,(R u1 Z15 1)⟩,⟨(R u71 Z745 71),Z4642,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1789 u36 36),Z5097,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2472,Z5837,Z2472,Z2472⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3854,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z945,(R Z4783 u86 86),Z945,Z945⟩,⟨(R u7 Z1990 7),(R Z5293 u86 86),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u116 (R u100 Z2706 100) 116),Z6895,(R u116 (R u100 Z2706 100) 116),(R u116 (R u100 Z2706 100) 116)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4106 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1149 7),Z4896,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2196,(R Z5405 u90 90),Z2196,Z2196⟩,⟨(R u57 Z2946 57),Z7089,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z557,(R Z4310 u90 90),Z557,Z557⟩,⟨Z1461,(R Z5008 u78 78),Z1461,Z1461⟩,⟨Z2310,(R Z5547 u93 93),Z2310,Z2310⟩,⟨Z3353,Z7314,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3661,Z7722,(R u65 Z32 65)⟩,⟨Z791,Z4686,Z791,Z791⟩,⟨(R u100 Z1853 100),Z5155,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u121 Z2544 121),Z6733,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z3903,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R u28 Z975 28),Z4803,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z2030,(R Z5326 u90 90),Z2030,Z2030⟩,⟨Z2764,Z6934,Z2764,Z2764⟩⟩,⟨⟨Z456,Z4160,Z456,Z456⟩,⟨(R Z1207 u32 32),(R Z4919 u78 78),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2230,Z5454,Z2230,Z2230⟩,⟨(R u57 Z3031 57),Z7158,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z585,Z4366,Z585,Z585⟩,⟨Z1597,(R Z5028 u78 78),Z1597,Z1597⟩,⟨(R u62 (R u46 Z2364 46) 62),Z5718,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3413,Z7392,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3753,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z849 65),(R Z4742 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1894,Z5190,Z1894,Z1894⟩,⟨Z2629,Z6793,Z2629,Z2629⟩⟩,⟨⟨(R u71 Z325 71),Z4022,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u116 Z1015 116),Z4850,(R u116 Z1015 116),(R u116 Z1015 116)⟩,⟨(R u100 Z2073 100),(R Z5369 u90 90),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z2850,Z7017,Z2850,Z2850⟩⟩,⟨⟨Z500,(R (R Z4200 u86 86) u93 93),Z500,Z500⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z4944 u78 78) u90 90),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2249,Z5474,Z2249,Z2249⟩,⟨(R u116 Z3105 116),Z7219,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z620,Z4554,Z620,Z620⟩,⟨(R u65 Z1695 65),(R Z5047 u78 78),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2422,Z5756,Z2422,Z2422⟩,⟨Z3471,Z7494,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3805,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z912 u86 86) u90 90),Z4760,(R (R Z912 u86 86) u90 90),(R (R Z912 u86 86) u90 90)⟩,⟨Z1925,(R Z5217 u86 86),Z1925,Z1925⟩,⟨Z2656,Z6869,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z341 7),(R Z4062 u78 78),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1082,Z4867,Z1082,Z1082⟩,⟨(R u121 Z2128 121),(R Z5388 u90 90),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2873,Z7056,Z2873,Z2873⟩⟩,⟨⟨Z538,(R Z4272 u90 90),Z538,Z538⟩,⟨(R Z1390 u92 92),(R Z4962 u78 78),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u100 Z2277 100),Z5493,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨Z3317,Z7266,Z3317,Z3317⟩⟩,⟨⟨Z705,Z4595,Z705,Z705⟩,⟨(R u100 Z1750 100),(R Z5079 u90 90),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2440,Z5777,Z2440,Z2440⟩,⟨Z3528,Z7582,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3609,Z7667,(R u65 Z19 65)⟩,⟨(R u71 Z751 71),Z4648,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u100 Z1796 100),(R Z5106 u93 93),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R (R Z2501 u110 110) u128 128),Z5843,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3861,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z954,(R Z4789 u90 90),Z954,Z954⟩,⟨(R u7 Z1996 7),(R Z5301 u86 86),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u116 (R u100 Z2711 100) 116),Z6900,(R u116 (R u100 Z2711 100) 116),(R u116 (R u100 Z2711 100) 116)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4116 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1165 71),(R (R Z4904 u78 78) u86 86),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2206,(R Z5412 u90 90),Z2206,Z2206⟩,⟨(R u121 Z2957 121),Z7101,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u28 Z562 28),Z4332,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5012 u78 78),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2339,(R Z5566 u93 93),Z2339,Z2339⟩,⟨Z3372,Z7326,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3670,Z7783,(R u1 Z36 1)⟩,⟨(R u96 Z803 96),Z4716,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u100 Z1857 100),Z5165,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2556,Z6744,Z2556,Z2556⟩⟩,⟨⟨(R u7 Z306 7),Z3978,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z982,Z4807,Z982,Z982⟩,⟨Z2044,(R (R Z5333 u90 90) u93 93),Z2044,Z2044⟩,⟨(R (R Z2770 u118 118) u125 125),Z6955,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z464,Z4168,Z464,Z464⟩,⟨(R u96 Z1225 96),(R (R Z4927 u78 78) u86 86),(R u96 Z1225 96),(R u96 Z1225 96)⟩,⟨Z2235,Z5459,Z2235,Z2235⟩,⟨(R u121 Z3046 121),Z7176,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z594,(R Z4404 u93 93),Z594,Z594⟩,⟨(R u96 (R u94 Z1635 94) 96),(R Z5033 u78 78),(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,⟨Z2401,Z5732,Z2401,Z2401⟩,⟨Z3424,Z7417,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3763,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u65 Z856 65),(R Z4746 u78 78),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1900,(R (R Z5198 u86 86) u90 90),Z1900,Z1900⟩,⟨(R u116 Z2640 116),Z6803,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u71 Z329 71),Z4030,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1032,Z4854,Z1032,Z1032⟩,⟨Z2083,(R Z5373 u90 90),Z2083,Z2083⟩,⟨Z2855,Z7026,Z2855,Z2855⟩⟩,⟨⟨Z515,(R Z4224 u86 86),Z515,Z515⟩,⟨(R u28 Z1349 28),(R (R Z4948 u78 78) u90 90),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2258,Z5479,Z2258,Z2258⟩,⟨(R (R Z3232 u61 61) u64 64),Z7223,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),Z4564,(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨(R u65 Z1703 65),(R Z5056 u78 78),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2427,Z5760,Z2427,Z2427⟩,⟨Z3491,Z7509,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z162,Z3822,Z162,Z162⟩,⟨(R (R Z916 u86 86) u90 90),Z4764,(R (R Z916 u86 86) u90 90),(R (R Z916 u86 86) u90 90)⟩,⟨Z1937,(R Z5258 u86 86),Z1937,Z1937⟩,⟨Z2665,Z6875,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z361 71),(R Z4082 u78 78),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z4871,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u46 Z2143 46),(R Z5392 u90 90),(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨Z2877,Z7068,Z2877,Z2877⟩⟩,⟨⟨Z545,(R Z4282 u90 90),Z545,Z545⟩,⟨(R u28 Z1397 28),(R (R Z4969 u78 78) u93 93),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2281,Z5498,Z2281,Z2281⟩,⟨Z3321,Z7278,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z714 7),Z4602,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u100 Z1754 100),(R Z5083 u90 90),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2446,Z5795,Z2446,Z2446⟩,⟨Z3546,Z7599,Z3546,Z3546⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3564,Z7615,(R u1 Z5 1)⟩,⟨(R u7 Z723 7),Z4619,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1765,(R Z5088 u93 93),Z1765,Z1765⟩,⟨Z2454,Z5809,Z2454,Z2454⟩⟩,⟨⟨(R u100 Z182 100),Z3827,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z932,(R Z4769 u86 86),Z932,Z932⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z5269 u86 86),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u116 (R u100 Z2698 100) 116),Z6887,(R u116 (R u100 Z2698 100) 116),(R u116 (R u100 Z2698 100) 116)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4093 u78 78),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1137 7),Z4882,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z5397 u90 90),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7076,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z550,(R Z4292 u90 90),Z550,Z550⟩,⟨(R u28 Z1408 28),(R (R Z4977 u78 78) u93 93),(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨(R u100 Z2286 100),Z5504,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨Z3327,Z7293,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3635,Z7682,(R u65 Z25 65)⟩,⟨Z776,Z4662,Z776,Z776⟩,⟨(R u100 Z1846 100),Z5141,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2507,Z5868,Z2507,Z2507⟩⟩,⟨⟨Z268,Z3875,Z268,Z268⟩,⟨Z967,(R Z4794 u90 90),Z967,Z967⟩,⟨(R u71 Z2013 71),(R Z5319 u90 90),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2738,Z6919,Z2738,Z2738⟩⟩,⟨⟨(R u65 Z428 65),Z4130,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1174 71),(R Z4911 u78 78),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2219,(R Z5417 u90 90),Z2219,Z2219⟩,⟨Z3018,Z7117,Z3018,Z3018⟩⟩,⟨⟨Z573,Z4342,Z573,Z573⟩,⟨(R Z1578 u32 32),(R Z5017 u78 78),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R Z2347 u125 125),Z5710,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3382,Z7364,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3696,Z7833,(R u1 Z41 1)⟩,⟨(R u1 Z817 1),(R Z4733 u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1862 100),Z5177,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6758,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z317 7),Z3990,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u116 Z1000 116),Z4812,(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨Z2058,(R (R Z5339 u90 90) u93 93),Z2058,Z2058⟩,⟨Z2830,Z6986,Z2830,Z2830⟩⟩,⟨⟨(R Z488 u78 78),Z4182,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1235,(R (R Z4935 u78 78) u86 86),Z1235,Z1235⟩,⟨Z2240,Z5464,Z2240,Z2240⟩,⟨(R u121 Z3057 121),Z7193,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z599,(R Z4418 u93 93),Z599,Z599⟩,⟨(R u1 Z1663 1),(R Z5038 u78 78),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2407,Z5741,Z2407,Z2407⟩,⟨Z3441,Z7468,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3783,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z879,(R Z4751 u86 86),Z879,Z879⟩,⟨Z1914,(R (R Z5205 u86 86) u90 90),Z1914,Z1914⟩,⟨(R u116 Z2646 116),Z6823,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨Z334,Z4046,Z334,Z334⟩,⟨Z1062,Z4860,Z1062,Z1062⟩,⟨(R u121 Z2115 121),(R Z5378 u90 90),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2863,Z7040,Z2863,Z2863⟩⟩,⟨⟨Z522,(R Z4244 u86 86),Z522,Z522⟩,⟨Z1381,(R Z4955 u78 78),Z1381,Z1381⟩,⟨(R u100 Z2270 100),Z5485,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3256,Z7232,Z3256,Z3256⟩⟩,⟨⟨Z654,Z4582,Z654,Z654⟩,⟨Z1729,(R Z5068 u86 86),Z1729,Z1729⟩,⟨Z2432,Z5768,Z2432,Z2432⟩,⟨Z3505,Z7552,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3581,Z7622,(R u1 Z12 1)⟩,⟨(R u71 Z739 71),Z4631,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1782,Z5094,Z1782,Z1782⟩,⟨Z2461,Z5821,Z2461,Z2461⟩⟩,⟨⟨Z188,Z3833,Z188,Z188⟩,⟨Z941,(R Z4777 u86 86),Z941,Z941⟩,⟨(R u7 Z1984 7),(R Z5278 u86 86),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u116 (R u100 Z2702 100) 116),Z6892,(R u116 (R u100 Z2702 100) 116),(R u116 (R u100 Z2702 100) 116)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4102 u78 78),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1145 7),Z4892,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2190,(R Z5401 u90 90),Z2190,Z2190⟩,⟨(R u116 Z2923 116),Z7084,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u28 Z554 28),(R Z4302 u90 90),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R (R u28 Z1415 28) u32 32),(R Z5005 u78 78),(R (R u28 Z1415 28) u32 32),(R (R u28 Z1415 28) u32 32)⟩,⟨(R u46 Z2299 46),(R Z5542 u93 93),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3341,Z7301,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3647,Z7718,(R u65 Z29 65)⟩,⟨(R Z783 u32 32),Z4672,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u116 (R u100 Z1850 100) 116),Z5149,(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨(R u57 Z2521 57),Z6713,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z3883,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z971,(R Z4798 u90 90),Z971,Z971⟩,⟨(R u71 Z2021 71),(R Z5323 u90 90),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2757,Z6929,Z2757,Z2757⟩⟩,⟨⟨Z440,Z4152,Z440,Z440⟩,⟨Z1195,(R Z4916 u78 78),Z1195,Z1195⟩,⟨Z2224,(R Z5428 u93 93),Z2224,Z2224⟩,⟨(R u57 Z3022 57),Z7146,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z579,Z4356,Z579,Z579⟩,⟨(R u96 Z1586 96),(R Z5021 u78 78),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z5714,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3388,Z7384,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3732,Z7847,(R u1 Z45 1)⟩,⟨(R u65 Z843 65),(R (R Z4737 u78 78) u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1871,Z5185,Z1871,Z1871⟩,⟨(R u116 Z2602 116),Z6773,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u71 Z321 71),Z4014,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1008,(R Z4824 u93 93),Z1008,Z1008⟩,⟨Z2070,(R Z5366 u90 90),Z2070,Z2070⟩,⟨Z2839,Z7003,Z2839,Z2839⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R Z4193 u86 86),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨(R u121 Z1276 121),(R (R Z4941 u78 78) u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2245,Z5471,Z2245,Z2245⟩,⟨Z3069,Z7202,Z3069,Z3069⟩⟩,⟨⟨Z609,Z4535,Z609,Z609⟩,⟨(R u65 Z1689 65),(R Z5042 u78 78),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2415,Z5752,Z2415,Z2415⟩,⟨Z3447,Z7478,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3789,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z894,Z4757,Z894,Z894⟩,⟨Z1922,(R Z5212 u86 86),Z1922,Z1922⟩,⟨Z2651,Z6857,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4056 u78 78) u86 86),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1074 u86 86) u93 93),Z4864,(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨(R u121 Z2123 121),(R Z5383 u90 90),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2868,Z7050,Z2868,Z2868⟩⟩,⟨⟨Z529,(R Z4254 u90 90),Z529,Z529⟩,⟨Z1387,(R Z4959 u78 78),Z1387,Z1387⟩,⟨Z2274,Z5489,Z2274,Z2274⟩,⟨(R (R Z3260 u125 125) u128 128),Z7259,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z663,Z4590,Z663,Z663⟩,⟨Z1743,(R (R Z5074 u90 90) u93 93),Z1743,Z1743⟩,⟨Z2437,Z5772,Z2437,Z2437⟩,⟨Z3521,Z7567,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3594,Z7639,(R u1 Z16 1)⟩,⟨(R u71 Z746 71),Z4644,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1790 u36 36),Z5099,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2485,Z5838,Z2485,Z2485⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3858,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z947,(R Z4784 u90 90),Z947,Z947⟩,⟨(R u7 Z1992 7),(R Z5296 u86 86),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u116 Z2707 116),Z6896,(R u116 Z2707 116),(R u116 Z2707 116)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4108 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1158 71),Z4899,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2198,(R Z5406 u90 90),Z2198,Z2198⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7090,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u28 Z558 28),(R Z4316 u93 93),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1464,(R Z5009 u78 78),Z1464,Z1464⟩,⟨Z2332,(R Z5549 u93 93),Z2332,Z2332⟩,⟨Z3355,Z7317,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3663,Z7770,(R u65 Z33 65)⟩,⟨(R u96 Z794 96),Z4688,(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R u116 (R u100 Z1854 100) 116),Z5156,(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R u121 Z2548 121),Z6734,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z302 7),Z3947,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z976,Z4804,Z976,Z976⟩,⟨Z2032,(R (R Z5329 u90 90) u93 93),Z2032,Z2032⟩,⟨(R (R Z2766 u118 118) u125 125),Z6937,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z459,Z4162,Z459,Z459⟩,⟨(R u96 Z1213 96),(R (R (R Z4921 u78 78) u86 86) u90 90),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2232,Z5456,Z2232,Z2232⟩,⟨(R u57 Z3033 57),Z7167,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z587,Z4368,Z587,Z587⟩,⟨Z1598,(R Z5029 u78 78),Z1598,Z1598⟩,⟨(R u62 (R u46 Z2365 46) 62),Z5725,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3415,Z7405,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3754,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z851 65),(R Z4743 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1897,Z5192,Z1897,Z1897⟩,⟨Z2632,Z6795,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z326 71),Z4024,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1017 u92 92),Z4851,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u100 Z2074 100),(R Z5370 u90 90),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z2851,Z7022,Z2851,Z2851⟩⟩,⟨⟨Z503,(R Z4212 u86 86),Z503,Z503⟩,⟨Z1341,(R (R Z4945 u78 78) u90 90),Z1341,Z1341⟩,⟨Z2252,Z5475,Z2252,Z2252⟩,⟨(R (R (R Z3120 u92 92) u122 122) u128 128),Z7220,(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩⟩,⟨⟨Z621,Z4556,Z621,Z621⟩,⟨(R u65 Z1698 65),(R Z5049 u78 78),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2423,Z5757,Z2423,Z2423⟩,⟨Z3472,Z7495,Z3472,Z3472⟩⟩⟩,⟨⟨⟨Z141,Z3806,Z141,Z141⟩,⟨(R Z913 u86 86),Z4761,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u46 Z1926 46),(R Z5218 u86 86),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨Z2657,Z6870,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z342 7),(R Z4064 u78 78),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1088,Z4868,Z1088,Z1088⟩,⟨Z2131,(R Z5389 u90 90),Z2131,Z2131⟩,⟨Z2874,Z7059,Z2874,Z2874⟩⟩,⟨⟨Z540,(R Z4274 u90 90),Z540,Z540⟩,⟨(R Z1391 u92 92),(R Z4964 u78 78),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2278,Z5494,Z2278,Z2278⟩,⟨Z3318,Z7272,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z707 7),Z4596,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u100 Z1751 100),(R Z5080 u90 90),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2441,Z5779,Z2441,Z2441⟩,⟨Z3530,Z7584,Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3610,Z7673,(R u65 Z20 65)⟩,⟨Z758,Z4650,Z758,Z758⟩,⟨(R u100 Z1797 100),(R Z5108 u93 93),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R (R Z2503 u110 110) u128 128),Z5845,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3862,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z958,(R Z4790 u90 90),Z958,Z958⟩,⟨(R u7 Z1997 7),(R (R Z5313 u90 90) u93 93),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u116 (R u100 Z2712 100) 116),Z6901,(R u116 (R u100 Z2712 100) 116),(R u116 (R u100 Z2712 100) 116)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4118 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1167 71),(R (R Z4905 u78 78) u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2207,(R Z5413 u90 90),Z2207,Z2207⟩,⟨(R u121 Z2961 121),Z7107,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u28 Z563 28),Z4334,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1553,(R Z5013 u78 78),Z1553,Z1553⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z5570 u93 93),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3373,Z7329,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3689,Z7784,(R u1 Z37 1)⟩,⟨(R u96 Z804 96),Z4720,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u116 (R u100 Z1858 100) 116),Z5170,(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨Z2560,Z6747,Z2560,Z2560⟩⟩,⟨⟨(R u7 Z309 7),Z3980,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u28 Z984 28),Z4808,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R Z2052 u36 36),(R (R Z5335 u90 90) u93 93),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R Z2771 u125 125),Z6965,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z465,Z4170,Z465,Z465⟩,⟨(R u96 Z1226 96),(R (R Z4929 u78 78) u86 86),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2236,Z5460,Z2236,Z2236⟩,⟨(R u121 Z3047 121),Z7179,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z595 u92 92),(R Z4408 u93 93),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u96 Z1640 96),(R Z5034 u78 78),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2402,Z5733,Z2402,Z2402⟩,⟨Z3425,Z7428,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3775,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z859,(R Z4747 u78 78),Z859,Z859⟩,⟨Z1902,(R (R Z5200 u86 86) u90 90),Z1902,Z1902⟩,⟨(R u116 Z2642 116),Z6807,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u71 Z330 71),Z4036,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1044,Z4856,Z1044,Z1044⟩,⟨(R u57 Z2086 57),(R Z5374 u90 90),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2856,Z7031,Z2856,Z2856⟩⟩,⟨⟨Z517,(R Z4228 u86 86),Z517,Z517⟩,⟨Z1355,(R (R Z4949 u78 78) u90 90),Z1355,Z1355⟩,⟨Z2261,Z5481,Z2261,Z2261⟩,⟨(R (R Z3233 u61 61) u64 64),Z7224,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R Z647 u78 78),Z4568,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u65 Z1704 65),(R (R Z5057 u86 86) u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2428,Z5761,Z2428,Z2428⟩,⟨Z3498,Z7516,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3823,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z917,Z4765,Z917,Z917⟩,⟨Z1951,(R Z5260 u86 86),Z1951,Z1951⟩,⟨(R u116 Z2693 116),Z6878,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4084 u78 78),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1102 u30 30) u54 54),Z4874,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2151,(R Z5393 u90 90),Z2151,Z2151⟩,⟨Z2878,Z7069,Z2878,Z2878⟩⟩,⟨⟨Z546,(R Z4284 u90 90),Z546,Z546⟩,⟨(R u28 Z1398 28),(R (R Z4971 u78 78) u93 93),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u100 Z2282 100),Z5499,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3322,Z7280,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z716 7),Z4608,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1755,(R Z5084 u90 90),Z1755,Z1755⟩,⟨Z2449,Z5798,Z2449,Z2449⟩,⟨Z3547,Z7601,Z3547,Z3547⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3566,Z7618,(R u1 Z6 1)⟩,⟨(R u7 Z725 7),Z4620,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1776,Z5091,Z1776,Z1776⟩,⟨(R u46 Z2455 46),Z5817,(R u46 Z2455 46),(R u46 Z2455 46)⟩⟩,⟨⟨Z184,Z3828,Z184,Z184⟩,⟨Z935,(R Z4773 u86 86),Z935,Z935⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z5270 u86 86),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u116 Z2699 116),Z6888,(R u116 Z2699 116),(R u116 Z2699 116)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4095 u78 78),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1139 7),Z4883,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z5398 u90 90),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R u116 Z2910 116),Z7081,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨Z551,(R Z4294 u90 90),Z551,Z551⟩,⟨(R u28 Z1409 28),(R Z5002 u78 78),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2287,Z5505,Z2287,Z2287⟩,⟨Z3328,Z7294,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3642,Z7699,(R u65 Z26 65)⟩,⟨(R Z779 u32 32),Z4666,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u116 (R u100 Z1847 100) 116),Z5142,(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨(R u57 Z2509 57),Z5869,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z269,Z3880,Z269,Z269⟩,⟨Z968,(R Z4795 u90 90),Z968,Z968⟩,⟨(R u71 Z2016 71),(R Z5320 u90 90),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6920,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4136 u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1175 71),(R Z4913 u78 78),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2220,(R Z5420 u93 93),Z2220,Z2220⟩,⟨(R u57 Z3019 57),Z7122,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z574,Z4344,Z574,Z574⟩,⟨Z1579,(R Z5018 u78 78),Z1579,Z1579⟩,⟨(R u62 (R u46 Z2351 46) 62),Z5711,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3384,Z7371,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3716,Z7834,(R u1 Z42 1)⟩,⟨(R u1 Z823 1),(R (R Z4734 u78 78) u86 86),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u116 (R u100 Z1863 100) 116),Z5178,(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨(R u116 Z2589 116),Z6760,(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨(R u71 Z318 71),Z3992,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1002,(R Z4820 u93 93),Z1002,Z1002⟩,⟨(R u100 Z2061 100),(R Z5363 u90 90),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z2831,Z6987,Z2831,Z2831⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),Z4184,(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨(R u57 Z1239 57),(R (R Z4936 u78 78) u86 86),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2241,Z5466,Z2241,Z2241⟩,⟨(R u121 Z3058 121),Z7195,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z600,Z4516,Z600,Z600⟩,⟨(R u1 Z1666 1),(R Z5039 u78 78),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2408,Z5745,Z2408,Z2408⟩,⟨Z3443,Z7474,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3784,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z882,(R Z4752 u90 90),Z882,Z882⟩,⟨Z1919,(R (R Z5206 u86 86) u90 90),Z1919,Z1919⟩,⟨(R u116 Z2647 116),Z6833,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4049 u78 78),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1070 u86 86) u93 93),Z4861,(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R u121 Z2117 121),(R Z5379 u90 90),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2864,Z7046,Z2864,Z2864⟩⟩,⟨⟨Z523,(R Z4246 u86 86),Z523,Z523⟩,⟨Z1384,(R Z4956 u78 78),Z1384,Z1384⟩,⟨Z2271,Z5486,Z2271,Z2271⟩,⟨Z3257,Z7241,Z3257,Z3257⟩⟩,⟨⟨(R u46 Z656 46),Z4584,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R Z1734 u36 36),(R Z5069 u86 86),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2433,Z5769,Z2433,Z2433⟩,⟨Z3506,Z7553,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3585,Z7627,(R u1 Z13 1)⟩,⟨(R u71 Z740 71),Z4636,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1787 u36 36),Z5095,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2463,Z5822,Z2463,Z2463⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3835,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z942,(R Z4778 u86 86),Z942,Z942⟩,⟨(R u7 Z1986 7),(R Z5285 u86 86),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u116 (R u100 Z2704 100) 116),Z6893,(R u116 (R u100 Z2704 100) 116),(R u116 (R u100 Z2704 100) 116)⟩⟩,⟨⟨Z386,(R Z4103 u78 78),Z386,Z386⟩,⟨(R u7 Z1146 7),Z4894,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2191,(R Z5402 u90 90),Z2191,Z2191⟩,⟨(R (R Z2928 u118 118) u128 128),Z7086,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨Z555,(R Z4306 u90 90),Z555,Z555⟩,⟨(R (R u28 Z1419 28) u32 32),(R Z5006 u78 78),(R (R u28 Z1419 28) u32 32),(R (R u28 Z1419 28) u32 32)⟩,⟨(R u46 Z2304 46),(R Z5544 u93 93),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3351,Z7307,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3649,Z7719,(R u65 Z30 65)⟩,⟨(R Z784 u32 32),Z4676,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u100 Z1851 100),Z5150,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u121 Z2535 121),Z6725,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R Z295 u78 78),Z3884,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u28 Z972 28),(R Z4799 u93 93),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u71 Z2022 71),(R Z5324 u90 90),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2758,Z6932,Z2758,Z2758⟩⟩,⟨⟨Z452,Z4154,Z452,Z452⟩,⟨(R Z1203 u32 32),(R Z4917 u78 78),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2226,(R Z5429 u93 93),Z2226,Z2226⟩,⟨(R u57 Z3029 57),Z7147,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z581,Z4362,Z581,Z581⟩,⟨(R u96 Z1588 96),(R Z5022 u78 78),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u62 (R u46 Z2360 46) 62),Z5715,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3390,Z7385,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3750,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z845 65),(R Z4740 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1879,Z5186,Z1879,Z1879⟩,⟨(R (R Z2611 u118 118) u122 122),Z6787,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z322 71),Z4016,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u116 Z1009 116),(R Z4825 u93 93),(R u116 Z1009 116),(R u116 Z1009 116)⟩,⟨Z2071,(R Z5367 u90 90),Z2071,Z2071⟩,⟨Z2842,Z7010,Z2842,Z2842⟩⟩,⟨⟨Z493,(R Z4195 u86 86),Z493,Z493⟩,⟨(R u121 Z1277 121),(R (R Z4942 u78 78) u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2246,Z5472,Z2246,Z2246⟩,⟨Z3071,Z7208,Z3071,Z3071⟩⟩,⟨⟨Z611,Z4544,Z611,Z611⟩,⟨(R u65 Z1692 65),(R Z5043 u78 78),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2418,Z5753,Z2418,Z2418⟩,⟨Z3469,Z7490,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3801,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z906,Z4758,Z906,Z906⟩,⟨Z1923,(R Z5215 u86 86),Z1923,Z1923⟩,⟨Z2652,Z6863,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4058 u78 78) u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1077,Z4865,Z1077,Z1077⟩,⟨(R u121 Z2125 121),(R Z5384 u90 90),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2869,Z7054,Z2869,Z2869⟩⟩,⟨⟨Z531,(R (R Z4258 u90 90) u93 93),Z531,Z531⟩,⟨(R Z1388 u92 92),(R Z4960 u78 78),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2275,Z5491,Z2275,Z2275⟩,⟨(R (R Z3261 u125 125) u128 128),Z7262,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u46 Z667 46),Z4592,(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1746,(R Z5077 u90 90),Z1746,Z1746⟩,⟨Z2438,Z5773,Z2438,Z2438⟩,⟨Z3522,Z7569,Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3606,Z7654,(R u1 Z17 1)⟩,⟨(R u71 Z748 71),Z4645,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1791,Z5100,Z1791,Z1791⟩,⟨Z2487,Z5839,Z2487,Z2487⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3859,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z948,(R (R Z4785 u90 90) u93 93),Z948,Z948⟩,⟨(R u7 Z1993 7),(R Z5297 u86 86),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u116 (R u100 Z2708 100) 116),Z6897,(R u116 (R u100 Z2708 100) 116),(R u116 (R u100 Z2708 100) 116)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4112 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1161 71),Z4901,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2200,(R Z5408 u90 90),Z2200,Z2200⟩,⟨(R u121 Z2955 121),Z7091,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u28 Z560 28),Z4328,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5010 u78 78),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2334,(R Z5552 u93 93),Z2334,Z2334⟩,⟨Z3357,Z7320,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3665,Z7776,(R u65 Z34 65)⟩,⟨(R u96 Z801 96),Z4692,(R u96 Z801 96),(R u96 Z801 96)⟩,⟨(R u100 Z1855 100),Z5158,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u121 Z2550 121),Z6735,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 Z304 7),(R Z3974 u78 78),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u28 Z978 28),Z4805,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z2033,(R (R Z5330 u90 90) u93 93),Z2033,Z2033⟩,⟨(R (R Z2767 u118 118) u125 125),Z6940,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z461,Z4164,Z461,Z461⟩,⟨Z1215,(R (R Z4922 u78 78) u86 86),Z1215,Z1215⟩,⟨Z2233,Z5457,Z2233,Z2233⟩,⟨(R u57 Z3034 57),Z7173,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z590,(R Z4394 u93 93),Z590,Z590⟩,⟨(R Z1605 u93 93),(R Z5030 u78 78),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u62 (R u46 Z2367 46) 62),Z5726,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3417,Z7408,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3756,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u65 Z853 65),(R Z4744 u78 78),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1898,(R (R Z5193 u86 86) u90 90),Z1898,Z1898⟩,⟨(R Z2634 u52 52),Z6797,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u71 Z327 71),Z4026,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1023,Z4852,Z1023,Z1023⟩,⟨(R u100 Z2075 100),(R Z5371 u90 90),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨Z2853,Z7023,Z2853,Z2853⟩⟩,⟨⟨Z506,(R Z4216 u86 86),Z506,Z506⟩,⟨(R u28 Z1346 28),(R (R Z4946 u78 78) u90 90),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2254,Z5476,Z2254,Z2254⟩,⟨Z3211,Z7221,Z3211,Z3211⟩⟩,⟨⟨Z625,Z4560,Z625,Z625⟩,⟨(R u65 Z1700 65),(R Z5052 u78 78),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2425,Z5758,Z2425,Z2425⟩,⟨Z3473,Z7506,Z3473,Z3473⟩⟩⟩,⟨⟨⟨Z155,Z3818,Z155,Z155⟩,⟨(R Z914 u90 90),Z4762,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1928,(R Z5219 u86 86),Z1928,Z1928⟩,⟨Z2658,Z6871,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4066 u78 78) u93 93),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z4869,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2136,(R Z5390 u90 90),Z2136,Z2136⟩,⟨Z2875,Z7062,Z2875,Z2875⟩⟩,⟨⟨Z541,(R Z4276 u90 90),Z541,Z541⟩,⟨(R Z1392 u92 92),(R Z4965 u78 78),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u100 Z2279 100),Z5496,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3319,Z7275,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z710 7),Z4598,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u100 Z1752 100),(R Z5081 u90 90),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2443,Z5781,Z2443,Z2443⟩,⟨Z3534,Z7587,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3611,Z7674,(R u65 Z21 65)⟩,⟨Z762,Z4652,Z762,Z762⟩,⟨(R u100 Z1799 100),(R Z5113 u93 93),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R (R Z2504 u110 110) u128 128),Z5848,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩⟩,⟨⟨Z247,Z3864,Z247,Z247⟩,⟨Z961,(R Z4791 u90 90),Z961,Z961⟩,⟨(R u71 Z2007 71),(R Z5316 u90 90),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u116 Z2714 116),Z6905,(R u116 Z2714 116),(R u116 Z2714 116)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4120 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1169 71),(R Z4906 u78 78),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2212,(R Z5414 u90 90),Z2212,Z2212⟩,⟨(R u121 Z2962 121),Z7112,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z564,Z4336,Z564,Z564⟩,⟨Z1566,(R Z5014 u78 78),Z1566,Z1566⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z5576 u93 93),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3375,Z7334,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3690,Z7786,(R u1 Z38 1)⟩,⟨(R Z806 u78 78),Z4722,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u100 Z1859 100),Z5172,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6749,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z314 7),(R Z3984 u86 86),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u28 Z987 28),Z4809,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R Z2053 u36 36),(R (R Z5336 u90 90) u93 93),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2825,Z6973,Z2825,Z2825⟩⟩,⟨⟨Z470,Z4172,Z470,Z470⟩,⟨Z1227,(R (R Z4930 u78 78) u86 86),Z1227,Z1227⟩,⟨Z2237,Z5461,Z2237,Z2237⟩,⟨(R u121 Z3048 121),Z7182,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z596 u92 92),(R Z4412 u93 93),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u96 (R u94 Z1646 94) 96),(R Z5035 u78 78),(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,⟨Z2403,Z5735,Z2403,Z2403⟩,⟨Z3427,Z7438,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3776,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z864,(R Z4748 u78 78),Z864,Z864⟩,⟨Z1903,(R (R Z5201 u86 86) u90 90),Z1903,Z1903⟩,⟨(R u116 Z2643 116),Z6812,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R u71 Z331 71),Z4038,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1046,Z4857,Z1046,Z1046⟩,⟨(R u57 Z2091 57),(R Z5375 u90 90),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2859,Z7037,Z2859,Z2859⟩⟩,⟨⟨Z518,(R Z4230 u86 86),Z518,Z518⟩,⟨Z1358,(R (R Z4950 u78 78) u90 90),Z1358,Z1358⟩,⟨(R Z2264 u36 36),Z5482,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7226,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),Z4570,(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1712,(R Z5058 u86 86),Z1712,Z1712⟩,⟨Z2429,Z5763,Z2429,Z2429⟩,⟨Z3500,Z7518,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3824,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z921,Z4766,Z921,Z921⟩,⟨Z1963,(R Z5261 u86 86),Z1963,Z1963⟩,⟨(R u116 (R u100 Z2695 100) 116),Z6884,(R u116 (R u100 Z2695 100) 116),(R u116 (R u100 Z2695 100) 116)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4086 u78 78),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1129,Z4875,Z1129,Z1129⟩,⟨(R u46 Z2154 46),(R Z5394 u90 90),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z2888,Z7070,Z2888,Z2888⟩⟩,⟨⟨Z547,(R Z4286 u90 90),Z547,Z547⟩,⟨(R u28 Z1402 28),(R (R Z4972 u78 78) u93 93),(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨(R u100 Z2283 100),Z5500,(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨Z3323,Z7284,Z3323,Z3323⟩⟩,⟨⟨(R u7 Z719 7),Z4610,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1756,(R Z5085 u90 90),Z1756,Z1756⟩,⟨Z2451,Z5799,Z2451,Z2451⟩,⟨Z3548,Z7602,Z3548,Z3548⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3568,Z7619,(R u1 Z7 1)⟩,⟨(R u71 Z733 71),Z4622,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1777,Z5092,Z1777,Z1777⟩,⟨(R u46 Z2456 46),Z5818,(R u46 Z2456 46),(R u46 Z2456 46)⟩⟩,⟨⟨(R u100 Z185 100),Z3829,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z938,(R Z4774 u86 86),Z938,Z938⟩,⟨Z1977,(R Z5272 u86 86),Z1977,Z1977⟩,⟨(R u116 (R u100 Z2700 100) 116),Z6889,(R u116 (R u100 Z2700 100) 116),(R u116 (R u100 Z2700 100) 116)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4096 u78 78),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1141 7),Z4887,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2188 u110 110) u122 122),(R Z5399 u90 90),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨(R u116 Z2911 116),Z7082,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u28 Z552 28),(R Z4298 u90 90),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u28 Z1410 28),(R Z5003 u78 78),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R u100 Z2288 100),(R Z5535 u93 93),(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨Z3333,Z7295,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3644,Z7706,(R u65 Z27 65)⟩,⟨Z780,Z4668,Z780,Z780⟩,⟨(R u100 Z1848 100),Z5143,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u57 Z2512 57),Z5871,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z270,Z3881,Z270,Z270⟩,⟨Z969,(R Z4796 u90 90),Z969,Z969⟩,⟨(R u71 Z2018 71),(R Z5321 u90 90),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6923,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z431 65),Z4146,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1182,(R Z4914 u78 78),Z1182,Z1182⟩,⟨Z2222,(R Z5424 u93 93),Z2222,Z2222⟩,⟨(R u57 Z3020 57),Z7124,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z576,Z4350,Z576,Z576⟩,⟨(R u96 Z1584 96),(R Z5019 u78 78),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z5712,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3385,Z7377,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3722,Z7836,(R u1 Z43 1)⟩,⟨(R u1 Z828 1),(R (R Z4735 u78 78) u90 90),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u116 (R u100 Z1864 100) 116),Z5179,(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨(R u116 Z2590 116),Z6761,(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨(R u71 Z319 71),Z4010,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u116 Z1003 116),(R Z4821 u93 93),(R u116 Z1003 116),(R u116 Z1003 116)⟩,⟨(R u100 Z2067 100),(R Z5364 u90 90),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z2834,Z6988,Z2834,Z2834⟩⟩,⟨⟨(R Z490 u90 90),Z4186,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R u57 Z1242 57),(R (R Z4937 u78 78) u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2242,Z5467,Z2242,Z2242⟩,⟨(R u121 Z3059 121),Z7196,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z602,Z4524,Z602,Z602⟩,⟨(R u1 Z1672 1),(R Z5040 u78 78),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2412,Z5748,Z2412,Z2412⟩,⟨Z3445,Z7475,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3786,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z885,Z4753,Z885,Z885⟩,⟨Z1920,(R (R Z5207 u86 86) u90 90),Z1920,Z1920⟩,⟨(R u116 Z2648 116),Z6835,(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4052 u78 78),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1072 u86 86),Z4862,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u121 Z2119 121),(R Z5380 u90 90),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2865,Z7047,Z2865,Z2865⟩⟩,⟨⟨Z525,(R Z4248 u86 86),Z525,Z525⟩,⟨Z1385,(R Z4957 u78 78),Z1385,Z1385⟩,⟨Z2272,Z5487,Z2272,Z2272⟩,⟨(R (R Z3258 u125 125) u128 128),Z7242,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z657,Z4586,Z657,Z657⟩,⟨(R u100 Z1740 100),(R Z5071 u86 86),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2434,Z5770,Z2434,Z2434⟩,⟨Z3517,Z7554,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3589,Z7631,(R u1 Z14 1)⟩,⟨(R u71 Z742 71),Z4640,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1788 u36 36),Z5096,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u46 Z2465 46),Z5826,(R u46 Z2465 46),(R u46 Z2465 46)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3839,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z943,(R Z4782 u86 86),Z943,Z943⟩,⟨(R u7 Z1987 7),(R Z5292 u86 86),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u116 Z2705 116),Z6894,(R u116 Z2705 116),(R u116 Z2705 116)⟩⟩,⟨⟨Z387,(R Z4105 u78 78),Z387,Z387⟩,⟨(R u7 Z1148 7),Z4895,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2194,(R Z5404 u90 90),Z2194,Z2194⟩,⟨(R u57 Z2939 57),Z7088,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u28 Z556 28),(R Z4308 u90 90),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1458,(R Z5007 u78 78),Z1458,Z1458⟩,⟨Z2306,(R Z5546 u93 93),Z2306,Z2306⟩,⟨Z3352,Z7309,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3651,Z7720,(R u65 Z31 65)⟩,⟨(R u96 Z790 96),Z4680,(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u116 (R u100 Z1852 100) 116),Z5151,(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨(R u121 Z2538 121),Z6731,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z3885,(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨Z973,Z4802,Z973,Z973⟩,⟨(R u71 Z2023 71),(R Z5325 u90 90),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2761,Z6933,Z2761,Z2761⟩⟩,⟨⟨Z453,Z4156,Z453,Z453⟩,⟨Z1205,(R Z4918 u78 78),Z1205,Z1205⟩,⟨Z2228,(R Z5430 u93 93),Z2228,Z2228⟩,⟨(R u57 Z3030 57),Z7155,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z583,Z4364,Z583,Z583⟩,⟨(R u96 Z1589 96),(R Z5024 u78 78),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z5716,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3412,Z7387,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3752,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z847 65),(R Z4741 u78 78),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1893,Z5188,Z1893,Z1893⟩,⟨Z2613,Z6790,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z324 71),Z4020,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u116 Z1012 116),Z4849,(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨Z2072,(R Z5368 u90 90),Z2072,Z2072⟩,⟨Z2848,Z7016,Z2848,Z2848⟩⟩,⟨⟨Z499,(R Z4196 u86 86),Z499,Z499⟩,⟨(R u28 Z1302 28),(R (R Z4943 u78 78) u90 90),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2248,Z5473,Z2248,Z2248⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7209,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z615,Z4548,Z615,Z615⟩,⟨(R u65 Z1694 65),(R Z5045 u78 78),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2420,Z5754,Z2420,Z2420⟩,⟨Z3470,Z7492,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3803,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z911 u86 86) u90 90),Z4759,(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨Z1924,(R Z5216 u86 86),Z1924,Z1924⟩,⟨Z2655,Z6866,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4060 u78 78) u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1079,Z4866,Z1079,Z1079⟩,⟨(R u121 Z2126 121),(R Z5386 u90 90),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2872,Z7055,Z2872,Z2872⟩⟩,⟨⟨Z535,(R (R Z4260 u90 90) u93 93),Z535,Z535⟩,⟨(R Z1389 u92 92),(R Z4961 u78 78),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u100 Z2276 100),Z5492,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R Z3263 u125 125),Z7264,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u46 Z670 46),Z4594,(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R u100 Z1749 100),(R Z5078 u90 90),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2439,Z5774,Z2439,Z2439⟩,⟨Z3524,Z7572,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3608,Z7661,(R u1 Z18 1)⟩,⟨(R u71 Z749 71),Z4646,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 Z1793 100),Z5101,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2489,Z5841,Z2489,Z2489⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3860,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z952,(R Z4788 u90 90),Z952,Z952⟩,⟨(R u7 Z1995 7),(R Z5298 u86 86),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u116 (R u100 Z2709 100) 116),Z6898,(R u116 (R u100 Z2709 100) 116),(R u116 (R u100 Z2709 100) 116)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4114 u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1163 71),Z4903,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2204,(R Z5410 u90 90),Z2204,Z2204⟩,⟨(R u121 Z2956 121),Z7092,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z561,Z4330,Z561,Z561⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5011 u78 78),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2336,(R Z5559 u93 93),Z2336,Z2336⟩,⟨Z3359,Z7323,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z35,Z3666,Z7782,Z35⟩,⟨Z802,Z4702,Z802,Z802⟩,⟨(R u116 (R u100 Z1856 100) 116),Z5163,(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨(R u121 Z2551 121),Z6742,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 Z305 7),(R Z3976 u78 78),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u28 Z981 28),Z4806,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z2038,(R (R Z5332 u90 90) u93 93),Z2038,Z2038⟩,⟨(R (R Z2769 u118 118) u125 125),Z6953,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z462,Z4166,Z462,Z462⟩,⟨(R u96 Z1217 96),(R (R Z4926 u78 78) u86 86),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2234,Z5458,Z2234,Z2234⟩,⟨(R u121 Z3045 121),Z7174,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R Z593 u92 92),(R Z4400 u93 93),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u96 (R u94 Z1634 94) 96),(R Z5031 u78 78),(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨(R u62 (R u46 Z2368 46) 62),Z5730,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3422,Z7414,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3757,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u65 Z854 65),(R Z4745 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1899,(R (R Z5197 u86 86) u90 90),Z1899,Z1899⟩,⟨(R Z2635 u52 52),Z6800,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u71 Z328 71),Z4028,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1025,Z4853,Z1025,Z1025⟩,⟨Z2076,(R Z5372 u90 90),Z2076,Z2076⟩,⟨Z2854,Z7024,Z2854,Z2854⟩⟩,⟨⟨Z514,(R Z4220 u86 86),Z514,Z514⟩,⟨(R u28 Z1347 28),(R (R Z4947 u78 78) u90 90),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2255,Z5477,Z2255,Z2255⟩,⟨Z3231,Z7222,Z3231,Z3231⟩⟩,⟨⟨Z638,Z4562,Z638,Z638⟩,⟨(R u65 Z1701 65),(R Z5054 u78 78),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2426,Z5759,Z2426,Z2426⟩,⟨Z3489,Z7508,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z158,Z3821,Z158,Z158⟩,⟨(R (R Z915 u86 86) u90 90),Z4763,(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z1931,(R Z5220 u86 86),Z1931,Z1931⟩,⟨Z2659,Z6873,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z344 7),(R Z4078 u78 78),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z4870,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u46 Z2141 46),(R Z5391 u90 90),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨Z2876,Z7067,Z2876,Z2876⟩⟩,⟨⟨Z544,(R Z4278 u90 90),Z544,Z544⟩,⟨(R u28 Z1396 28),(R (R Z4968 u78 78) u93 93),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2280,Z5497,Z2280,Z2280⟩,⟨Z3320,Z7277,Z3320,Z3320⟩⟩,⟨⟨(R u7 Z713 7),Z4600,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u100 Z1753 100),(R Z5082 u90 90),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2444,Z5784,Z2444,Z2444⟩,⟨Z3545,Z7598,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3613,Z7675,(R u65 Z22 65)⟩,⟨Z771,Z4654,Z771,Z771⟩,⟨Z1817,Z5138,Z1817,Z1817⟩,⟨(R Z2505 u128 128),Z5864,(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨Z264,Z3866,Z264,Z264⟩,⟨Z964,(R Z4792 u90 90),Z964,Z964⟩,⟨(R u71 Z2010 71),(R Z5317 u90 90),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2719,Z6911,Z2719,Z2719⟩⟩,⟨⟨(R u65 Z424 65),(R Z4126 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1171 71),(R (R Z4907 u78 78) u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2216,(R Z5415 u90 90),Z2216,Z2216⟩,⟨(R u121 Z2963 121),Z7113,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u28 Z565 28),Z4338,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R Z1574 u32 32),(R Z5015 u78 78),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R (R Z2345 u110 110) u125 125),Z5708,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3376,Z7337,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3691,Z7827,(R u1 Z39 1)⟩,⟨Z811,Z4730,Z811,Z811⟩,⟨(R u116 (R u100 Z1860 100) 116),Z5175,(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6751,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z315 7),(R Z3986 u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z997,Z4810,Z997,Z997⟩,⟨(R Z2055 u36 36),(R (R Z5337 u90 90) u93 93),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2826,Z6976,Z2826,Z2826⟩⟩,⟨⟨Z481,Z4176,Z481,Z481⟩,⟨(R u96 Z1228 96),(R (R Z4931 u78 78) u86 86),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2238,Z5462,Z2238,Z2238⟩,⟨(R u121 Z3055 121),Z7185,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R Z597 u92 92),(R Z4414 u93 93),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R (R u96 (R Z1657 u92 92) 96) u128 128),(R Z5036 u78 78),(R (R u96 (R Z1657 u92 92) 96) u128 128),(R (R u96 (R Z1657 u92 92) 96) u128 128)⟩,⟨Z2404,Z5736,Z2404,Z2404⟩,⟨Z3428,Z7455,Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z87,Z3778,Z87,Z87⟩,⟨Z875,(R Z4749 u78 78),Z875,Z875⟩,⟨Z1905,(R (R Z5202 u86 86) u90 90),Z1905,Z1905⟩,⟨(R u116 Z2644 116),Z6814,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u71 Z332 71),Z4042,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1047,Z4858,Z1047,Z1047⟩,⟨(R u57 Z2095 57),(R Z5376 u90 90),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2860,Z7038,Z2860,Z2860⟩⟩,⟨⟨Z519,(R Z4236 u86 86),Z519,Z519⟩,⟨Z1378,(R (R Z4951 u78 78) u90 90),Z1378,Z1378⟩,⟨(R Z2266 u36 36),Z5483,(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨Z3254,Z7229,Z3254,Z3254⟩⟩,⟨⟨(R Z651 u93 93),Z4571,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1717,(R Z5064 u86 86),Z1717,Z1717⟩,⟨Z2430,Z5765,Z2430,Z2430⟩,⟨Z3501,Z7533,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3825,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z924,Z4767,Z924,Z924⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z5266 u86 86),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u116 Z2696 116),Z6885,(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4088 u78 78),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1132 7),Z4876,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2171,(R Z5395 u90 90),Z2171,Z2171⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7071,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z548,(R Z4288 u90 90),Z548,Z548⟩,⟨(R u28 Z1403 28),(R (R Z4973 u78 78) u93 93),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2284,Z5501,Z2284,Z2284⟩,⟨Z3325,Z7287,Z3325,Z3325⟩⟩,⟨⟨(R u7 Z720 7),Z4614,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1758,(R Z5086 u90 90),Z1758,Z1758⟩,⟨Z2452,Z5800,Z2452,Z2452⟩,⟨Z3550,Z7604,Z3550,Z3550⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38201 ok38201)
