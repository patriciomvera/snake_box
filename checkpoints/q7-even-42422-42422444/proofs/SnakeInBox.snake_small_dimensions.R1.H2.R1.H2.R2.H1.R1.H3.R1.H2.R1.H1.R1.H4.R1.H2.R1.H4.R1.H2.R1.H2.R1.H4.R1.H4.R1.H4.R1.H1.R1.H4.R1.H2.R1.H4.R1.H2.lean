import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1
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
private def s33008 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506539) (lf 57349) (lf 57349)) (node (lf 1351106279510409228) (lf 8634040082585348653084) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1044945627757707400) (lf 134700912082970) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1957999) (lf 7010591491709087449108) (lf 1957999) (lf 1957999))) (node (node (lf 46731190542357) (lf 128654404042796) (lf 46731190542357) (lf 46731190542357)) (node (lf 65424633159703) (lf 8043681235024925491252) (lf 65424633159703) (lf 65424633159703)) (node (lf 119861130461395) (lf 6124994647185017716744) (lf 119861130461395) (lf 119861130461395)) (node (lf 991337) (lf 108856349114394) (lf 991337) (lf 991337))) (node (node (lf 32437673631771) (lf 128657088397396) (lf 32437673631771) (lf 32437673631771)) (node (lf 12685107381) (lf 8043681241621995257920) (lf 12685107381) (lf 12685107381)) (node (lf 15101305051) (lf 8560181037701221892104) (lf 15101305051) (lf 15101305051)) (node (lf 3293463) (lf 882795691884707876) (lf 3293463) (lf 3293463))) (node (node (lf 55528894341157) (lf 8412616101106624823320) (lf 55528894341157) (lf 55528894341157)) (node (lf 55531042086981) (lf 9150593979034708475980) (lf 55531042086981) (lf 55531042086981)) (node (lf 61029942616135) (lf 4966400012) (lf 61029942616135) (lf 61029942616135)) (node (lf 3309887) (lf 891809488209231920) (lf 3309887) (lf 3309887)))) (node (node (node (lf 4630618117) (lf 3416479) (lf 4630618117) (lf 4630618117)) (node (lf 4228243495) (lf 9150422824656682041388) (lf 4228243495) (lf 4228243495)) (node (lf 44535388872717) (lf 134702925594666) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040730801) (lf 82468338352150) (lf 16040730801) (lf 16040730801))) (node (node (lf 1237015) (lf 112162400469046) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651826838) (lf 7527136373262611120182) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 47834326425623) (lf 74771756957704) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577847519) (lf 107757106135066) (lf 16577847519) (lf 16577847519))) (node (node (lf 1279039888305635340) (lf 136354877866086) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 34638576148511) (lf 8412679173491640680512) (lf 34638576148511) (lf 34638576148511)) (node (lf 12913148743045081579550) (lf 882786895388639244) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3293473) (lf 7305739406784581795878) (lf 3293473) (lf 3293473))) (node (node (lf 15436529831) (lf 8634040080386325397528) (lf 15436529831) (lf 15436529831)) (node (lf 56630687899719) (lf 9150566962934502342742) (lf 56630687899719) (lf 56630687899719)) (node (lf 9076843046387410583718) (lf 108856617779212) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3342663) (lf 936849882932133944) (lf 3342663) (lf 3342663)))) (node (node (node (lf 24740957921293) (lf 123155503644696) (lf 24740957921293) (lf 24740957921293)) (node (lf 3959873587) (lf 7896161321232462676012) (lf 3959873587) (lf 3959873587)) (node (lf 7449747535) (lf 134703328346180) (lf 7449747535) (lf 7449747535)) (node (lf 2007267) (lf 82468338483222) (lf 2007267) (lf 2007267))) (node (node (lf 18143619768329) (lf 126456320278586) (lf 18143619768329) (lf 18143619768329)) (node (lf 106115288719541) (lf 8265096208204882935862) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510272585) (lf 7010510420318724866056) (lf 6510272585) (lf 6510272585)) (node (lf 3318163) (lf 828750297332908064) (lf 3318163) (lf 3318163))) (node (node (lf 6375596059) (lf 8264916047727113371672) (lf 6375596059) (lf 6375596059)) (node (lf 4362592289) (lf 8265060189303468556360) (lf 4362592289) (lf 4362592289)) (node (lf 123710025113761) (lf 90162369609740) (lf 123710025113761) (lf 123710025113761)) (node (lf 3375405) (lf 828759092217905194) (lf 3375405) (lf 3375405))) (node (node (lf 15637717129) (lf 7084360458003596869660) (lf 15637717129) (lf 15637717129)) (node (lf 4899528773) (lf 1103469878763061256) (lf 4899528773) (lf 4899528773)) (node (lf 15638257865) (lf 747678904554307604) (lf 15638257865) (lf 15638257865)) (node (lf 3473749) (lf 999906875724611652) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1140957193) (lf 125354795368476) (lf 1140957193) (lf 1140957193)) (node (lf 101716973625493) (lf 7822239241346715402292) (lf 101716973625493) (lf 101716973625493)) (node (lf 12396644407632368042000) (lf 792708304429219848) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 8121147479) (lf 828750296124751898) (lf 8121147479) (lf 8121147479))) (node (node (lf 88520954929301) (lf 117661166649416) (lf 88520954929301) (lf 88520954929301)) (node (lf 16711622809) (lf 8043681238323460374586) (lf 16711622809) (lf 16711622809)) (node (lf 12691792315561036808216) (lf 7010555456314998652936) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 3162383) (lf 792723697592254500) (lf 3162383) (lf 3162383))) (node (node (lf 87046201075363972785569808) (lf 9150422813661565763608) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 869299194305118384) (lf 9150566955237920948296) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 57731139018789) (lf 87965896540172) (lf 57731139018789) (lf 57731139018789)) (node (lf 3424567) (lf 999906875724562474) (lf 3424567) (lf 3424567))) (node (node (lf 58827831877675) (lf 8412580074508629049372) (lf 58827831877675) (lf 58827831877675)) (node (lf 5436416009) (lf 134702522892300) (lf 5436416009) (lf 5436416009)) (node (lf 1630361895557480490) (lf 8191075026037589147668) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3277151)))) (node (node (node (node (lf 155655) (lf 3285391) (lf 155655) (lf 155655)) (node (lf 1062952877965025444) (lf 9150593952646429409308) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 58829174317131) (lf 1103489671583268896) (lf 58829174317131) (lf 58829174317131)) (node (lf 13503516619794991923246) (lf 855765298027413524) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 83417800140907063963435012) (lf 105565196386356) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 101717107957911) (lf 7896161325630509187124) (lf 101717107957911) (lf 101717107957911)) (node (lf 117112149942421) (lf 7305586267904576503816) (lf 117112149942421) (lf 117112149942421)) (node (lf 136905708437736) (lf 828759092217905178) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 50031738740763) (lf 125358687682646) (lf 50031738740763) (lf 50031738740763)) (node (lf 12953559213) (lf 8265060184905422045248) (lf 12953559213) (lf 12953559213)) (node (lf 15101305045) (lf 1044909887320571912) (lf 15101305045) (lf 15101305045)) (node (lf 3244315) (lf 1044925280483360804) (lf 3244315) (lf 3244315))) (node (node (lf 12148121765) (lf 8265060162915189489688) (lf 12148121765) (lf 12148121765)) (node (lf 117111747322053) (lf 8265105231896812109908) (lf 117111747322053) (lf 117111747322053)) (node (lf 57731273252903) (lf 96761989693452) (lf 57731273252903) (lf 57731273252903)) (node (lf 3547567) (lf 1071953475720003632) (lf 3547567) (lf 3547567)))) (node (node (node (lf 73735) (lf 85772107743256) (lf 73735) (lf 73735)) (node (lf 35737416605713) (lf 8265006130714777223212) (lf 35737416605713) (lf 35737416605713)) (node (lf 1495239061920055308) (lf 1103483075587145776) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 130857723297968) (lf 720658408717680662) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 84023517438318590189256710) (lf 125356540198966) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 31339772813337) (lf 8265006136212335362102) (lf 31339772813337) (lf 31339772813337)) (node (lf 135804653068487) (lf 7305631303900850290696) (lf 135804653068487) (lf 135804653068487)) (node (lf 16510599358) (lf 127550328750106) (lf 16510599358) (lf 16510599358))) (node (node (lf 121506840682645) (lf 7379400274593406222360) (lf 121506840682645) (lf 121506840682645)) (node (lf 11732412989545260630046) (lf 8412697187890150195264) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 14967070935) (lf 999880487445102604) (lf 14967070935) (lf 14967070935)) (node (lf 3309861) (lf 8560118003799113007142) (lf 3309861) (lf 3309861))) (node (node (lf 15637733541) (lf 8412724187497681911832) (lf 15637733541) (lf 15637733541)) (node (lf 98530627489893313900199942) (lf 9150593984532266614870) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 57731273498697) (lf 127550328750092) (lf 57731273498697) (lf 57731273498697)) (node (lf 3342667) (lf 8560226100085774745656) (lf 3342667) (lf 3342667)))) (node (node (node (lf 9887652997286160605188) (lf 136349643374616) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 102266796671155) (lf 9150539918246993887276) (lf 102266796671155) (lf 102266796671155)) (node (lf 6375989319) (lf 1103512763743715396) (lf 6375989319) (lf 6375989319)) (node (lf 2023635) (lf 828744799774769174) (lf 2023635) (lf 2023635))) (node (node (lf 1677910025) (lf 112163071557696) (lf 1677910025) (lf 1677910025)) (node (lf 106115288719513) (lf 9150566945342316298294) (lf 106115288719513) (lf 106115288719513)) (node (lf 5839069209) (lf 8191102041038283653128) (lf 5839069209) (lf 5839069209)) (node (lf 3178761) (lf 855771895097180192) (lf 3178761) (lf 3178761))) (node (node (lf 35736342749213) (lf 7379508360984463310872) (lf 35736342749213) (lf 35736342749213)) (node (lf 4362477601) (lf 8412670170690432434248) (lf 4362477601) (lf 4362477601)) (node (lf 123709957996704) (lf 101158828064780) (lf 123709957996704) (lf 123709957996704)) (node (lf 3211569) (lf 96761989693482) (lf 3211569) (lf 3211569))) (node (node (lf 15637880969) (lf 8412526031313100505116) (lf 15637880969) (lf 15637880969)) (node (lf 57729796874311) (lf 1103489669972656136) (lf 57729796874311) (lf 57729796874311)) (node (lf 136904835899593) (lf 855765297221812244) (lf 136904835899593) (lf 136904835899593)) (node (lf 3227993) (lf 936857579513528390) (lf 3227993) (lf 3227993)))) (node (node (node (lf 2214731785) (lf 98967589650476) (lf 2214731785) (lf 2214731785)) (node (lf 9002857884217955877012) (lf 7084387492795500675124) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101206729) (lf 74771756843016) (lf 15101206729) (lf 15101206729)) (node (lf 7986667575) (lf 87965896540186) (lf 7986667575) (lf 7986667575))) (node (node (lf 101715631349911) (lf 128656283091016) (lf 101715631349911) (lf 101715631349911)) (node (lf 34638576050203) (lf 8633977048683239768122) (lf 34638576050203) (lf 34638576050203)) (node (lf 1794139) (lf 7305739390291907379208) (lf 1794139) (lf 1794139)) (node (lf 3293455) (lf 90164919877668) (lf 3293455) (lf 3293455))) (node (node (lf 123708011454617) (lf 7896071238244798824472) (lf 123708011454617) (lf 123708011454617)) (node (lf 869298094524989600) (lf 9150593976835685220424) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 1603338648727093284) (lf 90164919828492) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3277113) (lf 122052099522602) (lf 3277113) (lf 3277113))) (node (node (lf 10994736874783114616866) (lf 7822320292945868685340) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 128106595147973) (lf 1103472078591655956) (lf 128106595147973) (lf 128106595147973)) (node (lf 15839617250) (lf 738671707715567636) (lf 15839617250) (lf 15839617250)) (lf 3375461)))) (node (node (node (node (lf 548899) (lf 3359091) (lf 548899) (lf 548899)) (node (lf 1062952877965025444) (lf 7084360466799689891884) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 12175256455500821782594) (lf 1103489671851704356) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 1958123) (lf 891794095046443028) (lf 1958123) (lf 1958123))) (node (node (lf 117108525703317) (lf 117659824472116) (lf 117108525703317) (lf 117108525703317)) (node (lf 105015642841239) (lf 8265105214304626065460) (lf 105015642841239) (lf 105015642841239)) (node (lf 1098995421161226388) (lf 738665108095582216) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 136905574121656) (lf 882806686598234138) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 10404369013426366930962) (lf 125358956118106) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 12684992669) (lf 8043735284817523802176) (lf 12684992669) (lf 12684992669)) (node (lf 14832803997) (lf 81365605449740) (lf 14832803997) (lf 14832803997)) (node (lf 3375389) (lf 855775192826593318) (lf 3375389) (lf 3375389))) (node (node (lf 125356406571173) (lf 8265096191712208519192) (lf 125356406571173) (lf 125356406571173)) (node (lf 1026937276964864197) (lf 8265123246295321624660) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 131407277777095) (lf 891813885987192844) (lf 131407277777095) (lf 131407277777095)) (node (lf 3227973) (lf 8560145035292481929272) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1122313) (lf 102264782405656) (lf 1122313) (lf 1122313)) (node (lf 1369129474381430800) (lf 7896107278036934131756) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 120960239378628) (lf 1103489673193881656) (lf 120960239378628) (lf 120960239378628)) (node (lf 974947) (lf 6789140491931134230550) (lf 974947) (lf 974947))) (node (node (lf 14362542231) (lf 105565599039546) (lf 14362542231) (lf 14362542231)) (node (lf 66524279136281) (lf 7896107283534492270646) (lf 66524279136281) (lf 66524279136281)) (node (lf 1108007568553951382) (lf 738665108498317320) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 794689) (lf 747685504040091680) (lf 794689) (lf 794689))) (node (node (lf 120958896808084) (lf 8264843990133075312664) (lf 120958896808084) (lf 120958896808084)) (node (lf 12819325111) (lf 8412724209487914467392) (lf 12819325111) (lf 12819325111)) (node (lf 6510338081) (lf 720658405899026444) (lf 6510338081) (lf 6510338081)) (node (lf 3260711) (lf 8560145025396877279270) (lf 3260711) (lf 3260711))) (node (node (lf 12416508041) (lf 9150620972045170425880) (lf 12416508041) (lf 12416508041)) (node (lf 127008023060679) (lf 9150593986731289870426) (lf 127008023060679) (lf 127008023060679)) (node (lf 1621361843598295112) (lf 675621310784782356) (lf 1621361843598295112) (lf 1621361843598295112)) (node (lf 3440975) (lf 891817184790626366) (lf 3440975) (lf 3440975)))) (node (node (node (lf 9887797121271134789636) (lf 102265050841116) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 1387139475112869924) (lf 9150566939844758159404) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1712209) (lf 1103509466953613406) (lf 1712209) (lf 1712209)) (node (lf 1728691) (lf 8560145016600784257046) (lf 1728691) (lf 1728691))) (node (node (lf 2214797333) (lf 1008911876090232839) (lf 2214797333) (lf 2214797333)) (node (lf 136901614297241) (lf 9150639002936354357302) (lf 136901614297241) (lf 136901614297241)) (node (lf 6510256153) (lf 855758700152176648) (lf 6510256153) (lf 6510256153)) (node (lf 3293449) (lf 936836688792600608) (lf 3293449) (lf 3293449))) (node (node (lf 53330676293661) (lf 8412526029114077249560) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115691421857) (lf 8265105225299742343240) (lf 106115691421857) (lf 106115691421857)) (node (lf 7181475939) (lf 4966268940) (lf 7181475939) (lf 7181475939)) (node (lf 3326257) (lf 891813885987192874) (lf 3326257) (lf 3326257))) (node (node (lf 1044936279761125512) (lf 8264961085922410414108) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 57729259986953) (lf 1103503963624030216) (lf 57729259986953) (lf 57729259986953)) (node (lf 1908937) (lf 6125039689778361270292) (lf 1908937) (lf 1908937)) (node (lf 3359067) (lf 999913472794427466) (lf 3359067) (lf 3359067)))) (node (node (node (lf 5436088337) (lf 109962706092076) (lf 5436088337) (lf 5436088337)) (node (lf 34638441930791) (lf 7822284277342989189172) (lf 34638441930791) (lf 34638441930791)) (node (lf 6107603027) (lf 5903624711100845686792) (lf 6107603027) (lf 6107603027)) (node (lf 16712130743) (lf 90164919828506) (lf 16712130743) (lf 16712130743))) (node (node (lf 101715094446217) (lf 119860458373196) (lf 101715094446217) (lf 101715094446217)) (node (lf 1414162721943142426) (lf 8265096210403906191418) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1558297154224275482) (lf 7305766411889671651336) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3195157) (lf 792723699337134116) (lf 3195157) (lf 3195157))) (node (node (lf 123158188531864) (lf 8486367048604578218008) (lf 123158188531864) (lf 123158188531864)) (node (lf 5033746499) (lf 9150639012831959007304) (lf 5033746499) (lf 5033746499)) (node (lf 128108474179749) (lf 855775192826560524) (lf 128108474179749) (lf 128108474179749)) (node (lf 3440955) (lf 828759093425930288) (lf 3440955) (lf 3440955))) (node (node (lf 1417261) (lf 8633977032190565351452) (lf 1417261) (lf 1417261)) (node (lf 128106595147913) (lf 1103489670777962516) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906726093) (lf 792714901499232276) (lf 15906726093) (lf 15906726093)) (lf 3539301)))) (node (node (node (node (lf 2483101701) (lf 3252619) (lf 2483101701) (lf 2483101701)) (node (lf 7449485359) (lf 7379517379178834346028) (lf 7449485359) (lf 7449485359)) (node (lf 1679437) (lf 134701315080230) (lf 1679437) (lf 1679437)) (node (lf 16040960209) (lf 738672804676976662) (lf 16040960209) (lf 16040960209))) (node (node (lf 116558702772373) (lf 128654940913716) (lf 116558702772373) (lf 116558702772373)) (node (lf 7010591510958326464662) (lf 8412724202890844700724) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5839151127) (lf 828737101985169416) (lf 5839151127) (lf 5839151127)) (node (lf 1941725) (lf 1044936275599491098) (lf 1941725) (lf 1941725))) (node (node (lf 18143888236557) (lf 128657893703776) (lf 18143888236557) (lf 18143888236557)) (node (lf 35738356244527) (lf 8634031095177303195712) (lf 35738356244527) (lf 35738356244527)) (node (lf 53332690034767) (lf 81366679191564) (lf 53332690034767) (lf 53332690034767)) (node (lf 3178785) (lf 7010555472807673069606) (lf 3178785) (lf 3178785))) (node (node (lf 10847144912192639614982) (lf 9150539907251877609496) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 125358554316997) (lf 9150593983432754987092) (lf 125358554316997) (lf 125358554316997)) (node (lf 131407143297191) (lf 104458571202572) (lf 131407143297191) (lf 131407143297191)) (node (lf 3211591) (lf 8560172056890246201400) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9740205143286557491204) (lf 116558433779736) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1581233) (lf 8633977040986658373676) (lf 1581233) (lf 1581233)) (node (lf 1062970472298815684) (lf 1103503966845255736) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 811059) (lf 747680006481952790) (lf 811059) (lf 811059))) (node (node (lf 1253401) (lf 117660227125306) (lf 1253401) (lf 1253401)) (node (lf 66524816023577) (lf 8633977046484216512566) (lf 66524816023577) (lf 66524816023577)) (node (lf 6510272597) (lf 8781388844198808289288) (lf 6510272597) (lf 6510272597)) (node (lf 3219847) (lf 8560081971703559094304) (lf 3219847) (lf 3219847))) (node (node (lf 4228128799) (lf 7084324427007554584600) (lf 4228128799) (lf 4228128799)) (node (lf 35738356228129) (lf 9150611986836148224064) (lf 35738356228129) (lf 35738356228129)) (node (lf 6510223393) (lf 828744798566531084) (lf 6510223393) (lf 6510223393)) (node (lf 3195179) (lf 936839987327483942) (lf 3195179) (lf 3195179))) (node (node (lf 11879620745) (lf 7379472334386467536924) (lf 11879620745) (lf 11879620745)) (node (lf 126458200129735) (lf 9150639028225121796196) (lf 126458200129735) (lf 126458200129735)) (node (lf 15638257865) (lf 675621312932266004) (lf 15638257865) (lf 15638257865)) (node (lf 3260753) (lf 891820483325509700) (lf 3260753) (lf 3260753)))) (node (node (node (lf 385055) (lf 116558702215196) (lf 385055) (lf 385055)) (node (lf 101716973740181) (lf 9150638997438796218412) (lf 101716973740181) (lf 101716973740181)) (node (lf 101553310987325458780586000) (lf 720650709317550088) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2007253) (lf 1044917583901966358) (lf 2007253) (lf 2007253))) (node (node (lf 31338296188937) (lf 128655746220096) (lf 31338296188937) (lf 31338296188937)) (node (lf 16711622837) (lf 8412580091001303466042) (lf 16711622837) (lf 16711622837)) (node (lf 8120967241) (lf 999873890375516168) (lf 8120967241) (lf 8120967241)) (node (lf 3244301) (lf 747687700915863588) (lf 3244301) (lf 3244301))) (node (node (lf 87046200935750735069642768) (lf 9150404799263056248856) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 106115557171377) (lf 9150548940839411433544) (lf 106115557171377) (lf 106115557171377)) (node (lf 15772459235) (lf 828750296124751884) (lf 15772459235) (lf 15772459235)) (node (lf 3506485) (lf 104458571202602) (lf 3506485) (lf 3506485))) (node (node (lf 32438747504683) (lf 9150422815860589019164) (lf 32438747504683) (lf 32438747504683)) (node (lf 7047028805) (lf 134700912082956) (lf 7047028805) (lf 7047028805)) (node (lf 58830516477995) (lf 7010483405318030360596) (lf 58830516477995) (lf 58830516477995)) (lf 3539291))) (node (node (node (lf 1812127763) (lf 119858310889516) (lf 1812127763) (lf 1812127763)) (node (lf 34638307680295) (lf 8412580087702768582708) (lf 34638307680295) (lf 34638307680295)) (node (lf 6107586579) (lf 666607516607741960) (lf 6107586579) (lf 6107586579)) (node (lf 16577781975) (lf 91264431472666) (lf 16577781975) (lf 16577781975))) (node (node (lf 828746454143238280) (lf 136353133035596) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12752224443) (lf 9150593969139103825978) (lf 12752224443) (lf 12752224443)) (node (lf 122060556427474) (lf 8560172030501967134728) (lf 122060556427474) (lf 122060556427474)) (node (lf 3162391) (lf 828752496356163620) (lf 3162391) (lf 3162391))) (node (node (lf 2886000675) (lf 7822320290746845429784) (lf 2886000675) (lf 2886000675)) (node (lf 55530505150531) (lf 8265105227498765598796) (lf 55530505150531) (lf 55530505150531)) (node (lf 1892455) (lf 101158828195852) (lf 1892455) (lf 1892455)) (node (lf 3162431) (lf 8560145030894435418160) (lf 3162431) (lf 3162431))) (node (node (lf 26941055082509) (lf 8412670146501176623132) (lf 26941055082509) (lf 26941055082509)) (node (lf 128107132035209) (lf 1103489670912180246) (lf 128107132035209) (lf 128107132035209)) (node (lf 1941677) (lf 81368826855444) (lf 1941677) (lf 1941677)) (lf 3342697))))) (node (node (node (node (node (lf 155653) (lf 3539307) (lf 155653) (lf 155653)) (node (lf 103915728511141) (lf 9150548916650155622428) (lf 103915728511141) (lf 103915728511141)) (node (lf 1044949476249747592) (lf 134702522892314) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 61030076833871) (lf 7305739396888977145876) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 46732801155093) (lf 136350985551916) (lf 46732801155093) (lf 46732801155093)) (node (lf 93696104730989123407855654) (lf 8265042163909842763828) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1744981) (lf 675614713715015688) (lf 1744981) (lf 1744981)) (node (lf 8121032761) (lf 4966400026) (lf 8121032761) (lf 8121032761))) (node (node (lf 50029859676187) (lf 136353669906516) (lf 50029859676187) (lf 50029859676187)) (node (lf 12685107373) (lf 8265042170506912530496) (lf 12685107373) (lf 12685107373)) (node (lf 14832853205) (lf 8781541966586139164680) (lf 14832853205) (lf 14832853205)) (node (lf 3326231) (lf 7674728330355460833316) (lf 3326231) (lf 3326231))) (node (node (lf 10773132750418740527108) (lf 8633977029991542095896) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 46734412128261) (lf 9150611993433217990732) (lf 46734412128261) (lf 46734412128261)) (node (lf 61029942616103) (lf 127550328487948) (lf 61029942616103) (lf 61029942616103)) (node (lf 3350935) (lf 936845484885622832) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483200005) (lf 3383707) (lf 2483200005) (lf 2483200005)) (node (lf 7449468967) (lf 7822284272944942678060) (lf 7449468967) (lf 7449468967)) (node (lf 1495239061920104516) (lf 134703328297002) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 15906513073) (lf 1044917583901573142) (lf 15906513073) (lf 15906513073))) (node (node (lf 30238247673875) (lf 116560447045686) (lf 30238247673875) (lf 30238247673875)) (node (lf 9076653868811560468630) (lf 7822284278442500816950) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52232641372183) (lf 1044909887320178696) (lf 52232641372183) (lf 52232641372183)) (node (lf 16040845503) (lf 1044942872669356058) (lf 16040845503) (lf 16040845503))) (node (node (lf 1279038238836817932) (lf 136355146301546) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 96111964126363120197550110) (lf 8634040102376557953088) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 123710025195735) (lf 891794094777597964) (lf 123710025195735) (lf 123710025195735)) (node (lf 3178789) (lf 828753595867791398) (lf 3178789) (lf 3178789))) (node (node (lf 11879637157) (lf 9150548914451132366872) (lf 11879637157) (lf 11879637157)) (node (lf 47834057990211) (lf 8412724221582542372950) (lf 47834057990211) (lf 47834057990211)) (node (lf 9076870068535266164902) (lf 936857579513495564) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3162443) (lf 999900278654844984) (lf 3162443) (lf 3162443)))) (node (node (node (lf 42333143965709) (lf 125354526933016) (lf 42333143965709) (lf 42333143965709)) (node (lf 12282405043) (lf 8265096202707324796972) (lf 12282405043) (lf 12282405043)) (node (lf 5302214727) (lf 1103496271069052996) (lf 5302214727) (lf 5302214727)) (node (lf 2007251) (lf 1044917583901704214) (lf 2007251) (lf 2007251))) (node (node (lf 31338296188951) (lf 128655343566906) (lf 31338296188951) (lf 31338296188951)) (node (lf 12416639157) (lf 9150539923744552026166) (lf 12416639157) (lf 12416639157)) (node (lf 8120967255) (lf 7231871349203642138632) (lf 8120967255) (lf 8120967255)) (node (lf 3350935) (lf 8191183119025716002848) (lf 3350935) (lf 3350935))) (node (node (lf 4228112407) (lf 9150359763266782461976) (lf 4228112407) (lf 4228112407)) (node (lf 35737953509409) (lf 9150503904843137646664) (lf 35737953509409) (lf 35737953509409)) (node (lf 123709890896033) (lf 91262015455244) (lf 123709890896033) (lf 123709890896033)) (node (lf 3457325) (lf 855780690384781354) (lf 3457325) (lf 3457325))) (node (node (lf 12416589961) (lf 7379508363183486566428) (lf 12416589961) (lf 12416589961)) (node (lf 57729259987013) (lf 134699301552136) (lf 57729259987013) (lf 57729259987013)) (node (lf 16712016101) (lf 81366679240724) (lf 16712016101) (lf 16712016101)) (node (lf 3490133) (lf 1044942872669405252) (lf 3490133) (lf 3490133)))) (node (node (node (lf 2214731789) (lf 126454307012636) (lf 2214731789) (lf 2214731789)) (node (lf 9002857885867424759972) (lf 7896026217641687826484) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123709085556937) (lf 828737101985054728) (lf 123709085556937) (lf 123709085556937)) (node (lf 8121147447) (lf 855771894291628058) (lf 8121147447) (lf 8121147447))) (node (node (lf 84122774184073) (lf 119860189937736) (lf 84122774184073) (lf 84122774184073)) (node (lf 9150449853405433594008) (lf 8265042167208377647162) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 12691900401952093700120) (lf 7305703361494888349704) (lf 12691900401952093700120) (lf 12691900401952093700120)) (node (lf 3211535) (lf 828752495148089380) (lf 3211535) (lf 3211535))) (node (node (lf 106113677893785) (lf 7379562404179991855128) (lf 106113677893785) (lf 106113677893785)) (node (lf 869299194305118368) (lf 8412724213885960978504) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1603338648727339076) (lf 1044923081459761164) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3522871) (lf 108856617779242) (lf 3522871) (lf 3522871))) (node (node (lf 58827831894059) (lf 8633941003393546321948) (lf 58827831894059) (lf 58827831894059)) (node (lf 57729796874249) (lf 134703328296972) (lf 57729796874249) (lf 57729796874249)) (node (lf 130857723322594) (lf 8560009907512451268628) (lf 130857723322594) (lf 130857723322594)) (lf 3318163)))) (node (node (node (node (lf 548871) (lf 3309935) (lf 548871) (lf 548871)) (node (lf 129754184655012) (lf 9150611967044938924060) (lf 129754184655012) (lf 129754184655012)) (node (lf 50032947060803) (lf 134701180600356) (lf 50032947060803) (lf 50032947060803)) (node (lf 1648378493627121710) (lf 7305793440084505690132) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 83418980732527781374738436) (lf 109963242962996) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 105015777091735) (lf 8265096207105371308084) (lf 105015777091735) (lf 105015777091735)) (node (lf 121510330671253) (lf 675614715862499336) (lf 121510330671253) (lf 121510330671253)) (node (lf 1121531563521933496) (lf 891809487940616218) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 50031738707987) (lf 128657222615126) (lf 50031738707987) (lf 50031738707987)) (node (lf 12953559197) (lf 8412634137495366893632) (lf 12953559197) (lf 12953559197)) (node (lf 15101305037) (lf 1071931485487448072) (lf 15101305037) (lf 15101305037)) (node (lf 3277083) (lf 1071946878650236964) (lf 3277083) (lf 3277083))) (node (node (lf 15369347237) (lf 9150503878454858579992) (lf 15369347237) (lf 15369347237)) (node (lf 125907840344261) (lf 8412679184486756958292) (lf 125907840344261) (lf 125907840344261)) (node (lf 61029808136231) (lf 1044931877552914444) (lf 61029808136231) (lf 61029808136231)) (node (lf 3457347) (lf 7231979461982978293816) (lf 3457347) (lf 3457347)))) (node (node (node (lf 188423) (lf 94568200896536) (lf 188423) (lf 188423)) (node (lf 11215908654132681342992) (lf 8412580083304722071596) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 121510062301381) (lf 1103489672657010736) (lf 121510062301381) (lf 121510062301381)) (node (lf 130857723101360) (lf 8560009908611962896406) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 84023517546408279781031942) (lf 126456051843126) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 66524279136309) (lf 9150449851752004452406) (lf 66524279136309) (lf 66524279136309)) (node (lf 122609976533143) (lf 720650712136286216) (lf 122609976533143) (lf 122609976533143)) (node (lf 15973728446) (lf 738678304785334304) (lf 15973728446) (lf 15973728446))) (node (node (lf 103364831715476) (lf 7822122132363240767512) (lf 103364831715476) (lf 103364831715476)) (node (lf 106115691405495) (lf 8486484164185122619456) (lf 106115691405495) (lf 106115691405495)) (node (lf 123160269373654) (lf 1044916484389896204) (lf 123160269373654) (lf 123160269373654)) (node (lf 3162407) (lf 8781478932684030279718) (lf 3162407) (lf 3162407))) (node (node (lf 12416589991) (lf 8634085116382599184408) (lf 12416589991) (lf 12416589991)) (node (lf 98531217785703672605851654) (lf 9150611998930776129622) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500755017) (lf 130849266286604) (lf 66527500755017) (lf 66527500755017)) (node (lf 3375437) (lf 8560289150480558047288) (lf 3375437) (lf 3375437)))) (node (node (node (lf 9887797112474236461060) (lf 94568469331996) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 1482805) (lf 8265105209906579554348) (lf 1482805) (lf 1482805)) (node (lf 7449731143) (lf 1103496271203270726) (lf 7449731143) (lf 7449731143)) (node (lf 2023603) (lf 8560117995003019984918) (lf 2023603) (lf 2023603))) (node (node (lf 3825410071) (lf 116561118134336) (lf 3825410071) (lf 3825410071)) (node (lf 136902151184567) (lf 9150593966940080570422) (lf 136902151184567) (lf 136902151184567)) (node (lf 8120885273) (lf 8781397851398063046664) (lf 8120885273) (lf 8120885273)) (node (lf 3211529) (lf 8560145022098342395936) (lf 3211529) (lf 3211529))) (node (node (lf 35736342732825) (lf 7822230218754297856024) (lf 35736342732825) (lf 35736342732825)) (node (lf 11806208975238511067168) (lf 8634031099575349706824) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 123709823778976) (lf 104457765601292) (lf 123709823778976) (lf 123709823778976)) (node (lf 3244337) (lf 1044931877552914474) (lf 3244337) (lf 3244337))) (node (node (lf 828759099600830600) (lf 9150395794262824747036) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 44535120453641) (lf 1103490769484300296) (lf 44535120453641) (lf 44535120453641)) (node (lf 16712016101) (lf 891794094777647124) (lf 16712016101) (lf 16712016101)) (node (lf 3277145) (lf 1044943972181033030) (lf 3277145) (lf 3277145)))) (node (node (node (lf 3288473609) (lf 100067101294636) (lf 3288473609) (lf 3288473609)) (node (lf 9002857885867424645268) (lf 8264979113515059462196) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123159329734856) (lf 1071931485486940168) (lf 123159329734856) (lf 123159329734856)) (node (lf 2040055) (lf 1044923081459761178) (lf 2040055) (lf 2040055))) (node (node (lf 101715094462601) (lf 136352864600136) (lf 101715094462601) (lf 101715094462601)) (node (lf 32439015923739) (lf 9150485882748046737466) (lf 32439015923739) (lf 32439015923739)) (node (lf 52232909840411) (lf 828737103193374728) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326223) (lf 1044925280483098660) (lf 3326223) (lf 3326223))) (node (node (lf 105563922071704) (lf 8043645190834743672856) (lf 105563922071704) (lf 105563922071704)) (node (lf 4765294659) (lf 9150611991234194735176) (lf 4765294659) (lf 4765294659)) (node (lf 125909316706469) (lf 1044925280483049484) (lf 125909316706469) (lf 125909316706469)) (node (lf 3309881) (lf 127550328750122) (lf 3309881) (lf 3309881))) (node (node (lf 10994736881380318609451) (lf 7896107269240841109532) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 110514274869385) (lf 134700106858516) (lf 110514274869385) (lf 110514274869385)) (node (lf 15973834978) (lf 747678904822841364) (lf 15973834978) (lf 15973834978)) (lf 3424613)))) (node (node (node (node (lf 9518817198302440767492) (lf 3424627) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 3288719403) (lf 7379508371979579588652) (lf 3288719403) (lf 3288719403)) (node (lf 12175328513094859710530) (lf 1103509463061299236) (lf 12175328513094859710530) (lf 12175328513094859710530)) (node (lf 1958119) (lf 936830091722833940) (lf 1958119) (lf 1958119))) (node (node (lf 117110136316053) (lf 119858847760436) (lf 117110136316053) (lf 117110136316053)) (node (lf 100617327796375) (lf 9150548929844295155764) (lf 100617327796375) (lf 100617327796375)) (node (lf 9003002017000365523092) (lf 747672307484540936) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007277) (lf 891813885987192858) (lf 2007277) (lf 2007277))) (node (node (lf 10404369013426501148690) (lf 128657491050586) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 7084401006900703232156) (lf 8265096213702441074752) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 14832738461) (lf 720657306387382284) (lf 14832738461) (lf 14832738461)) (node (lf 3440925) (lf 882796790993469478) (lf 3440925) (lf 3440925))) (node (node (lf 1368103) (lf 8412670144302153367576) (lf 1368103) (lf 1368103)) (node (lf 116561924391109) (lf 9150566961834990714964) (lf 116561924391109) (lf 116561924391109)) (node (lf 135805324288199) (lf 101160036270092) (lf 135805324288199) (lf 135805324288199)) (node (lf 3293509) (lf 7305793459875714990136) (lf 3293509) (lf 3293509)))) (node (node (node (lf 9739988966106397196292) (lf 105563317338136) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12953460909) (lf 8043681230626878980140) (lf 12953460909) (lf 12953460909)) (node (lf 129756332400836) (lf 1103490772705525816) (lf 129756332400836) (lf 129756332400836)) (node (lf 974931) (lf 738672807227195414) (lf 974931) (lf 974931))) (node (node (lf 117659959230615) (lf 109963645616186) (lf 117659959230615) (lf 117659959230615)) (node (lf 35737953542169) (lf 8043681236124437119030) (lf 35737953542169) (lf 35737953542169)) (node (lf 1108003719927611542) (lf 6493992579054663139336) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3162371) (lf 792721498568998944) (lf 3162371) (lf 3162371))) (node (node (lf 990895282853224596) (lf 8412417942723020161048) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 105565935583414) (lf 8486511185782886891584) (lf 105565935583414) (lf 105565935583414)) (node (lf 6510338129) (lf 738672804676943884) (lf 6510338129) (lf 6510338129)) (node (lf 3309863) (lf 882796791396335654) (lf 3309863) (lf 3309863))) (node (node (lf 15637880999) (lf 9150638986443679940632) (lf 15637880999) (lf 15637880999)) (node (lf 14362935495) (lf 9150612001129799385178) (lf 14362935495) (lf 14362935495)) (node (lf 15638257893) (lf 6789077440436839301140) (lf 15638257893) (lf 15638257893)) (node (lf 3178833) (lf 936853181467017278) (lf 3178833) (lf 3178833)))) (node (node (node (lf 253969) (lf 105563585773596) (lf 253969) (lf 253969)) (node (lf 1387139475112869908) (lf 8634085127377715462188) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 44535523156041) (lf 666607512983797768) (lf 44535523156041) (lf 44535523156041)) (node (lf 1108019663920054450) (lf 882787995303313430) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 31337759285257) (lf 123158187999296) (lf 31337759285257) (lf 31337759285257)) (node (lf 12953526453) (lf 7822284280641524072506) (lf 12953526453) (lf 12953526453)) (node (lf 8120868937) (lf 891787497708011528) (lf 8120868937) (lf 8120868937)) (node (lf 3326217) (lf 1044923081460105248) (lf 3326217) (lf 3326217))) (node (node (lf 53330676293657) (lf 9150395792063801491480) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115691389105) (lf 8412679177889687191624) (lf 106115691389105) (lf 106115691389105)) (node (lf 7181492323) (lf 127550328356876) (lf 7181492323) (lf 7181492323)) (node (lf 3375413) (lf 101160036270122) (lf 3375413) (lf 3375413))) (node (node (lf 1044936280432230536) (lf 9150404801462079504412) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 5436416069) (lf 1103509461182251016) (lf 5436416069) (lf 5436416069)) (node (lf 16712016073) (lf 720657307058569236) (lf 16712016073) (lf 16712016073)) (lf 3440987))) (node (node (node (lf 5436219409) (lf 112161729380396) (lf 5436219409) (lf 5436219409)) (node (lf 34638441930775) (lf 7896071253637961613364) (lf 34638441930775) (lf 34638441930775)) (node (lf 5704933443) (lf 6124985639985762959368) (lf 5704933443) (lf 5704933443)) (node (lf 2023655) (lf 91262283989018) (lf 2023655) (lf 2023655))) (node (node (lf 101715631349897) (lf 123158993305676) (lf 101715631349897) (lf 101715631349897)) (node (lf 105016045559987) (lf 9150539925943575281722) (lf 105016045559987) (lf 105016045559987)) (node (lf 1558297154224209946) (lf 855758700957646856) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3227925) (lf 8560081973902582349860) (lf 3227925) (lf 3227925))) (node (node (lf 1008911880453062808) (lf 8633941001194523066392) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 97322144410151951708749891) (lf 7896161338824648720460) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 9003074085041039229124) (lf 882796790993436684) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3473723) (lf 8560118009296671146032) (lf 3473723) (lf 3473723))) (node (node (lf 26941055131685) (lf 9150485866255372320796) (lf 26941055131685) (lf 26941055131685)) (node (lf 128107132035269) (lf 1103490770289606676) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906726061) (lf 828743699055067156) (lf 15906726061) (lf 15906726061)) (lf 3424615)))) (node (node (node (node (lf 4630585349) (lf 3449251) (lf 4630585349) (lf 4630585349)) (node (lf 3154468903) (lf 9150404810258172526636) (lf 3154468903) (lf 3154468903)) (node (lf 44535388921925) (lf 1103509463195516966) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040960177) (lf 82466190868502) (lf 16040960177) (lf 16040960177))) (node (node (lf 116560313385109) (lf 136351522422836) (lf 116560313385109) (lf 116560313385109)) (node (lf 9076653869361651925158) (lf 9150593965840568942644) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6376054855) (lf 855758700152045576) (lf 6376054855) (lf 6376054855)) (node (lf 1941693) (lf 891817184522125338) (lf 1941693) (lf 1941693))) (node (node (lf 15944730714125) (lf 136354475212896) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738356244511) (lf 9150539929242110165056) (lf 35738356244511) (lf 35738356244511)) (node (lf 52232909938767) (lf 792714901499052044) (lf 52232909938767) (lf 52232909938767)) (node (lf 3211553) (lf 792724798848761894) (lf 3211553) (lf 3211553))) (node (node (lf 10847144912193109417990) (lf 8043744270026546003992) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1630279) (lf 9150611997831264501844) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266394310) (lf 891820483057057804) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3227975) (lf 891813886255743032) (lf 3227975) (lf 3227975)))) (node (node (node (lf 9740205143287027277830) (lf 117657945423896) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1466419) (lf 9150485875051465343020) (lf 1466419) (lf 1466419)) (node (lf 5436465227) (lf 1103509464403476536) (lf 5436465227) (lf 5436465227)) (node (lf 679987) (lf 8560036930209727168534) (lf 679987) (lf 679987))) (node (node (lf 18143619768341) (lf 119859250413626) (lf 18143619768341) (lf 18143619768341)) (node (lf 11511056563710617616408) (lf 9150485880549023481910) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 5839167561) (lf 747672307753074696) (lf 5839167561) (lf 5839167561)) (node (lf 3227907) (lf 7010591498306157215776) (lf 3227907) (lf 3227907))) (node (node (lf 6375612447) (lf 7379472332187444281368) (lf 6375612447) (lf 6375612447)) (node (lf 4362592313) (lf 9150620994035402981440) (lf 4362592313) (lf 4362592313)) (node (lf 794657) (lf 882787994900283404) (lf 794657) (lf 794657)) (node (lf 3244331) (lf 999890383050194982) (lf 3244331) (lf 3244331))) (node (node (lf 15637815461) (lf 7822194192156302082076) (lf 15637815461) (lf 15637815461)) (node (lf 15436792007) (lf 1103463281693196296) (lf 15436792007) (lf 15436792007)) (node (lf 1908967) (lf 8559964871516177481748) (lf 1908967) (lf 1908967)) (node (lf 3342673) (lf 7674737355146901635140) (lf 3342673) (lf 3342673)))) (node (node (node (lf 647199) (lf 117658213859356) (lf 647199) (lf 647199)) (node (lf 99517816152213) (lf 7084369478396991160372) (lf 99517816152213) (lf 99517816152213)) (node (lf 12396576851988690042896) (lf 738665108095467528) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2007221) (lf 738678302235164698) (lf 2007221) (lf 2007221))) (node (node (lf 2214797321) (lf 136352327729216) (lf 2214797321) (lf 2214797321)) (node (lf 12953526425) (lf 9150449853951027707962) (lf 12953526425) (lf 12953526425)) (node (lf 6510157849) (lf 1044909887320309768) (lf 6510157849) (lf 6510157849)) (node (lf 3260685) (lf 6789149506826970382372) (lf 3260685) (lf 3260685))) (node (node (lf 87046201075363972919820312) (lf 7822257240352062128152) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 106115557171361) (lf 8265123239698251857992) (lf 106115557171361) (lf 106115557171361)) (node (lf 15772475619) (lf 855771894291628044) (lf 15772475619) (lf 15772475619)) (node (lf 3522869) (lf 891820483057057834) (lf 3522869) (lf 3522869))) (node (node (lf 58827026571307) (lf 7822284264148849655836) (lf 58827026571307) (lf 58827026571307)) (node (lf 4899512329) (lf 134701180551180) (lf 4899512329) (lf 4899512329)) (node (lf 1630363545429098570) (lf 7231844334202947633172) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3162463))) (node (node (node (lf 82814444134824463330082835) (lf 123156845821996) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 30239992635415) (lf 9150449850652492824628) (lf 30239992635415) (lf 30239992635415)) (node (lf 14430150867) (lf 8559955857719852957704) (lf 14430150867) (lf 14430150867)) (node (lf 16577781943) (lf 96760244813850) (lf 16577781943) (lf 16577781943))) (node (node (lf 828750302635278472) (lf 117661971955796) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12617998514) (lf 9150611983537613340730) (lf 12617998514) (lf 12617998514)) (node (lf 14899970267) (lf 891787497976676360) (lf 14899970267) (lf 14899970267)) (node (lf 3211543) (lf 8560118002699601379364) (lf 3211543) (lf 3211543))) (node (node (lf 6644097059) (lf 7896107267041817853976) (lf 6644097059) (lf 6644097059)) (node (lf 46734412161093) (lf 9150548943038434689100) (lf 46734412161093) (lf 46734412161093)) (node (lf 57731273482311) (lf 104457765732364) (lf 57731273482311) (lf 57731273482311)) (node (lf 3211583) (lf 7305793455477668479024) (lf 3211583) (lf 3211583))) (node (node (lf 1351106279510458404) (lf 9150539909450900865052) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1044949476249747652) (lf 1103490770423824406) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15906676941) (lf 6789194534027151147028) (lf 15906676941) (lf 15906676941)) (lf 3359083))))) (node (node (node (node (node (lf 286725) (lf 3162479) (lf 286725) (lf 286725)) (node (lf 130304007577765) (lf 9150566931048665137180) (lf 130304007577765) (lf 130304007577765)) (node (lf 1044949476249731208) (lf 134705744511002) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 61030076833839) (lf 828743700263141396) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 29139004465157) (lf 100067638165556) (lf 29139004465157) (lf 29139004465157)) (node (lf 93696104730989123407855638) (lf 9150485879449511854132) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5704818709) (lf 6789077433839769534472) (lf 5704818709) (lf 5704818709)) (node (lf 991289) (lf 114354578341914) (lf 991289) (lf 991289))) (node (node (lf 50031738724379) (lf 119861129461846) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685107357) (lf 9150485886046581620800) (lf 12685107357) (lf 12685107357)) (node (lf 14832853197) (lf 936823494653067272) (lf 14832853197) (lf 14832853197)) (node (lf 3162395) (lf 891802891139465252) (lf 3162395) (lf 3162395))) (node (node (lf 10773348923200854310916) (lf 9150485864056349065240) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 97926090784102505085681668) (lf 9150639015030982262860) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 65427989127239) (lf 130849266024460) (lf 65427989127239) (lf 65427989127239)) (node (lf 3375425) (lf 999895880608333872) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4630683653) (lf 12482723847) (lf 4630683653) (lf 4630683653)) (node (lf 7449600047) (lf 7896071249239915102252) (lf 7449600047) (lf 7449600047)) (node (lf 1495239061920104460) (lf 16442277930) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 15638077617) (lf 720658406570197014) (lf 15638077617) (lf 15638077617))) (node (node (lf 47832447000599) (lf 119858981978166) (lf 47832447000599) (lf 47832447000599)) (node (lf 1515577) (lf 7896071254737473241142) (lf 1515577) (lf 1515577)) (node (lf 122609976631495) (lf 6125039683181291503624) (lf 122609976631495) (lf 122609976631495)) (node (lf 16510730462) (lf 108856617779226) (lf 16510730462) (lf 16510730462))) (node (node (lf 1279039888305586188) (lf 6346382606463792283672) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 11732417495893935505438) (lf 9150548936441364922432) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15101321435) (lf 81368826675212) (lf 15101321435) (lf 15101321435)) (node (lf 3227941) (lf 7674674288259443916838) (lf 3227941) (lf 3227941))) (node (node (lf 12416508069) (lf 8265123213309972791320) (lf 12416508069) (lf 12416508069)) (node (lf 56630151012419) (lf 8486511197877514797142) (lf 56630151012419) (lf 56630151012419)) (node (lf 1908841) (lf 114354578604044) (lf 1908841) (lf 1908841)) (node (lf 3195211) (lf 1044936275599638584) (lf 3195211) (lf 3195211)))) (node (node (node (lf 42333143932933) (lf 126454038577176) (lf 42333143932933) (lf 42333143932933)) (node (lf 12550840499) (lf 8412670155297269645356) (lf 12550840499) (lf 12550840499)) (node (lf 6375989323) (lf 1103503967650562116) (lf 6375989323) (lf 6375989323)) (node (lf 2007219) (lf 792716002755739670) (lf 2007219) (lf 2007219))) (node (node (lf 2214797335) (lf 136351925076026) (lf 2214797335) (lf 2214797335)) (node (lf 101717107974297) (lf 8265105215404137693238) (lf 101717107974297) (lf 101717107974297)) (node (lf 6510272537) (lf 7305658325498614562824) (lf 6510272537) (lf 6510272537)) (node (lf 3547567) (lf 8560118000500578123808) (lf 3547567) (lf 3547567))) (node (node (lf 6375596055) (lf 6715425574329711493144) (lf 6375596055) (lf 6375596055)) (node (lf 4362543153) (lf 7896161336625625464904) (lf 4362543153) (lf 4362543153)) (node (lf 123709958095056) (lf 2818785292) (lf 123709958095056) (lf 123709958095056)) (node (lf 3522861) (lf 882802288551657514) (lf 3522861) (lf 3522861))) (node (node (lf 15637881009) (lf 7896017197248293535772) (lf 15637881009) (lf 15637881009)) (node (lf 40136939708425) (lf 1103478674856214536) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241481) (lf 792714901499101204) (lf 15638241481) (lf 15638241481)) (node (lf 3539285) (lf 8560226106682844512324) (lf 3539285) (lf 3539285)))) (node (node (node (lf 3288473613) (lf 128653330300956) (lf 3288473613) (lf 3288473613)) (node (lf 9002857885867424759956) (lf 8043600170231632674868) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14027432137) (lf 855758700151930888) (lf 14027432137) (lf 14027432137)) (node (lf 7986798679) (lf 882793492458504218) (lf 7986798679) (lf 7986798679))) (node (node (lf 101715094462613) (lf 123158724870216) (lf 101715094462613) (lf 101715094462613)) (node (lf 1531963) (lf 8412616119798322495546) (lf 1531963) (lf 1531963)) (node (lf 12691900407449786056728) (lf 792708306174345224) (lf 12691900407449786056728) (lf 12691900407449786056728)) (node (lf 3244303) (lf 855774093314965540) (lf 3244303) (lf 3244303))) (node (node (lf 123705863938201) (lf 7527136356769936703512) (lf 123705863938201) (lf 123705863938201)) (node (lf 869299194305052832) (lf 8486511190180933402696) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1603338648727339044) (lf 90162772344844) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3178809) (lf 1044943972181000234) (lf 3178809) (lf 3178809))) (node (node (lf 58827831861283) (lf 9150449837458353291292) (lf 58827831861283) (lf 58827831861283)) (node (lf 7047028745) (lf 16442277900) (lf 7047028745) (lf 7047028745)) (node (lf 130857723322594) (lf 738671705568083988) (lf 130857723322594) (lf 130857723322594)) (lf 3342687)))) (node (node (node (node (lf 286739) (lf 3342703) (lf 286739) (lf 286739)) (node (lf 129754989985965) (lf 9150620974244193681436) (lf 129754989985965) (lf 129754989985965)) (node (lf 58829979623499) (lf 1103478676735262756) (lf 58829979623499) (lf 58829979623499)) (node (lf 1648378493358686254) (lf 882786895791685652) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 83418980840614172431630340) (lf 112162266251316) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 135802102669463) (lf 8412670159695316156468) (lf 135802102669463) (lf 135802102669463)) (node (lf 1098999269653364932) (lf 8559964864919107715080) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 136905708437688) (lf 96761989693466) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 10404224882845128286226) (lf 136353804124246) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12685058221) (lf 9150503900445091135552) (lf 12685058221) (lf 12685058221)) (node (lf 15101304989) (lf 8560226073697495678984) (lf 15101304989) (lf 15101304989)) (node (lf 3293467) (lf 792724797103882278) (lf 3293467) (lf 3293467))) (node (node (lf 15369412773) (lf 7896161310237346398232) (lf 15369412773) (lf 15369412773)) (node (lf 125908377215173) (lf 8634040113371674230868) (lf 125908377215173) (lf 125908377215173)) (node (lf 108203214782563297027211302) (lf 855785088431357964) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3178821) (lf 7305766438277950718008) (lf 3178821) (lf 3178821)))) (node (node (node (lf 319495) (lf 98966247473176) (lf 319495) (lf 319495)) (node (lf 1369121227842879504) (lf 9150449846254446313516) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 130306155323589) (lf 1103496269726875696) (lf 130306155323589) (lf 130306155323589)) (node (lf 130857454665904) (lf 738672805079711766) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 118209782161559) (lf 128655075131446) (lf 118209782161559) (lf 118209782161559)) (node (lf 35737953558553) (lf 7527172402059630149686) (lf 35737953558553) (lf 35737953558553)) (node (lf 1108007568553951430) (lf 8560009900915381501960) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 991329) (lf 6789149504627947126816) (lf 991329) (lf 991329))) (node (node (lf 120957017759892) (lf 7895909108658213191704) (lf 120957017759892) (lf 120957017759892)) (node (lf 12953575611) (lf 8634058116775067467840) (lf 12953575611) (lf 12953575611)) (node (lf 1843297) (lf 1071938082556772364) (lf 1843297) (lf 1843297)) (node (lf 3211559) (lf 7305766428382346068006) (lf 3211559) (lf 3211559))) (node (node (lf 11879637129) (lf 9150593950447406153752) (lf 11879637129) (lf 11879637129)) (node (lf 98531217821732469624815622) (lf 9150621006130030886998) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13282196222757368004680) (lf 675621309711040532) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3457357) (lf 8781695115361749106744) (lf 3457357) (lf 3457357)))) (node (node (node (lf 9887797121270329483268) (lf 98966515908636) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 31339638579221) (lf 9150548925446248644652) (lf 31339638579221) (lf 31339638579221)) (node (lf 7449862223) (lf 1103503967784779846) (lf 7449862223) (lf 7449862223)) (node (lf 1859795) (lf 7305766419586253045782) (lf 1859795) (lf 1859795))) (node (node (lf 18143619751945) (lf 117660629778496) (lf 18143619751945) (lf 18143619751945)) (node (lf 12416639129) (lf 9150611981338590085174) (lf 12416639129) (lf 12416639129)) (node (lf 6510256201) (lf 792708304429465608) (lf 6510256201) (lf 6510256201)) (node (lf 3227913) (lf 7305793446681575456800) (lf 3227913) (lf 3227913))) (node (node (lf 53328528777241) (lf 7896017195049270280216) (lf 53328528777241) (lf 53328528777241)) (node (lf 106115691421881) (lf 9150539933640156676168) (lf 106115691421881) (lf 106115691421881)) (node (lf 1859683) (lf 107756703137804) (lf 1859683) (lf 1859683)) (node (lf 3260721) (lf 1071953475719790634) (lf 3260721) (lf 3260721))) (node (node (lf 1044936280432230564) (lf 7084369465202851627036) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 7047028807) (lf 134699301814280) (lf 7047028807) (lf 7047028807)) (node (lf 16712016073) (lf 81368826724372) (lf 16712016073) (lf 16712016073)) (node (lf 3293529) (lf 8560226107782356140102) (lf 3293529) (lf 3293529)))) (node (node (node (lf 5435957257) (lf 102266124582956) (lf 5435957257) (lf 5435957257)) (node (lf 1499191) (lf 7379562419573154644020) (lf 1499191) (lf 1499191)) (node (lf 1728595) (lf 5534689829625983565832) (lf 1728595) (lf 1728595)) (node (lf 16712130791) (lf 90162772344858) (lf 16712130791) (lf 16712130791))) (node (node (lf 88520954912905) (lf 116561923440716) (lf 88520954912905) (lf 88520954912905)) (node (lf 1414164371814629418) (lf 9150503897146556252218) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 50033349713947) (lf 8560117987306438590472) (lf 50033349713947) (lf 50033349713947)) (node (lf 3490067) (lf 1071946878649974820) (lf 3490067) (lf 3490067))) (node (node (lf 123156108116120) (lf 8265006119719660945432) (lf 123156108116120) (lf 123156108116120)) (node (lf 5033730115) (lf 8634112164368642523208) (lf 5033730115) (lf 5033730115)) (node (lf 130307766132933) (lf 91262283989004) (lf 130307766132933) (lf 130307766132933)) (node (lf 3359035) (lf 130849266286634) (lf 3359035) (lf 3359035))) (node (node (lf 10994736881380184383522) (lf 8265042150715703230492) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 128107132035271) (lf 1103478675661520916) (lf 128107132035271) (lf 128107132035271)) (node (lf 1941739) (lf 6789149498030877360148) (lf 1941739) (lf 1941739)) (lf 3457381)))) (node (node (node (node (lf 872488965) (lf 3473779) (lf 872488965) (lf 872488965)) (node (lf 3288719399) (lf 7822230229749414133804) (lf 3288719399) (lf 3288719399)) (node (lf 12175328519692063703115) (lf 1103483074916057126) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 16040943847) (lf 1044916484390338580) (lf 16040943847) (lf 16040943847))) (node (node (lf 117110136348821) (lf 123157382692916) (lf 117110136348821) (lf 117110136348821)) (node (lf 105015642742935) (lf 8265123228703135580212) (lf 105015642742935) (lf 105015642742935)) (node (lf 1098999269653250196) (lf 74769609474056) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2007261) (lf 101160036270106) (lf 2007261) (lf 2007261))) (node (node (lf 1286173) (lf 136354072559706) (lf 1286173) (lf 1286173)) (node (lf 1564735) (lf 8412670166292385923136) (lf 1564735) (lf 1564735)) (node (lf 1826911) (lf 738671705165299724) (lf 1826911) (lf 1826911)) (node (lf 3490077) (lf 91264431505446) (lf 3490077) (lf 3490077))) (node (node (lf 10846928735012479320070) (lf 8486457120597125791768) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 125358017413317) (lf 8412724220483030745172) (lf 125358017413317) (lf 125358017413317)) (node (lf 128108608413863) (lf 936849882931986444) (lf 128108608413863) (lf 128108608413863)) (node (lf 3342661) (lf 882806687000985656) (lf 3342661) (lf 3342661)))) (node (node (node (lf 79791760533807327459983364) (lf 109961363914776) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1450157) (lf 8265042159511796252716) (lf 1450157) (lf 1450157)) (node (lf 129757137731789) (lf 134702523039800) (lf 129757137731789) (lf 129757137731789)) (node (lf 974899) (lf 6789149499130388987926) (lf 974899) (lf 974899))) (node (node (lf 117659959230615) (lf 112162668904506) (lf 117659959230615) (lf 117659959230615)) (node (lf 66524816023605) (lf 8265042165009354391606) (lf 66524816023605) (lf 66524816023605)) (node (lf 1108007568553853078) (lf 7305649318299359805448) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3187075) (lf 87965896622112) (lf 3187075) (lf 3187075))) (node (node (lf 2214846491) (lf 9150287705672744402968) (lf 2214846491) (lf 2214846491)) (node (lf 1581121) (lf 8634085138372831739968) (lf 1581121) (lf 1581121)) (node (lf 53332689952801) (lf 82466190835724) (lf 53332689952801) (lf 53332689952801)) (node (lf 3326247) (lf 7674728331454972461094) (lf 3326247) (lf 3326247))) (node (node (lf 15637733513) (lf 6641602571436743295004) (lf 15637733513) (lf 15637733513)) (node (lf 15436677319) (lf 9150612004428334268512) (lf 15436677319) (lf 15436677319)) (node (lf 15638257893) (lf 7010438369321756573716) (lf 15638257893) (lf 15638257893)) (node (lf 3211601) (lf 1044939574134521918) (lf 3211601) (lf 3211601)))) (node (node (node (lf 385041) (lf 109961632350236) (lf 385041) (lf 385041)) (node (lf 1387137825643986964) (lf 9150593961442522431532) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 53331750412365) (lf 675614712372756488) (lf 53331750412365) (lf 53331750412365)) (node (lf 2040053) (lf 7674728322658879438870) (lf 2040053) (lf 2040053))) (node (node (lf 1677893641) (lf 125357211287616) (lf 1677893641) (lf 1677893641)) (node (lf 106115288703129) (lf 8043645209526441345082) (lf 106115288703129) (lf 106115288703129)) (node (lf 5704851481) (lf 74771757088776) (lf 5704851481) (lf 5704851481)) (node (lf 3178765) (lf 8560226086891635212320) (lf 3178765) (lf 3178765))) (node (node (lf 53330676293649) (lf 7084369463003828371480) (lf 53330676293649) (lf 53330676293649)) (node (lf 106115691389089) (lf 8486466154184659615816) (lf 106115691389089) (lf 106115691389089)) (node (lf 6913024067) (lf 738678302235164684) (lf 6913024067) (lf 6913024067)) (node (lf 3424565) (lf 1044936275599491114) (lf 3424565) (lf 3424565))) (node (node (lf 1044936280432214152) (lf 7084387479601361141788) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 57729796874309) (lf 1103512759717183496) (lf 57729796874309) (lf 57729796874309)) (node (lf 1925227) (lf 6493974571253223391252) (lf 1925227) (lf 1925227)) (lf 3473755))) (node (node (node (lf 1543675923) (lf 116559775957036) (lf 1543675923) (lf 1543675923)) (node (lf 31339772698647) (lf 8043645206227906461748) (lf 31339772698647) (lf 31339772698647)) (node (lf 6107619411) (lf 6789068426640514777096) (lf 6107619411) (lf 6107619411)) (node (lf 2023639) (lf 828753594659684378) (lf 2023639) (lf 2023639))) (node (node (lf 720660063086346376) (lf 125358016593996) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 104466222637234) (lf 8265105217603160948794) (lf 104466222637234) (lf 104466222637234)) (node (lf 1558295504352788506) (lf 7305793433487435923464) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3277077) (lf 7010591500505180471332) (lf 3277077) (lf 3277077))) (node (node (lf 2617548835) (lf 9150449835259330035736) (lf 2617548835) (lf 2617548835)) (node (lf 1613893) (lf 8265096220299510841420) (lf 1613893) (lf 1613893)) (node (lf 9003074085041039229092) (lf 91264431472652) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3506491) (lf 7305766433879904206896) (lf 3506491) (lf 3506491))) (node (node (lf 26941055131661) (lf 9150503880653881835548) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912455598217) (lf 1103509461987557396) (lf 114912455598217) (lf 114912455598217)) (node (lf 1941733) (lf 855765297221943316) (lf 1941733) (lf 1941733)) (lf 3178857)))) (node (node (node (node (lf 1409392645) (lf 3187075) (lf 1409392645) (lf 1409392645)) (node (lf 4228243499) (lf 7084387488397454164012) (lf 4228243499) (lf 4228243499)) (node (lf 44535388921869) (lf 134701985955882) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040927441) (lf 828744798566563862) (lf 16040927441) (lf 16040927441))) (node (node (lf 116560313417877) (lf 102266795671606) (lf 116560313417877) (lf 116560313417877)) (node (lf 9076653869361651925142) (lf 8264979114614571089974) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6376054807) (lf 882780298318921736) (lf 6376054807) (lf 6376054807)) (node (lf 1810621) (lf 104458571202586) (lf 1810621) (lf 1810621))) (node (node (lf 18143888187405) (lf 136354743648356) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738356211759) (lf 8043744292016778559552) (lf 35738356211759) (lf 35738356211759)) (node (lf 105784551419033653416149022) (lf 828743699054886924) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3244321) (lf 7010591501604692099110) (lf 3244321) (lf 3244321))) (node (node (lf 88859811120685952352403462) (lf 8265105198911463276568) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 56629748359235) (lf 9150621005030519259220) (lf 56629748359235) (lf 56629748359235)) (node (lf 9076870068535266394278) (lf 107757106135052) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3260743) (lf 8560181064089500958776) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13490135177) (lf 119856968712216) (lf 13490135177) (lf 13490135177)) (node (lf 3691421747) (lf 8265060173910305767468) (lf 3691421747) (lf 3691421747)) (node (lf 5436465223) (lf 1103512762938409016) (lf 5436465223) (lf 5436465223)) (node (lf 1666396739890462770) (lf 792716001010860054) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 13745439023113) (lf 123157785346106) (lf 13745439023113) (lf 13745439023113)) (node (lf 11511308769138242404376) (lf 8265060179407863906358) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 8120885333) (lf 6494001586253917896712) (lf 8120885333) (lf 8120885333)) (node (lf 3252619) (lf 7231952427191074488352) (lf 3252619) (lf 3252619))) (node (node (lf 2080595991) (lf 7822194189957278826520) (lf 2080595991) (lf 2080595991)) (node (lf 35738356162593) (lf 9150639008433912496192) (lf 35738356162593) (lf 35738356162593)) (node (lf 123710025212113) (lf 82468338319372) (lf 123710025212113) (lf 123710025212113)) (node (lf 3260715) (lf 1044926379994988582) (lf 3260715) (lf 3260715))) (node (node (lf 12416491657) (lf 8264916049926136627228) (lf 12416491657) (lf 12416491657)) (node (lf 1646665) (lf 1103464381204840456) (lf 1646665) (lf 1646665)) (node (lf 136904835915977) (lf 720657306387431444) (lf 136904835915977) (lf 136904835915977)) (node (lf 3375445) (lf 8560181070686570725444) (lf 3375445) (lf 3375445)))) (node (node (node (lf 647215) (lf 119857237147676) (lf 647215) (lf 647215)) (node (lf 103916265447589) (lf 7379517383576880857140) (lf 103916265447589) (lf 103916265447589)) (node (lf 12396644407632502292496) (lf 747672307484426248) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2023543) (lf 87963749056538) (lf 2023543) (lf 2023543))) (node (node (lf 3825475609) (lf 112163608428616) (lf 3825475609) (lf 3825475609)) (node (lf 16711688377) (lf 7822320309438543102010) (lf 16711688377) (lf 16711688377)) (node (lf 8120967193) (lf 1071931485487185928) (lf 8120967193) (lf 8120967193)) (node (lf 3293453) (lf 7010510435711887654948) (lf 3293453) (lf 3293453))) (node (node (lf 87046201075363972919820304) (lf 7896044216647034552344) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 106115557105825) (lf 8486484168583169130568) (lf 106115557105825) (lf 106115557105825)) (node (lf 128658297356515) (lf 882793492458504204) (lf 128658297356515) (lf 128658297356515)) (node (lf 3359031) (lf 107757106135082) (lf 3359031) (lf 3359031))) (node (node (lf 32438613270563) (lf 7896071240443822080028) (lf 32438613270563) (lf 32438613270563)) (node (lf 57729259970569) (lf 16442015756) (lf 57729259970569) (lf 57729259970569)) (node (lf 1630363545429098538) (lf 7305631310497920057364) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3211615))) (node (node (node (lf 1220629) (lf 125355869110316) (lf 1220629) (lf 1220629)) (node (lf 34638307581975) (lf 7822320306140008218676) (lf 34638307581975) (lf 34638307581975)) (node (lf 14698586323) (lf 675614712641273864) (lf 14698586323) (lf 14698586323)) (node (lf 16577650871) (lf 101158828195866) (lf 16577650871) (lf 16577650871))) (node (node (lf 828750302635262088) (lf 119860995244116) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12752216242) (lf 7822320312737077985344) (lf 12752216242) (lf 12752216242)) (node (lf 14765744338) (lf 7674737322161552801800) (lf 14765744338) (lf 14765744338)) (node (lf 3227927) (lf 855774094120435748) (lf 3227927) (lf 3227927))) (node (node (lf 1351717) (lf 8043681219631762702360) (lf 1351717) (lf 1351717)) (node (lf 55530505183301) (lf 9150566957436944203852) (lf 55530505183301) (lf 55530505183301)) (node (lf 57731273482279) (lf 107756703268876) (lf 57731273482279) (lf 57731273482279)) (node (lf 3244351) (lf 882802288954474544) (lf 3244351) (lf 3244351))) (node (node (lf 1351106279510458380) (lf 8265105201110486532124) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 936859236700815496) (lf 1103503964563554326) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15906676909) (lf 7010555462912068419604) (lf 15906676909) (lf 15906676909)) (lf 3441003))))) (node (node (node (node (node (lf 548869) (lf 3244399) (lf 548869) (lf 548869)) (node (lf 103365905588388) (lf 8486511165991677591580) (lf 103365905588388) (lf 103365905588388)) (node (lf 50033081294923) (lf 1103483074513403936) (lf 50033081294923) (lf 50033081294923)) (node (lf 1648378493627318318) (lf 8560117993903508357140) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 46732801187861) (lf 102266661453876) (lf 46732801187861) (lf 46732801187861)) (node (lf 93696104730988573316399126) (lf 9150503893848021368884) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1531270608053633044) (lf 7010438362724686807048) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 8121032761) (lf 127550328487962) (lf 8121032761) (lf 8121032761))) (node (node (lf 32437673615379) (lf 123159664394326) (lf 32437673615379) (lf 32437673615379)) (node (lf 12953559221) (lf 7896125303430559924288) (lf 12953559221) (lf 12953559221)) (node (lf 14832853149) (lf 999873890375778312) (lf 14832853149) (lf 14832853149)) (node (lf 3195163) (lf 936838887815856164) (lf 3195163) (lf 3195163))) (node (node (lf 10773348927598900822020) (lf 7896125281440327368728) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 97926681115943859833552900) (lf 8043744303011894837332) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 65427989127207) (lf 855780690384781324) (lf 65427989127207) (lf 65427989127207)) (node (lf 3440961) (lf 1044931877553127472) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4630814725) (lf 16643981319) (lf 4630814725) (lf 4630814725)) (node (lf 1450033) (lf 8043645201829859950636) (lf 1450033) (lf 1450033)) (node (lf 1495237412451287052) (lf 134705744511018) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 130857723298000) (lf 6789122477532624715798) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 84022336846697872777953286) (lf 123157516910646) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 35737953558581) (lf 8043645207327418089526) (lf 35737953558581) (lf 35737953558581)) (node (lf 118211661586583) (lf 6789122469836043321352) (lf 118211661586583) (lf 118211661586583)) (node (lf 16510730430) (lf 114354578604058) (lf 16510730430) (lf 16510730430))) (node (node (lf 103914654638229) (lf 7084252369413516525592) (lf 103914654638229) (lf 103914654638229)) (node (lf 11732417495893667069982) (lf 8265123235300205346880) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15101321431) (lf 936830091722391564) (lf 15101321431) (lf 15101321431)) (node (lf 3260709) (lf 8191183122324250886182) (lf 3260709) (lf 3260709))) (node (node (lf 11208532105) (lf 9150566928849641881624) (lf 11208532105) (lf 11208532105)) (node (lf 56630687948871) (lf 8634085150467459645526) (lf 56630687948871) (lf 56630687948871)) (node (lf 66527500755045) (lf 122052099522572) (lf 66527500755045) (lf 66527500755045)) (node (lf 3244363) (lf 1071957873766514744) (lf 3244363) (lf 3244363)))) (node (node (node (lf 42334217805837) (lf 128653061865496) (lf 42334217805837) (lf 42334217805837)) (node (lf 12550856883) (lf 8634031084182186917932) (lf 12550856883) (lf 12550856883)) (node (lf 7449731147) (lf 1103509465208782916) (lf 7449731147) (lf 7449731147)) (node (lf 2023651) (lf 7010591492808599076886) (lf 2023651) (lf 2023651))) (node (node (lf 31337759301641) (lf 109964048269376) (lf 31337759301641) (lf 31337759301641)) (node (lf 12953526455) (lf 9150548930943806783542) (lf 12953526455) (lf 12953526455)) (node (lf 8120885321) (lf 747672309900558344) (lf 8120885321) (lf 8120885321)) (node (lf 3383707) (lf 7305766425083811184672) (lf 3383707) (lf 3383707))) (node (node (lf 1318945) (lf 7084360455804573614104) (lf 1318945) (lf 1318945)) (node (lf 4362543137) (lf 8265096218100487585864) (lf 4362543137) (lf 4362543137)) (node (lf 123709958095008) (lf 96760244682764) (lf 123709958095008) (lf 123709958095008)) (node (lf 3178801) (lf 891809487940616234) (lf 3178801) (lf 3178801))) (node (node (lf 15637815433) (lf 8264952078723155656732) (lf 15637815433) (lf 15637815433)) (node (lf 5436416071) (lf 1103483072902791176) (lf 5436416071) (lf 5436416071)) (node (lf 1908965) (lf 828743699054936084) (lf 1908965) (lf 1908965)) (node (lf 3178841) (lf 8560289157077627813956) (lf 3178841) (lf 3178841)))) (node (node (node (lf 5435957261) (lf 136349911810076) (lf 5435957261) (lf 5435957261)) (node (lf 9002839869819446395028) (lf 8264961099116549947444) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101206733) (lf 891787497707765768) (lf 15101206733) (lf 15101206733)) (node (lf 7986798647) (lf 891800691847462938) (lf 7986798647) (lf 7986798647))) (node (node (lf 88520954929289) (lf 125357748158536) (lf 88520954929289) (lf 88520954929289)) (node (lf 34638576115739) (lf 8486403096093294919738) (lf 34638576115739) (lf 34638576115739)) (node (lf 12691900407449651839000) (lf 8781442887394336833544) (lf 12691900407449651839000) (lf 12691900407449651839000)) (node (lf 3260687) (lf 891802890870800420) (lf 3260687) (lf 3260687))) (node (node (lf 123708011454621) (lf 7822284261949826400280) (lf 123708011454621) (lf 123708011454621)) (node (lf 869299194036617376) (lf 8634085142770878251080) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1603336999258325028) (lf 855774093314916364) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3227961) (lf 114354578604074) (lf 3227961) (lf 3227961))) (node (node (lf 10994520702001000833058) (lf 7527172387765978988572) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 114912455614661) (lf 134705744510988) (lf 114912455614661) (lf 114912455614661)) (node (lf 15973843179) (lf 6789140490831622602772) (lf 15973843179) (lf 15973843179)) (lf 3514795)))) (node (node (node (node (lf 548883) (lf 3482023) (lf 548883) (lf 548883)) (node (lf 129754989961380) (lf 9150638988642703196188) (lf 129754989961380) (lf 129754989961380)) (node (lf 58829979639883) (lf 1103483074781839396) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040943847) (lf 7674728321559367811092) (lf 16040943847) (lf 16040943847))) (node (node (lf 99516339658901) (lf 116560312827956) (lf 99516339658901) (lf 99516339658901)) (node (lf 105015642841255) (lf 9150539922645040398388) (lf 105015642841255) (lf 105015642841255)) (node (lf 1098999269653364884) (lf 720650709317664776) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1121531563521933496) (lf 855785088431357978) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10404368998033204142098) (lf 123159932829786) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12685058205) (lf 7896161332227578953792) (lf 12685058205) (lf 12685058205)) (node (lf 14832804045) (lf 675621309442588684) (lf 14832804045) (lf 14832804045)) (node (lf 3326235) (lf 828753594659717158) (lf 3326235) (lf 3326235))) (node (node (lf 125906229502117) (lf 8043735262827291246616) (lf 125906229502117) (lf 125906229502117)) (node (lf 125908377247941) (lf 9150548947436481200212) (lf 125908377247941) (lf 125908377247941)) (node (lf 128108608643271) (lf 882806686598234124) (lf 128108608643271) (lf 128108608643271)) (node (lf 3195205) (lf 855785089236713528) (lf 3195205) (lf 3195205)))) (node (node (node (lf 581639) (lf 100065759117336) (lf 581639) (lf 581639)) (node (lf 11215908654132681342992) (lf 7527172396562072010796) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1062970472298815684) (lf 1103509463866605616) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 129757943038128) (lf 6493992586751244533782) (lf 129757943038128) (lf 129757943038128))) (node (node (lf 12215058583) (lf 136351656640566) (lf 12215058583) (lf 12215058583)) (node (lf 66524816023607) (lf 7822320307239519846454) (lf 66524816023607) (lf 66524816023607)) (node (lf 999917328870719638) (lf 6125057697579801018376) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 991297) (lf 7231871362397781671968) (lf 991297) (lf 991297))) (node (node (lf 120958896832669) (lf 8043483061248158040088) (lf 120958896832669) (lf 120958896832669)) (node (lf 12953575607) (lf 9150566950839874437184) (lf 12953575607) (lf 12953575607)) (node (lf 6510338129) (lf 82465117093900) (lf 6510338129) (lf 6510338129)) (node (lf 3227943) (lf 855775193632063526) (lf 3227943) (lf 3227943))) (node (node (lf 15637815463) (lf 9150611964845915668504) (lf 15637815463) (lf 15637815463)) (node (lf 98531217821735768226848774) (lf 9150639020528540401750) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1621361843598311496) (lf 5903633724897170210836) (lf 1621361843598311496) (lf 1621361843598311496)) (node (lf 3490125) (lf 882809985535868990) (lf 3490125) (lf 3490125)))) (node (node (node (lf 9887797121271134814221) (lf 100066027552796) (lf 9887797121271134814221) (lf 9887797121271134814221)) (node (lf 31339638464533) (lf 8265123224305089069100) (lf 31339638464533) (lf 31339638464533)) (node (lf 100949364644900102929465414) (lf 134705744511050) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1859763) (lf 855766397539041302) (lf 1859763) (lf 1859763))) (node (node (lf 31338296188949) (lf 119859653066816) (lf 31338296188949) (lf 31338296188949)) (node (lf 16711622839) (lf 9150620988537844842550) (lf 16711622839) (lf 16711622839)) (node (lf 8120967253) (lf 828737101985300488) (lf 8120967253) (lf 8120967253)) (node (lf 3260681) (lf 891800692116209696) (lf 3260681) (lf 3260681))) (node (node (lf 53328528777233) (lf 8264952076524132401176) (lf 53328528777233) (lf 53328528777233)) (node (lf 106115691421873) (lf 8043744296414825070664) (lf 106115691421873) (lf 106115691421873)) (node (lf 6913040483) (lf 108856348983308) (lf 6913040483) (lf 6913040483)) (node (lf 3309873) (lf 855785088431357994) (lf 3309873) (lf 3309873))) (node (node (lf 1044931881714614408) (lf 7379517370382741323804) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 4899528713) (lf 1103496267042521096) (lf 4899528713) (lf 4899528713)) (node (lf 2040041) (lf 6051252713483388846100) (lf 2040041) (lf 2040041)) (node (lf 3342681) (lf 8781695123058330501190) (lf 3342681) (lf 3342681)))) (node (node (node (lf 3288604689) (lf 105564659515436) (lf 3288604689) (lf 3288604689)) (node (lf 31339772796967) (lf 7527136372163099492404) (lf 31339772796967) (lf 31339772796967)) (node (lf 5839167571) (lf 666607513386516488) (lf 5839167571) (lf 5839167571)) (node (lf 16712130775) (lf 792723697592205338) (lf 16712130775) (lf 16712130775))) (node (node (lf 101715631349909) (lf 117661435084876) (lf 101715631349909) (lf 101715631349909)) (node (lf 1414164371814629402) (lf 7896161328929044070458) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1558297154224275530) (lf 8781478916191355863048) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3178773) (lf 7010555471708161441828) (lf 3178773) (lf 3178773))) (node (node (lf 123158188531868) (lf 8412580072309605793816) (lf 123158188531868) (lf 123158188531868)) (node (lf 6644342851) (lf 9150620998433449492552) (lf 6644342851) (lf 6644342851)) (node (lf 130307766132901) (lf 828753594659684364) (lf 130307766132901) (lf 130307766132901)) (node (lf 3391803) (lf 7305739412282139934768) (lf 3391803) (lf 3391803))) (node (node (lf 10994736881380318601250) (lf 8412616103305648078876) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 114912455614601) (lf 1103483073708097556) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906726117) (lf 747678906970325012) (lf 15906726117) (lf 15906726117)) (lf 3506533)))) (node (node (node (node (lf 1409359877) (lf 3539315) (lf 1409359877) (lf 1409359877)) (node (lf 4228259887) (lf 9150395803058917769260) (lf 4228259887) (lf 4228259887)) (node (lf 12175328519692063694914) (lf 1103489671985922086) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16040960233) (lf 720658405899059222) (lf 16040960233) (lf 16040960233))) (node (node (lf 98966516727957) (lf 125356405981236) (lf 98966516727957) (lf 98966516727957)) (node (lf 135802505322647) (lf 9150566944242804670516) (lf 135802505322647) (lf 135802505322647)) (node (lf 1761367) (lf 792708304429334536) (lf 1761367) (lf 1761367)) (node (lf 2007229) (lf 936849882931986458) (lf 2007229) (lf 2007229))) (node (node (lf 18143888236565) (lf 125359358771296) (lf 18143888236565) (lf 18143888236565)) (node (lf 35738356244535) (lf 8486457142587358347328) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332690034775) (lf 747678904554258444) (lf 53332690034775) (lf 53332690034775)) (node (lf 3522845) (lf 6789194543922755797030) (lf 3522845) (lf 3522845))) (node (node (lf 10847144907794593103878) (lf 8634031073187070640152) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 125358554284229) (lf 8634085149367948017748) (lf 125358554284229) (lf 125358554284229)) (node (lf 131407143526599) (lf 1044936275599491084) (lf 131407143526599) (lf 131407143526599)) (node (lf 3162439) (lf 7674728341350577111096) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9740205138888510980100) (lf 112160387203096) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12953460909) (lf 8486403088396713525292) (lf 12953460909) (lf 12953460909)) (node (lf 129757137707204) (lf 1103496270263746616) (lf 129757137707204) (lf 129757137707204)) (node (lf 811091) (lf 7010510428015306260502) (lf 811091) (lf 811091))) (node (node (lf 14362787991) (lf 116560715481146) (lf 14362787991) (lf 14362787991)) (node (lf 66524279119897) (lf 8486403093894271664182) (lf 66524279119897) (lf 66524279119897)) (node (lf 9076798001593970114710) (lf 738665110645800968) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3195139) (lf 792721500313878560) (lf 3195139) (lf 3195139))) (node (node (lf 2214846487) (lf 6641602569237720039448) (lf 2214846487) (lf 2214846487)) (node (lf 35738356228145) (lf 9150593972437638709312) (lf 35738356228145) (lf 35738356228145)) (node (lf 794705) (lf 792716001010696204) (lf 794705) (lf 794705)) (node (lf 3162411) (lf 891803990651093030) (lf 3162411) (lf 3162411))) (node (node (lf 12416589989) (lf 7084324429206577840156) (lf 12416589989) (lf 12416589989)) (node (lf 126458200129735) (lf 9150639026026098540640) (lf 126458200129735) (lf 126458200129735)) (node (lf 16712016103) (lf 7305586274501646270484) (lf 16712016103) (lf 16712016103)) (node (lf 3244369) (lf 1071961172301398078) (lf 3244369) (lf 3244369)))) (node (node (node (lf 647185) (lf 112160655638556) (lf 647185) (lf 647185)) (node (lf 1387139475112755220) (lf 9150611975841031946284) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 53331750395977) (lf 74768535617544) (lf 53331750395977) (lf 53331750395977)) (node (lf 2007269) (lf 936831191234461718) (lf 2007269) (lf 2007269))) (node (node (lf 3825410069) (lf 126456722931776) (lf 3825410069) (lf 3825410069)) (node (lf 12416622745) (lf 8265006138411358617658) (lf 12416622745) (lf 12416622745)) (node (lf 8120868889) (lf 936823494652805128) (lf 8120868889) (lf 8120868889)) (node (lf 3195149) (lf 8560289137286418513952) (lf 3195149) (lf 3195149))) (node (node (lf 87045020344130017658339344) (lf 8264961083723387158552) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 106115691323553) (lf 8634040106774604464200) (lf 106115691323553) (lf 106115691323553)) (node (lf 15504023779) (lf 87963749056524) (lf 15504023779) (lf 15504023779)) (node (lf 3473717) (lf 891817184522125354) (lf 3473717) (lf 3473717))) (node (node (lf 25841543503907) (lf 7896044218846057807900) (lf 25841543503907) (lf 25841543503907)) (node (lf 44535120437257) (lf 16441884684) (lf 44535120437257) (lf 44535120437257)) (node (lf 61030076604459) (lf 6789122476433113088020) (lf 61030076604459) (lf 61030076604459)) (lf 3490139))) (node (node (node (lf 1812111379) (lf 117659287601196) (lf 1812111379) (lf 1812111379)) (node (lf 65424767508519) (lf 8265006135112823734324) (lf 65424767508519) (lf 65424767508519)) (node (lf 6107586627) (lf 7305577260705321746440) (lf 6107586627) (lf 6107586627)) (node (lf 2023607) (lf 855775192826560538) (lf 2023607) (lf 2023607))) (node (node (lf 828750302635278484) (lf 128656551526476) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 104466222637234) (lf 9150548933142830039098) (lf 104466222637234) (lf 104466222637234)) (node (lf 122060556427474) (lf 7674728314962298044424) (lf 122060556427474) (lf 122060556427474)) (node (lf 3293461) (lf 7305739405685070168100) (lf 3293461) (lf 3293461))) (node (node (lf 2885984291) (lf 7527172385566955733016) (lf 2885984291) (lf 2885984291)) (node (lf 46734412128323) (lf 9150539935839179931724) (lf 46734412128323) (lf 46734412128323)) (node (lf 9003074085041038983332) (lf 96760244813836) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3522875) (lf 855780691190202416) (lf 3522875) (lf 3522875))) (node (node (lf 24741897609229) (lf 8265096193911231774748) (lf 24741897609229) (lf 24741897609229)) (node (lf 128106595131529) (lf 1103483073842315286) (lf 128106595131529) (lf 128106595131529)) (node (lf 1941709) (lf 891794094777778196) (lf 1941709) (lf 1941709)) (lf 3309929)))) (node (node (node (node (lf 2483134469) (lf 3219847) (lf 2483134469) (lf 2483134469)) (node (lf 7449468971) (lf 8264979109117012951084) (lf 7449468971) (lf 7449468971)) (node (lf 42336231399437) (lf 134702522892330) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040927409) (lf 855766396733440022) (lf 16040927409) (lf 16040927409))) (node (node (lf 954862087519273109) (lf 105565330604086) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 9076626847213796245654) (lf 9150422830154240180278) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5839052823) (lf 891787497707880456) (lf 5839052823) (lf 5839052823)) (node (lf 134156258083004) (lf 1044939574134423578) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 1279039888305635348) (lf 128658296356966) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 34638576148527) (lf 8265105220901695832128) (lf 34638576148527) (lf 34638576148527)) (node (lf 12913153249393488019486) (lf 855765297221763084) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3277089) (lf 7231952430489609371686) (lf 3277089) (lf 3277089))) (node (node (lf 15503646887) (lf 8412679151501408124952) (lf 15503646887) (lf 15503646887)) (node (lf 56630151028807) (lf 9150639019429028773972) (lf 56630151028807) (lf 56630151028807)) (node (lf 8781695141208057757862) (lf 936856480001851404) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3293511) (lf 8781541992974418231352) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13423018121) (lf 1008889885857349639) (lf 13423018121) (lf 13423018121)) (node (lf 3959857203) (lf 9150503889449974857772) (lf 3959857203) (lf 3959857203)) (node (lf 6376005711) (lf 1103490773510832196) (lf 6376005711) (lf 6376005711)) (node (lf 2023669) (lf 855766396733571094) (lf 2023669) (lf 2023669))) (node (node (lf 1677910037) (lf 125356808634426) (lf 1677910037) (lf 1677910037)) (node (lf 11511308769138242387992) (lf 9150503894947532996662) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 5839167513) (lf 6789149491433807593480) (lf 5839167513) (lf 5839167513)) (node (lf 3293443) (lf 7305739403486046912544) (lf 3293443) (lf 3293443))) (node (node (lf 4228112411) (lf 7895981166252251250712) (lf 4228112411) (lf 4228112411)) (node (lf 4362592305) (lf 7896125307828606435400) (lf 4362592305) (lf 4362592305)) (node (lf 123710025212065) (lf 87963077918732) (lf 123710025212065) (lf 123710025212065)) (node (lf 3309867) (lf 1071947978161864742) (lf 3309867) (lf 3309867))) (node (node (lf 15637880997) (lf 9150359765465805717532) (lf 15637880997) (lf 15637880997)) (node (lf 44535120453701) (lf 134699301421064) (lf 44535120453701) (lf 44535120453701)) (node (lf 16712016103) (lf 738671705165348884) (lf 16712016103) (lf 16712016103)) (node (lf 3424597) (lf 936856480001900612) (lf 3424597) (lf 3424597)))) (node (node (node (lf 9961593105864873607174) (lf 123155772080156) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 103916265447573) (lf 7527091336166825705524) (lf 103916265447573) (lf 103916265447573)) (node (lf 12396644407632502259728) (lf 74769609359368) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8121147495) (lf 792721498568917018) (lf 8121147495) (lf 8121147495))) (node (node (lf 3825410057) (lf 116561655005256) (lf 3825410057) (lf 3825410057)) (node (lf 136902151184537) (lf 7896107285733515526202) (lf 136902151184537) (lf 136902151184537)) (node (lf 8120770585) (lf 6789194527430081380360) (lf 8120770585) (lf 8120770585)) (node (lf 3326221) (lf 747687703063347236) (lf 3326221) (lf 3326221))) (node (node (lf 87046201075363972919787536) (lf 8264979098121896673304) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 106115288670369) (lf 8634058121173113978952) (lf 106115288670369) (lf 106115288670369)) (node (lf 1876069) (lf 891800691847462924) (lf 1876069) (lf 1876069)) (node (lf 3408183) (lf 936856480001851434) (lf 3408183) (lf 3408183))) (node (node (lf 58826892337187) (lf 8265006121918684200988) (lf 58826892337187) (lf 58826892337187)) (node (lf 7047094345) (lf 134701985955852) (lf 7047094345) (lf 7047094345)) (node (lf 1630363545428901930) (lf 720657309206052884) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3244383))) (node (node (node (lf 29139004497941) (lf 126455380754476) (lf 29139004497941) (lf 29139004497941)) (node (lf 65425170161703) (lf 7896107282434980642868) (lf 65425170161703) (lf 65425170161703)) (node (lf 14698602707) (lf 5903633718300100444168) (lf 14698602707) (lf 14698602707)) (node (lf 2039929) (lf 104457765732378) (lf 2039929) (lf 2039929))) (node (node (lf 17044376608787) (lf 123159530176596) (lf 17044376608787) (lf 17044376608787)) (node (lf 12953559227) (lf 7896107289032050409536) (lf 12953559227) (lf 12953559227)) (node (lf 14899962066) (lf 8191246156226359771144) (lf 14899962066) (lf 14899962066)) (node (lf 3277079) (lf 7305793448880598712356) (lf 3277079) (lf 3277079))) (node (node (lf 55528894275619) (lf 8265042148516679974936) (lf 55528894275619) (lf 55528894275619)) (node (lf 55531042054213) (lf 8486511192379956658252) (lf 55531042054213) (lf 55531042054213)) (node (lf 65428391796839) (lf 108856349114380) (lf 65428391796839) (lf 65428391796839)) (node (lf 3277119) (lf 7674728336952530599984) (lf 3277119) (lf 3277119))) (node (node (lf 1351104630041640972) (lf 8412679153700431380508) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 8560226109437932765320) (lf 1103509462121775126) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906480301) (lf 792714903244111892) (lf 15906480301) (lf 15906480301)) (lf 3457387))))))
set_option maxRecDepth 524288 in
private def p33008 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15e41dd8f80a23f0884016911f05d205e485cc1ef21721cea88fc221027e447c720510d9e5e3ddc7ac8cf31b3208540bc806b219b07d484fd09f03d11cce8868733217b39e47468d511d0600b411081f521791cce886813f219a04fc11087331e923914174817900f2044c84bc70b03dd1cce110813f212e01e4399911f99aa01ac88ec0c920b91cce110802d027e0ba43995097844200b47208d3d05d2413c0fa909703d544368868e7904fa3882886c13f21d2433678d8f151c7235d410b82e900f207d408981eb0e17433438550e9844209f47228c8b1c8234f403582e902f207d484f81ee8f031f8c3c050d9844200b409f910d21d11cce827811321b21cca88dc69d06c1446609e827520b9445e7a483371ea544568898e3904e63c8a889c27d04e239223d4c7830f5110be232842e8e0b207438250c5842a019482781f5218944462dd8628a15b42b40f74197805a065a373c6e700bd437e01690dea0ef41dc026510f82ea0652886d0b90ef91bd640486f4a0e700a4839510b867a055a884c469220f174431751058f2e1b2287fc11502d541e683c805ea0f7086c82747a5903e1e923cdc2390c5d1b9602f907b01511b8602f86e10dca207440c86c90f3643fc1d4510387ae116201dc03b2203429c0af50ff800e00da87ec33f045543ee13e905ca1f307bc006810ca1ef005402650f5a14a1cea35ec06b08861af2879c7b308b51bae375805ea1e3017c370881d0d9200da877c029018202a235ec3d100521af2876c6e100bd43ae8288196a18b01248628732a1cb00a487250e985d20c8a873c0290075439600c8032a1c70304034821520b943863588158a10b0cf4118505d805242143f18733032a0034002905ca10b00a43688701210941e683c819a8eff20243bf506180be41840af50df80f204f4174827d021a029c86ed07d0e114196009805f20ca1ada86dc7e30e7d1e4640c87908f431e0c3d050d98fc61c3283bd07700bd435e371805ea1ab429c0ab50d380520184024803521a3429436c40a780f2029a410c2e903cd1dbe410876ea19f41f438e50cd90121cf2865c1e921930124863c73f218b1f8c36e50c382d2152a860d07d0e751ba6374805ea17f08fc1295017847e0bba39bc737202e08aa85ec1792133426482750bb858e0d8285cc8190e5e413a85bc1a3053542d611f8250a167041485050b1851602ba857c0f306aa05aa850c23f214142b602f90650e7142ae40e8736a153206439750a78e3a429640c86cca13b00b484e50a38e8e08c2850c25120760bba3b6c8230ed9427e39c907f0459427600b80328daf207c36b504ba09608b2815c63d20561fa284dc02d02f2422484cc1e9212f1cb484ac81f0e7141e683c872ea12700b484450778dc2207436a46c380ca07e411646c18f42017c36186ea8d6b1cac39986b50d821b243cf9076a1231b9402f46bd80be1b8437286b50d7a1b243cd9077a0ee00da847c05f07561b94846c8190f35422e39987e30f3d42260bc8196a10f00ac00a8061018e41ca842c0330006029a841c0490456420636b907f903e1d2283ec8190df941ee37e907990321b923a7c6c10e9d41de00383aaa0eb207437c46b980561ae2839c0332093017c82486c8a0e32024385506f87ce0e5282cd0590e5541b609e80a6a0d70d0c1155069903a1caa833c81f0e0d1e5e40e8796a0cb207c37150638e32056282ac05f20aa1ba2830d0490e311ae603c805f0dc21b8c37286b50d721af438c87070dfa056408785170151417e37f88090e614176053803320b71be482cc81d0d91415e38d86f1903e1bc2815c82310213f667ec902b0ff941560ca90538d821cca828c73300be1b04374504f82f20652826c22b2097017c3a39049903a1b82823c6130d4d1d8e32c83890a1e1232362c6c50ec540ee81d876c8d1b196434645bd8caa16f43445045815a0a7a821c105023d410632d824304c940fe338865505961a323aec8230eb940f632c847b0a220244247503b90461d4a81cc0a5050940be32a866b205d204e409863c8e271c4c3dfc81b0f7d1f463e888230e211a2e32a85cf0d151b1e36387d109dd40de27882ef206b1f5c3f38774a067208c3e850298caa40a2818c655205f173c34445cd8caa1734344502d8c7a1f4c815c81b102540a62db8688a04f1c4c3aac81b0ea9409630b869ea0470c2c34f50218cae15cc34c848ca03f0cb417b501d84b6025a80dc0e1012d40668058d0d079a33f280bc81d0e8d405618182faa02719d42595011895614aa117c217045e0c943a3900f903a1de2806c3090d3d402e1ef83c71a0140062959001096540261da86790765401e076803e8003001c0018001087a0f1c24f83a9015240163ce859390121bfa2c7c3b50b1e164c32950038602091413150018cea14aa7ffc6890cda19bc1dd4ffd81ce05aa7fdc6470c9a12c27fcc66d0d1d3fde21d845c9feb039c0b647db903a1f6a7f9c50b08711a4632a86909fe31954335868c896b11643cb881d0f6512be25a8649095d3fbe2a1869e9fdb14f434f4feb896212bc33c8fe987ce0ed27f3c3ef07693f961fa803e9fc70fbc1d94fe18a261a7a2efc40d0bbd3f7e285869e9fbb194432482cd033e0a7a7edc40d09e93f662a8863c9faf090418b82ec9fab145c23a84ee9fa73f4c26184c716053f4e57f84d9163d) (ReplayFast.packedGroup 6 0x20743d147778f121dda3adc7890eb51d163c487448e2f1e2438b407b8fce01ea3ebc7e70fad1f0e3f387c28f5f1f9c3d747158fce1c521b9c80f06e51fe640787fe8f5b203c3d647ed901e1fb235fc8230d7d1fde41187fa8f071e0c40647e58f061fe23f1c7830fc91f3e3c187ce8f771e0c3dd47958f061e523f0c7e310151f2e3f187f68ed71f8c3b547298fc61ca23d8c8090fc11e3e40487ca8ed320243b4471f90121c7a35bc81f0d6d1e2e40f878e8c7b205c31e46ed902a18f235fc8110c79113e3d8844e86e71e2c1b9407b8dda01ea009c6bf00251aee35d80128d6f1adc00946b38d66004a39cc06900521ce2836c2e9027e08741915029805a41ea801c079005641b27fcc26101de025a3bcc135211116f633685bc8d1b19bc34647498caa3fe22bac6570ae9099e32d826684d3196c13446898caa1a22247c659091d15ce32b85728aef195c2bb44958cb21252248c6590921123632c848c8927196424942658cb60992135c65b04d5098e32d82628d1f1954347473f81ca42c20cec66d205104b632d900280bf017c0968f2f1eee3a747ac821502f20674764806f1b3207d408c81e90e7e1f8c36e8049002a007c6798efd037a3e3c1a187378e6e07a2397c13506921de20cecf5902f23a747bb8215227a38246cc806503ea007408d90ca825b017c096819d1d1a3c6c7a4813f04420ba40bc81ef0e761cfc40c87e30e5e1c348918f710d9a3adc8448dff0df3039405746cd81d202ba0cec2170d9a067473c8d511d0639a40fa81790e91067609f86f9005a067466a8d811d6a01ac00a833d0232036c39cd0d5006506760ce80ae8df3085c78a8cc71d6235d4174806b023200540fa86f88d9b085c89e86cd1bf23a0c78a8cd5027e01ac05780b901d242747a991170d9209c439c46cda27a085c89d8dcd1cf232846a8817903ea07a439d88190d9a44dc05c80aea27744f410b813f05d21c2c0bc81ef0e76206405780b901d244ea89fcc79023631a2385cd751bde07d403b811b03d61c2c086513d81c202ba844c077022e043201dc53907c200ea3bcc06b019a045c86a909c8e871b2439cc81d0ef20c9a1cec80f0e8506760bc8217027e0ba41ce81ef0e761ce440c881f0e5e1dec891908901ca0674760508985d204fc10b913c873b085c0bc82e903de1cec40c872f0d9a1aec01680772192045c655806b002e422400980370af20e741de83b51d9d44f60ce8dde8e0f1c1c0ab513b842e1b34397912319d644dc7025123805a448a89bc06b2139443e2ac85e8a17b1a7c2fd82d30321413e1848208939b17ec34f412d80be04b47468f1b1e920ba4016822102f207bc39d88190e5e362484c8eb700c6046489381f71de206f482782711ee104b602f90bd221e3a0c84c8eb5067a360408c913b1ea60d9c13889cd226e038c095c12d0d3a04aa89dc0eb015d44e60de8ee8a26f03744aa5135887e11247b383ef1ec544ce2428966a26312ac7b1512f9ec60fac7ae51258cde1a22887c21702f242648878d511cd207d43a4c1e90e72207c3a4910ca21f05e410b82e903de449439d88190e5e00b410b910f209e07d4896c2711b2544ae8958119022e3492895cd610236377a892c179224a07d40f99129837a35a2892c0eb042e0ba40f78739103e1d2439d88190e4a44346b08065224a449e17481ef0e7e1f8c36e90c900060122886c2172219449608a8d610236377c04b824b04c23aac00f8182a24709c4827511f9d82045c702510f8e72207c3a4873b10321cbc0168217209e09c4760910d80de0cf411550f983d21ce439f881f0fc61d2436e822b00920cd487f50e983ea07cc6b4477d8e5e20643be8326a19304fc1749097a12e043285ec2171e2a39e409f82e921323ac40378d7503ea04640f5873f0fc61b7438690bc8e0f1c7c38d8809103e1cf438390f8a0ff41fc39c509981ce02ba37cd0c903d5017e02f86f91e5e3ddc7ac8d99042a05e40fa81e90e72207c3a490988df31be47468f1b1e92391409f82e9044205e437fc27d065307bc39c881f0ef60ca237cc2170dfa1bfc7418e411b0209f43958ee9037a3d4c06586f88e570194016817503f20654395881d21731d1c11646ff842e05e437f8e211a7a0ba40f78739103e1d2485c50bd8092000c08650b983ea4266032822c8dff09f40bc802d042e1bfc6a881f521311bfe13e8179005a085c17490b88dfb085c78a8e791c7235d409f82e900f201940fa81eb0e721cfc40f87e30e921c3408681150232046c7588def01da08ac19a816a8df309f405386f90dfe207440487650e6200b410b86fd1ea6445c15e819502ea3ba40e087338d0e3daa37ec02d037a443c77440a7827e00b413e80a68dc71504295419d867a0c9202fd10d0e66067488a90bd1e363c546638e791c7235d410b82e9005201ac09f8079002a07d40f5873b0e721cfc40c881f0fc61b3437e86e30ef61b7402481150232046c7588def01de017c79d90e9066a05cc2a08f3901920f8401a50e9842e0c9202fc06b0052085c02f851b019202a285ec27d21d238820ced10d217a443409f819d1e363c546638e391aea085c174802903ea07ac39d88190dfa0324053419d827e00b4110911f19ca3d247228d8905d205e403c8061002a07bc39d87391032207c35d86fd0e5e1b8c00980ab033a017c890c3a5092e)) (q (ReplayFast.packedGroup 6 0x1e846d0858906d60eaa8b1c06500e636940bc821321d235a40f4873b2152065413691631b2645443be913d1a49458e1aa90af01e605c48a48469200d45863058d0aa2bf3e848928e56a2b719d4352514f8e8605e402f914f22af454c6b0514f82f200b4109914f18d207d440481e90af21cec86d907d21521b740ca826d041644f4645813d00f202a43748497074e0eec67d420b98d244fc1058c78a29f084c8a7900701da0ef48a381bd0382455c093915b03ea364c8a88da9229a02c43989069092e1e3c3a38231066a05c4296915d8d0e13928adc82b21d6211a8abc0ed02f2084c0b583350e6e07d46c99151227a406c8a6826d0496455639887690575453e1099147037a455401f914f0382455c0fa9151229a41a43a38231066a05c428681310d364566234862ea29b05e48a6515782f2084c0f487370e760cd4854914904da06528aac17901ce45448a9c1f521fd45466c991251a79453e0de8179042605ac19a873703ea364c8928d3d04621d2c854914d832a452e1369098a29305c42868131060a0cca8a3c179228b43a487f5143a0f61cdc0fa8d6884170074024420784161a6c10351419d824494714513b88ca18ba89cc3e9072d449e2c483aea24b09d488bd02920be400a87fc213213d1d0e3a18eb100de017c87f8cc71aea07d408c801521fa01241a186d91e46429488b80331bde030439f8e38a247429401946c58d8a18f288ec177003243d60f490f50065445e09a8117019a005c881c3490e7143fe3a18eb100de084c6ba81f50232427476f90fd068606f479150fd83ea084c84180050e6d43ae2f9820ca13b007c0bb90caa0f707cc0bb87368e871d0c02f481f811612ec05447439aea01940fa821320f63b7c3a18def0236007484180490db2429484e881f198d42766ba8def003a019408d80490db241f4379833500ee06f4791909d0172039c04490b99c720a9c801509d837a3c8c0b5817103821434098830f06221a444348883056e20aa3a1cd7500ca07d4109909d1e4642e466380150e8602e401990e3a1d61b423a1c06503ea438c19a8742a10f04f484390ef887e110479d86a31e7d1d0e00a816b022a01243a186d8a1c7005403281f5042608ac3a58743a14a1d0a85cc06503ea084c07690e302d6045485c90ab03d20014876c0490dba43ae3a7822ca173019485c50e3a0f63b7c0e08f3d01da3c8c03281f504260cd439b800521060454348809703121a1c441509d9aea41ec76f83550e7e03bc0de8e39198e005403281f502d6045402486d9214a0324019507b80ca07d482dc21302ee427a7fcc03320b6400a7bbc6750a4e1a92409c75d0ea51df610981f300461bf60bb824f03d2060c144c7250e75017e02f826d0dfa0a247bb42a1823641e2144c6fd05120a847ac877d1ea6360475a8e830232019409f80dd067a055c390874f10251df66c08eb5067a3a0c08c813f0efa335400a80db0e711df66c08eb5067a3a0c08c91390adf0854032801f03f2420a144c05f0dfa0a847418d81213a01947ac826d0efa335400a82891ea615bc82986d10e87037c019456f9eb2360484e8cd50512445c00a8065184a0854136819502ea3ba47fc908303e21d0c6fc80e1016219f414d825b203a0644093812903a615bc34f4ff9822a046c6fc80e1203a0cfe83d80b085130054032813f042a00b4144872d20a61b5c36886e9006e0ef419f8ee91ff2012c20c84531ece11ac2a08f6907ca11347b5861d1ed90cfe03290690e8e08540fc90fc851303a410a826d032a05d47748ff9067e0a24146801500ca309410a826d210607c43a18df904c202c40c8809b058e11ec329855911b11d0e00a8065042a04fc3a1881e9ff3045408d8ff91bf11df60328e831eb204fc10a802d01ce432477481bd007e445c0e08f6b21aa3d8c2c4877d03354356118874701621f9c25591351ed143260328215003e05d40fc81950e5a41a436b8747009208ac08a83351ff942767ac82991c8209b409f909d19aa019410a911ca13b08540de872b1dd10a8637e8179042a017c13682a11aa207d484dc1e921131cec842d0a920510a860bc8215054207bc0f482e903ea36623bdc1ef212a1dea83dc67d053541e603b88169eef3ddc7468f49203308741748179201707bc150c73b2152065214cc2990c960a827ffcf6306d616240cd881da1160eaa3b3c2310e961d9c40e4823890a252a40ec0d70e171a1c15e46fd80be09b473c8f2f1e2a3c6c174821d027e35d438581f500ca07ac39e90db0efe1b748368335067a0cdc7588f2301de1bf4663801521fe012237ecd7500ca3c540fa8e790dfa06f47fe8edf022a05dc40e481f81aa00ca35cc1410d7100ee014803a8e6f084c39b481d843a449a40dc02d21d5206601690788d6b00bc35a4817843a432240ac06d2205204e10b9084902319547ff480f8b4a4062406c13721dd202e09b90e29013086c84d480587c2402a01bc029006d00ce0148032807300a401c4035805200d20cac02d03290eb601783ac875700bc1d543a9805e0ea21d7c02f075d06660168198833700b40cd40ab805602aa054c02b01511ffe32a91248ff7206c40947f390361fca3b0c81b0ec11fae40d87ea8d77206435d47c990321f223b3c8190ecd1c9640c87248de7206437947e7903a43b2359c81d0d651e8e40e88048f13) (ReplayFast.packedGroup 6 0x3adc09a80630a3233948c3801506f237fc39f91211c890de68c383788dbb438436745199b123c6c10d8e8d1d6e0464031844f037a3bc2227c1f7213901467a48e8d1b1201446728061002a113c6ff873f1c8a04f40649120889f03541bcc2a506f10e9e85286f320fa207c01a4379823601dc00a806102f2086c01680330d921b2c83490ab0d661bc4814909303d207bc333855503ee0bac8a6405186aa3d240bc821b005a36240de90af01e605c47788207022a143400f81f703d2427439d90db00ce1b747c180511fca0de480381c907de3e1c40485891f010de67be8e8d1bfe04c424a8077090a1a6c35d8a470bd20de42ac8a448077017c3a183a7007601bc7418179042a43346a8428180de047400e90ca8077146401d8d81050203340608df90e7e3902140c015023204d4881427b847e0bb201dc21502f200ec00a90f880771cbc692873f1a7a030488e8d69037e085403781351a7a01e4405827b050203046d4844f069200ea28cc06f0a32360466a8119037a427c00f8ee8a1db1084025509f842a06f477481f921d9146628c909f018a4514894811900de0d2487e5129a25201bc0be9146a1c31c7c870451980de146484f9171228b31a4645801d0e7e31e228cc179042a00b48a2807900de31a40fa81190a3207a28a2c17900de06f48a2509f82f201bc10a90f918d244a40bc821503e6427a87cc06f0232432e0fa90ca874f1d0c10a805f074e3a0c6a88e6902f207d403281e90e7642948c48ca1002a00cc05c90f8a31306f48578e71022a42721d3c74300be146c6c08eb5231233541d380c91c821cfc8c5c0d51bf10e9e8c48cd500ca08541d38e410afb0a2c36643a7802a00cc36586f10d9241d41aa802d054a04f403c8ff901521f9c140827b0afa3d9c1d3817b02ea462c6fc80ef02e2150424e8f68a317046c044808b04a211bc87f518980ca08540de90af1dd204540fc801f21d91d0e73c87431e2943868708156a24301e410d8179005a00cc364907520d21f9c35980a92242424a8c3c0cd018237fc39f8e44901b14e40ac43a7892e41a40cb8579074e0eec7b1457d888210fc24ccf6d0d463da2227c02d07ca439c364907520d21f9c4069093093a127c24c85830afa1fec22750cfa19e02a28c2c5891011460e25180aaa1e71f9c87951818eee18f28bfc4850115146609a873b0e7a425483e90710e3e435c087815909d214642968d070d4614ac6858497089602a467d84ab1915455e2f4855903211d1e077816a8a371d0c0bc874700d6146c8ab517b81aa34928bbc17920d242ac8a9c19503de43d613690e985ca0cca28dc74700d61d0c0bc821300be43a428d80b901c203bc8a881f5002a43d228dc17921f2146c8a9916b81be364a8a9c73f226f032469e451b82f243e40358213223a35a428d9151227a0a4413680b12052414c36890e7077a2f941f283cf1b523684253858e8a3700b41aa873f02d634f408a813d00f206fc6d483e521ce1b2483a870520d21f9c054810f2126146c2c18da70d4636aa874c74700d600c43a18179005a084c87480b922ee45ac0fa8d2522a2364c03b8017226e1b2436586d1214a41a485586b30de21d3c0ca909303de45ec6d291530af20e946d083b522fb0fb40e9517b80ee084c8bd9153a12204048a9517b8af20e9421f8da11b4e12ac1dd516b817245aa8bbc0b9042603a48b581f51a4a34f403b9137027a1b2483a90690152424c24b849f0af20eec6d0516b82f2084c40481e90af21cec852916aa1d3017c3a3874302f243e469290e904da40a482986d1226e45e405e828b1a7943a63a181790e8e017c87c90e922ee45e287cc06b042607d400a90f8a2f334940698d92a2ef0d548bc50e980be1d0c874917722f345240b5517780d605e419a873703ea02bc8a850e9854a0d540b8816b022a14348748131061e0b8c33581bf0d1145d60648e28a2e7143c34f516da0b240a28a6c089229a022a8b5c06b226e439c8b583e1079e384c7f48e10a2d701ac89b8033003638328a9c089054e08c28a7c57103a54476035821303e64472874c179005a084c87481f31bd201dc89b80170d921b2c83490ab0d661bc40ca909303de1554044808b0cce0bac8a6d0b508e643fe35f8752a1d301ac0bc8213223a07a46f4873b214a44da3a3c74302f2017c8a787471ac21df60fa806521fd1d1e05c82130e8e015c039806518d236947f28d9d21d2364c3be81c1007e36a41de83ef229a368439a858906d61e841d5477d9b2635a43be8d25200e0fe40e650e982f2084c0de90e91ad207a4013873b0e4a06142b081c91b511d1e0bc874722a631a23a3c0b9042645c48a3803f077a07043a391731fca0fbc8b581f51b52364c6ce8da1229a0dac06585890e6a34f43d0916d016145ae0bc8213101207a439b916b22d11d1e05c821322ea07d46d48d93229a1cd483487bb0fca1d1c1188335057205c42d7852d0b06117c6d5843f0d46369a8a6c179032a453413a8d3ca2eb05e487f517382f2084c6d28fa103ea07a48b58736a2e306f48a3516f86d6162440e9092a2db125c1d6516b855a42228b4cfa50b123e6a8b3c0d719d545962968170a2c7458c06b80cb1b71458e70280bf1c91453e3a1821300be453c02b807300ca36946b08c6922c606f40e091511b52039c8a68fe5007e1cd46ce83bd07de))) (q (q (ReplayFast.packedGroup 6 0x1c9479981c7030a158479e41ed83ee007c0bb844f0092016402e821f0db21b5479f907d21561f6c0f682e5066609b435190031e7638e428f8497016109de2fb869e84df3c5473c803b1e5e35d407f817b83723b7a07fc13f05d208740bb801f03ee0a840f78def0e7642548038725038e061479e85611e660fac1fa8f371e7200bc033843d21ad017e0e1803b807605ec7468f7100be03fc06f8ce481ff3c6c07f8057017220647a440ff9e923dc46c4826f1e36086c05c802d1ee200fc1de80cb1c8a09dc28c8f81213202c4136849720521cd482987a10dd20ebc07f858903823e1a39cc7830e69146605c821b005a035c6ff913d04da02c481484ab20a63e140a086e884ef086c13b8f8307f20fbc7c38f810b12424c39a80b10f421d0a13bc519016109be06e8eb680bf05ec7468f491e36086c01d8f7100be1d44672826f1d6e04d40348d89002a046401987390d920cd48bb426f9e924494722826f04ee05e40168d89002a00cc36486cb20d21b5c378902904da44f46ff807702361acc045804b090610641bb83931ef909be137827780c23622137c3bd224a39140bc821b005a439c36486cb20d21b5c3789029212609b413b826f227a37fc03b80170d6615546c4811b089e022c0258ef1090611cc20c83770dda3df41b983990b1215c47c3475182f61d4475b8f490076017c6ce80631b113ffe10d84990dde41a48498f898af20ed26cecf711e363a348928e451d6e086c6ce80e31bfe045c6c4812b089e3bc401e81c11f0e3e247c083cd10a93e267b88f870d0e219c804868e9b3b3c6c7468eb7026a362408c8d9c9edb09b48144d9d8436113c7788179007e07047c38d9d1f02162440d844b08923e243518f849b3b0fbc1f58f831efa14e4210802102b2012c40fc6d70e351d460bd8f491e3600ec7b88e8d224a3914073875100ae20666c480671f063f947be8819007d1bf60fb86fc9033086c1de83f907de3e1c8b78f808ea305ec7a4803b1ee23c6c74691251c8a039c6c4803f0ea20ef402d81411f0a03fc0e08f87213209b481487350f4202c424b84ab224e3e0207fcf1b02f2086c0168ef1039a007c0fb844f07e20fdc0f480ff1f023df486d836b00251d460738179043600b401f909904da40a4396873520a642543d086e903d207dc77881c11f0e02c43a1c3bd092e14647c18fe507de3df47c0836b0b120eb228cc43d087e3e042558f848933008c127808882f700ec02f87430a323d4c0bd849901be335224ccf530932037475a4499903e02e47a98e83042a360424c805b028204f47b48e411b3a4324774803f03820ef47b588191ece1d4419a81710a5a117c3db90a90336162489880b090330ef47f283ef1ffe3d723a8c3bd042a08c43a5875121521eec0cd845b0b12108489744999b0202e47a98215005a032c7208d9d21923ba401f81c11ed612647b183ef07d643547b38f5d066a0ae42108ffd02e21434348843111f112662c48819226a112c24c4d9d84da44f4390c0d71bf105ee3a1803b0a3205ec3904a47802a046439c47219ea636047418eb500de08541a1813502321c82522c275200505ee28c817b103f01946c0417b80be1d0c01d85191ea63a0c10a817b19aa44647208d81002a00cc36586d70de2207c02d81411ed229140708df900ee046c044808b0092092c127848503e23ba47ae914f032129167a98cd5002a00cc36490690f2e085488c8e411016065400880b1092e12ac7b183cf0751207e7a98cd5002a00cc36586f10dae1b2438282152232390401683150fce207c0708df900ee046c087810d0112022c0258471049a121417687730eea1eb43eb8423087e13ba40fc02d042a3d4c66a801500661b243f3906922323904405819b016215e466a881f1ed210fc2248f671ec63fa47ae83db22fa20d240fc4ab1ec6112c3518f6c901709b4057477d86e61bb22b7c4ab077105ee02f8743007614647418d8102f604f472080e70efa039c2b781c121321d9e14b87668e5f093c02480890b0f1bcc36c417b8a3236043a1803b1ea63a0c02f83150b0e039c0768e4102f637e22c3c51900be1d0c01d8f531d06085401f858707de0fe47b18f6b0d0e16243978e4121320a5c34789b31362156c2d0472f84ea400c82f819a8b0f14646c0805f0e8600ec7a98e831ece161c397877da27a09b414b90c91dd207043b3cf6b1ea61a3c39bc68710911cbe7a98215005a390413a90030e02164c82986e7033610f42bc8847105e3d8c1dd867d053e193c395c5ed0bd1161e6c08e83042a0c546fc817b1c8215bc0e08f6b22961d9c19a816b02e21434098869b0c5d15be7418d811bf2046c774820703f215bc8648925066a09b48a4417b803a046c03b821504ea400c39586fb0e023ba4378906720a60704044808b021e04340ca819b1ed6093423882ed02f6161c8c045198e8605e43be85188a370fd423545199aa21d0c01d851b1b2603746c9817900de0d0c39b81f1228604d410a9151103e31a43978d25101604540288a4500363674523851921cd291e1f283cf1b5236842b8913901260642522c06f042a00cc28cc5190da1207e6c99151068604d40a3880b022a44ac07180509017364c0378343042a1c860ab87210a331d3c1184379a14e0562028c0af012e09b41259155205100ee02f803b1e363a347a48d8900a2) (ReplayFast.packedGroup 6 0x1f24814909304da15e42c18589016e342c67d86a3092e0ed468383bd0a624572105c05104363c146458f0718d2113c65b820b03763422105c0510416181e0a08d0704361a8c68585830c0e1ce4849420b84360d5c0288f05191645dc0bc857d1e0e31a42278cb7179a3e040dd820a9f030d5c070817102d6211c28681271efb17b434f420b8dde1b54634844f196e33ac63c820b00ee00740f8909701120b94125833303220a5c2fa868f22ae248c15a88d89e0f0d5c08a816b01c244fa2bec73f1e6e31e417281ef0e7a41c43bc857d19553c16782912519d53c1610d8c69057632ac780c119089e06dc65b42bb86a6146408a8747227d014610d82bb1f023e0c028844f0372070c77c8f7d01c604ac0e3803d1e12215434383df07b20f344338f071e023c143a48fe880a3070c10d8179022a04648958ec101c606e402880971d560cd4125801f03ee45dc39181829f073e0410d81c31f06113c7c34fffa0ea418a7c3c1b91f0b38cc8928ef89f0704648a04f8184360d5c0e18f8101ce3ff408a844f03723be40e386910e6e3c227c0c35704361e8c22785191e751e8e08a811b02d603b46dc91251c090aee15d87a29e6f0d4c145833285770aec0e18d931e6e3df4071812b1a4a01dc0dc81c7007a35a46d488551ffe0f346d04f7d908e3dc62f68f6d8c22179a79bcd610436045489580e3013200fc058805109060ef424b833502a245dc3e384e08f47070c8a842bb8576039c0e18d93038e36a434887368e4f086c0bc802d21221ba485490db22a50aee15d81151a7a14661ab821b02f204f403c909705ca0ccc1369116857742bc8a8417b8046086c01d817b1d3a328428c8e691aa23cdc71087a302f2045408e8dcd01c6070c0dc80971d2a39c4125833904e2007c0fb818305761da43934f3784fa3544672c6dd043605e40fb909a8a33086c28c81151aa21e8e22786dd837239c228cc21b02f2354436e8e211ffa06e41af8e711d2a07dc28c46dd843605e413e81b9205239c439681f7212a07a228cc1e904e242220bdc023043600ec36e8ce51e6e05ec6798cab05d20d0428c417b8436113c3d1821b089e06e40e18eab02f63be279dc1b91c653cde10d8179022a04648958cab1d920ba40f7873b20fa1c940538e2901c606e404b8eab0496007c0fb818299cb086c0bc83231e6e33cc17482a121be07bc63c8c8b0e76339489e4f378436113c3d1821b02f20ba40f7873b21523c6c7b690988647086c0bc811502360c8c679913f05d207bc39d873d20fa1dfc0538d89191603840b543238646382407681c31f1e44947278ffd066a0142191c21b02f20ba409f81ef0e761cf4854877f1e363ff419a835f1b120c8c1388e049e37070c0f64ce5a1523db23d1c1b91df91b7601d802318d2086c0bc8d9905d207bc39d90a9038644b4814402782f2086c0f4873b2152070c0e3902904e23be47d28f950ac2009c14441eda22a40a20f5c13f027a393a02dc13f026a3b22011cf15007639e40118cc71aea07ac672806100b63ac409a86dd1d6d016e01d8e791e2a008c6638d7503d63394030801506ae016c0f6805900ba087c79f80330d921b2c36987050dae1eec02481d9021a188403c8f391c720f84070916508bd07b601d8f15004635d40f5805b06ae39e46638ce500c2005460c844f03da3b7c094812700661b4c3dd81b71e461e8c79c8e458c461a7a3d1c0611cf2421c1f08e3901c202c40b8852d08be149c21f8f3a80b739e46638ce500c200546f780771c8a39e4663835719ca01842278edf1d6e1b2436987a30f7606ec0db8f3d1e363ce43108f3f1e6e016c3054f378e0a37bc03b8cc700521f9c087844d089613a479d8f370a8205c480880f89e37018401483e31e36016c29b845e9e3743bc3f34eb780c23a3600a80329c8b016401986c90d961c1436b810d03b201220f6cce500c2113c76f81bb036e3c8c0f68f3c99cb018400a8029022a046408d8eb11bde0d5c0b7816b01c238e409e807900661b2485290750152127479d86a30a823cfc79c8441043e42420f5c023198e35d40308f151cf23cbc0f58ce49bff11ac230c6231fdd07ae73c8f150046331c6ba8061002a00ec01981191d62046c6f781151e5e04fc174821d00c200a436486d32156403c3f387bb03de07ac0bb80471dbe36240dd8f3d08c23ce43108f3f089a3cec6cec54102dd11861f184610a5a05ba6c4c33506be41b4136913d2229339667286c90066000c002881699cb0ba410e870521561d4400681ee903306dc76f475185d204fc08641ed8d221a1c433417b843a0ba419c851880bf17e4107402380763c5473c805f1e4607b47588d750ea205ec0318119026a05dc00f81f7089e012401186d90db637bc83e87250e3e038c0c190b902ad1d467588d7500c639e408c813503723b7c0e38177003e07dc79e80490db21b6c392871f030a056401f85611e660fd43a8402382ee01dc011824f09321bbc37b87050e521de40ec81828ea314e479c428982ee07a414481848e87156c2f4470788f61d8a28cc1350e0d09be1b583a883db017c791803b1e2a39e41378d7503da039c0768e391bde146402a86fd02f51cbe34889228dfb007437e4519823601e4791817b003a07dc39741ed86ae06e40b581711dbe04542968177003e07dc0f6805500ce07a479c873b1fca)) (q (ReplayFast.packedGroup 6 0x5c40e381150252049c28c876b213202c4148852704c6151404d8fe50ef311ec246476b80aa45447c28e5900ce007c0fb915f05123f942b08e5282b705e4029805502b631e489f8c6900ee019c03190971a0a32ac17283570e530ccc19dc26d210a116a0adc05300aa070c394912b067606e43bc80631b2635a4127839f0dde1bdc37891770ed61c6c19a877d02b51de66b08ec10dfa3aaa3b3c76700c601c46d247679ac2019c7684747a2a2018c8a04729838605e402b805506ae1ca40738ffd037205c42868131060a0ccc13690290e5a1cd484a878303d2182c3a38dab03ee3c2a3a3c611108d1ca61ab805522a21e8c28c8e491b721bf479d445b80ae0154403862122c102263fd87d309dd017602880230076017422d80890e1731a40318caa8113070c0bc805505d207bc39d90a900aa40a484982710af23b040e3807122d23f9c7d0405d80ba00ec011805100aa0224126805501da06e40e386f51b323bf47da8067003e07dc1448fb30ac23f947d746f582f20ba40f7873b21523c6c24cd02904da44f2044c17900aa070c679808905d244f40f7826d2111116e6cc80631d910cee6ef80631a49017601181790076014402a805d04f20cec1a3c1b903d704447048d991f1e1bf477e411182f20ba408881ea8677008c0bc803b00a2015402e8323838609e6679907918f102260bc8cf319160ba405390c103dd017602e827902f2022417481ef0e7642a48148271223d09e602e824d022a0c8c8a88ffd066a0e8c6cc424d82f233cc675818785d20446138900a80bb01740e18c79022e32aa044ce09022e3b2202ec1150202070c6798c8b04fa445a028c023007601446128e8300ba061c13c8f53011237e46c0801500661b2483a8a451c823e0475a8135068e291a044c2791ea60c54741822700ee005c01986c90d961c1436b86f106760e7c044808b049a360402481fb0e821db481982ed021a04440a083a588e213ba19dc11b1b0109e61a98e8304f237e439f8e41027a01e46c0801500663fe4364826d0e0a0cec874810c86770d4c08a81190e8e3ad213cc3531d06005c01986c90e0a360408d833b04f2390219dc07706a60a2c79b82e50ef2043475a814101d23da40b88527016909e600b80330d921c1403b813d1ff243d4086418780ba0144011803b1eb2088413c8f5304e2061c774833b03763daa19dcf591ea609c46c0801500661b3c3b4833b0e1509e6028802300ba00ec7418f5904f2360213fc115023604646fc8eb501ca0d7c0b54279802a00cc36586f10dae04fc01682210d921f9c83490fb1c8206dc7748175030e065c136827904fe0e9437c8df8830f05d487290590329017602880230076126466a8e83038636047a981b9038e3ba47b5805d1c82116c00f8175049e046c1cf86f70dea1ca43e586db030e012c2af856108323d741ca83bd07d63d8c34385890b5d116e6fc80e30ece02ba02ec1b91dd205d40e38f6b04ea2914380870320a61eec0ca819900ba15e42c48f631fce0ed47b383bd07d63d74210845a8e67090c131449980a23d6401d8cd51d06008c0e18f5300b609c41108175032a1cc42c9878f014e390424c833506723ad407381710a5a00fc05881c7077a125c8ae8f6a893309c41108175032a1cc43b482bd038e1cca1cfc0770931016e0dc8ee880a3008c01d8051073e016a3bec6ad057d1ce61f483b48ddb11046d5439f84360e7c364823922ed0e7e01990e7073e00541f281bb1b510e7e8728033002a35a202dc0510046016c74e839f0e721bb436447399d1a3542391c54102e10e7e028805b0076008c74e8d51002a086c0bc839f006607a436481f720d239c48148271036e3a52376c21b02f241a48559029064207ba2aac3590d3d11ce33a85270d51115600a83d708420dde01a8373a1a2012a175c6d30f76117a150c0e5012d07ae0f58d9282f735a41508de8820f34f41508db882030d7c074816a80b70144011821b02f200b401d817b08aa04fc02d8d99002a00cc36486cb20d242ac36b86f12052424c0f781e904da199c1758101020e07dc89e804b0d663bf470484190aaa022c241847306ee1bb47d78373073216242b88fb488ab00ec011805102f6086c0bc802d073e07bc17482eb1b32005401986c90d961b3c83487e70dae1bc438f9029212609b433383a51c1244f476481190096056422a8fb30c4218947db85831f690e9638283a4873f086c016873b212a429485490d70066439c8498015077a0e7c2bc83b51b410e9603b811b0d66043c025808b0aaa0e9423b83770ef90e8e0bc90d904e209b46c9913d03d70a84702417b843605e40bd8e4f05d207bc39d90a50066005469e417b843644640f5905d04fa3e3c03c817b036e3bf20bdc21b20ba09f40bc802d00324394364907520d21f9c35980a92126125c1d1857907763ec2028c023007605ec0288ca10e7238840e18e95043605e478291770e46354436e86fd03ee007c2278dcd03060454071824b012d3c160e18e95043606e41198e711aa207dc37e882b01c63732672ce7103ee354239ccd5103863a5413a8ce48e5f070c74a420b8e7e3cdc63c82e500ee425a028c051041632ac09a817904363c14645857d19d631a408c844f196e06ec6848739066a45dc38c81590d0e14e468286230c42179c3974739826a086c0ab871d2152) (q (ReplayFast.packedGroup 6 0xe7e69e844f036e38ca144c21b02f2082e1af82890223037c7c7405581720e7c02a820b022211861ab816b02e2150c2a08131060a0ccc19dc62106750e7e10d80b900aa04441ab816b02e204542869179026200542278305066609b48bb90290daa1b2439a804b006e1e0c1cf845307c6182c23080d31f4e187c7d244619bd206ec70a439f9c26034c7d0420b841639240698db88223015410d81111f1e034c704420b818e02f47024055843602e41af805502d605c408a850d02620c1479b817b836e44dc064846080ab086c0bc80551c12366408d815b836e05ea083c69b0c4d01560648107020204540db8054819f0144011803b02b6033c655820b19410a5e288869e8417082c06e8cea8417086c7808c6883db12ac05840cf80a2008c01d80cf041639a40e181ec841702e40dc821b038600fc0e383ef0416037413ccd611d563b4c76781f72309033e01d80230386033c73481ed81ba3a52067c03b004602e402880cf038e00fc0e181b90c0e07b413c80af01620a4414b80ff0136144423d812f091a1a6c1cf4187843605e40c346ed9f1e3e847cd843d00b9181e05c80cf038e00fc0e181b903da09e404b8099015e02c4121829708f6098c34d869d091a0e7e1f586270d4612b213cc21b041609e41cf80c51a7a11862278e32873f09e406281191a7909e60658e288417364c7608ef90232113a0f6c1c7007e070c0dc821b02f2146417481ef0e7642a4814826d015e444a067c1ed1cd23734067872e83db06e410d81c3225607b42278de91d56033c77c41ed9a4a364c0678d6082b7014410d8179004602e401d81ed02b6009c6508bcd0dda05ac0b8812708c1009e0288023017200ec0dc90071fca0fe4105851907463394013420b81720d5c234817082b7086c0bc80b902b6328463c839f022a09e41ab81710a82341c06b80bf028233ac1058c8a873f02e41cf86ef04990e7e080839e82b7056c6e681c30e6d056e05c8607022a070c0ad835702e2150c2a08131060a0ccc31086fd8cee1a92303c1c30df907b601d8051043605e401180b903d607b46508bcd1a0a1bb40b581150252049c634844f196e06dc126869f0376186c6848d0b0882181c393424d84360932376c35719e60a26174877b1b1107b6028821b007606e480381c703da39c47548d51003e07dc14488090ac2162475083eb1d4907b601d81c7200e0ef40e18023017206e4028821b03da04540948127074614641ab81710a5a1bb42278ef9019638cc3b5c0b10deb149c2a246ed84360d5c8bb87b31b4a2f9434f861b0dda117a1d1c21b0de907b60e39007038606e40f686ef0a3107b610d817905d20e8c0f783350e763ff485481ec8a33086c6cc8efd1f6a007c0fb8289101215842c48faf07d63ec21d1c3a3222a43620f5c03b00a2008c28c81eb22ce31e20f5c03b0046014428c81eb0e8f373439bc0d71d2907ae01d8023017206e402885190e6e07ac1ab81710a1a04c434d83050666071c33b86270d1e184446c86af1245056e10d817902b601dc40b80d71f1d1cde05c86fd837207ac377c35702d507ae10d81ea8a33146436ec1c3194114661af821b02f202e40e18c7902d6045413c857d073f02fc645417b9b32113c77e4055902e05ec03b844f1a4901460118051198e015406d8eb080ab0144663805500c235d202ac051198e008c02a80df1e450d763d083a880ab00ec0118051198e03546f78d7506ba04541cf8f2f0e7e01521cfc21d089e20621aec10100ab032471c405180a2015401d8023017206e476f81c71aea3cf4033801f03ee3ce41448fe50ac23cca028c03b0046070c791805101ba3ac207fc30f04c5017610e82e92159014601d8023017201440dc8edf1cf230646ba81f701fe3cbc1ab817102d6143408a8127213a087c34f861b1e7d014601d80231bde070c06b8f228047014402e802319aa029e0308d8080b70f442c4803920b2065a02bc27d014e417c0ca402380ba01440118eb500c63602011c05d00a2015c02a8023007636040338f6700b603b480381b91fca0ef41f783f91dd23d747b18f6b02ea16241b5881d032d016e011805100ba3604741805300aa00ec6fc811b06ba0d5c0e18f5300b601dc0ba839f0dde1c14834810d21ea06521aec05d1d0636046fc805100ce3d9c02a802300760d7428c8e411ffa039c0b881b903863f942868ee91ea63d740988495049e0c3c41145199eb209f4053870120a606540ba805a86bb3d6408d835f1ea609c40dc8ee902ea0e7c0ca90690ddd0176028805d00c23544028805d00c201b4034805700a60154011803b1ac236941ae86dd1b320d5c28c9151227a0384058826d02e2125c814852d0a821cc46d387b10a3d14661ab873f01de34f40b581150a311b760bc82e903de1cec83e90a9014e126469e435d9a4a01dc1ae8d9906ae005c8bb86c900720f943128da886bb05e4174881703de045439d907d014e041c080811086770a5c35242bb86ba1a7a0adc1791c12061c702405d80a2015401d805d1942354403380631d4e39a40e18e9502b63734076900707f21a4439b8ea882b71bf436e405d80a2008c01d805d02b61d1c634806319560aec67580671a0a4494645833b22790aee39f82bb19151d1e0e1876b0ece1d1c07186230c42179c423477d81361444097476b83860d5c07681b902d6) (ReplayFast.packedGroup 6 0x38cc89e8e09025e14347144e09904a21441858e089c6702bc41288510256058c0b288b11bff1ac445e4825816e37fc4128e33117623147148e4f9eee149c2a485470c421a741b44e33816e02bc6ff8825117623140b48e298d5a22f26ffce291bfe2312714c0af05b63822710cdc9023a352a70ac1170232347a704c6af116137fe17080ae904b02dc4128df9918a22ee337868a904b22c444e80af016e0ccc412810309ff11fc29484fe904b045405b833308e605ba360ce8f1b1a046c7004103855e37e418e8317020622ea18ecd8d02323aea081c2af1bf2040c4128497063a11cc45e81511ab23b0408d84eb1bae3b0c07184ab194e3afc03084d906e2110c36083a89bf339847478151062e11cc45e4def815a11ec2468739096537a610986e88d6700b40ba86b29bbf01e43724db9888a1f9a6d5cd97003a381a6ccc2fb066536262a885669ac3107420d8d209a7b0df4685c40d1f7d341e18282fa9a0b03246874ce58f9e1b4a013c5d7004d32de00a8cab883a012a645c1f50092431c0f344158a4e12c20f7c13d00f20432005c4470bae087c033841d00961b548558789082610540058011051a04240f74c79a2461b62612c02522fd306603a80791a211ade35b86ca8dcb00ac3724be5827a043486e80a8948f05dc0fb81e6948b084c115907f03cd07a6109817703e607a2132c243061e09923c3c7550f0d04a61b181290d3d0cae1958823848e0bd240fc54f0ac920662868546902f0b7434848098a121a7a3fac50909191f2e32685728f6711f424647a385be1a2a3bdc5cb0d111dae2b187eb0ff918e612a86390acd1d9e2fa862e8e8f1a2439dc6470ae91cde3ad82508e5f140c23e848e8e53091417d47278b8a15ca390c2390c511c2e11c83668dff11ec24846ef860e063413546ed88d2152a36ec64d072615ca305c47b091d181e183869e8bc7090c13345ad807a10122bec67d015a12c2291c38d2041146611c836888730e2c21c44998f161ed2230c47d09ed116e181869e88a70254134444f810e048a1d5c76d0e210e8e11f82f0873f08cc1b043478aa2178219dc1470a950ca62fc900c864711c427a428d888e1f9a13fc30b025d09e628284fc849b1b5c3cc420b86e20f440f6c3ab03d7441401b4199a0ea1b520c3c11d009105ee2ad85e282b71434099411188fe13da080c5ff086d029e33a86a680ab012440f815880a711fc280852309ed014625583b2807717bc887402783e6416a011c03b0046009c78a805119aa014c06d8eb480a7014466a805301be3d4a029c05119aa029c02a805119aa3a0c6128d81002a0444720873f020244f413f8f59024e09b411081b71dd205d40ca80530e5a414c36b86d1009600dc20c83bd08a637fc7b3411180a2032466a405580a2462c66a405180a23ad40e180dd1ea5014602a8f6700a2019c6c04055817206e477481751fca3d740e18f5300aa401c1de83f907de3dac7b180cb0d0e15842c48e410b5a44f43fa826d20d2066202ac7211ea5014605c81b91dd205d47418f6703863d4c06b8df9200e01440658e41227a02c413680531eb20d5c7fe817102521bd2029c02d044204fc82a4051817244d421e8f691ec6032c0f68e40804f008c0288055004e01a40308d6100a645aa067c35702e1014e6a8821b02f245ec0648d3d0e7e44f46cc826d02f5009e01380550076014c067870b00aa014401180b9007606e401f81c707de09e403180dd1b25033e0e1870a80bb02e401f4053804e1d9c02a402780aa01740298ca1004e35440338ea680a70174029805500a2008c01d80cf004e33ac22d80cb2152126464540cf8076008c028805d00a6061c05c835702e205ac094876b02b5017602980230e8e014c0288023017200ec0f5916308c2086c1a3824c80a701540298051043605e401d86dd019e017489e873f038609b40888cf280bb00ec028821b02f2008c067805d038615f2067c15b00aa014c028821b02f2008c05c803b06be033c0138c8b00f2082c0b58115212e0b94394420b843605e467982e90dfd056e02a80230076056c10580cb1cae019c69e420b9f42019c6c94187849a06e480381c7074614620adc1c31a0a019c63440cf819e02fc0e18c8a819f070c63c405d82f202e41af816b022a0c8a02ac023019e015402e80db1cd101760118051019e015402e411185d20ca202ec11101be01740ad873f01b63b020adc0db22e9044605c8111015e09b480c815a82f70ba4805415b81b63b22088c15b02220d048ba415b9d9203047274111843605e417481ef0e7a1dfc836827d01b638a202ec0d501b6377a02ac0cf00a2086c01180b900760154088805d02d604540db8d51089e39c2088c35f00bb037c74a40558076033c028821b004602e402a805d02f604440b8854102b603240c3833b2279044601d802300a2033c02a817b00ba082c0648187227a09b480c81108417086c05c816b02e204542a080c9073e44f414686a882f7086c0bc83570415017601d802300a2033c02a80b900ba0d5c0b58171025205ec064876b030d0a262ae8652830f037c724417b80aa0d5c10d815b817205ac08a873f02f5017605c828902b602e40b58115022205e4016813f00ba205c03c81871f421bb4724843f016212ac7d1415b843605ac08a815b043605e4174881703de01e439d90a90932))))) (q (q (q (ReplayFast.packedGroup 6 0x180430a89231e02103444188f90bfe3c2a020c8250dde0e0c08180b71e3622ec43388af04820b7c27f8915020a0bbc3ba87150ee60e743b8876101420a1402081230242051c03d8227069e0afc1008476857f01f40be824f04d6226a03dcd4506d2351c34d8309060e220c0f981e11a82455c4914041904a040c05b8f1b117622bc12080a10dde0e0c43382df09fe245408282ef0ee21d8414287750e2a01ec08f807d0082021c481847b091e1a6434e850f11f2011c48988828083007403e80b7015e22ec19a80b911360c1c13582bf03121da444186cf008200cc27183570372323a271c36921320dbe64b831d83ea325203dc825020602dc0578f1b117622bc12080a10dde0e0c43384ff122a041417787710ec20a143aa83350172051c08e806300f6393c18e889b060e09ac1b482bf03721da463786cf1d190c7612a817d03ee220c143c233040d01ee0318383020602dc0578f1b1176219c08e8825115e090405086ef09fe245408282ef0ee21d8414381930eea1f5c3df87550eee209c071831d192a328410d817909c6226c049890308e2121c31e807b09e20dbc010813b088a4192271c25502fa07dc0e584778466220a18ec3831ce2018c0818867023a2094457824101421bbc05b8f1b09fe245408282ef0ee21d8414382850eaa19d419a80af0172005401986c90d9e1da415f824b04aa092404e847b0ca615343fd847708f21aca16fc335015e02e405b82df1176219c4578241063a1b0473f8d4b05de1dc43ba87550ec21f5c271807d227a038c1b38e631936018c00a803304661b3c441876903ee095415f4d8d8a2a1aa2271c8af066a02bc05c80b7092e02844518dc92132326c27182870c66197427f86a9122a145427844e39a96018400e8e7f043605e401986c90d9e41a43b4878f032e0afc2bc808709c60ef41e783b51d351b0605b810509fe245218ec6c11d1e44f418e42df85be36344334f1b8dde040c1c180af016e0ccc78d8d8d05c2219a78dc8bb1e0f236c3588ef988e6246a6c6c0e901ca228a377c103104a02bc05b86ef1b1a3b0e17088ba9b1b22bc18b88da8ddf209405b80af02063b0c37783831df2041418a8d8d0cea3c1c3534f0b8612244a783c601115e090482386111242248c2a982391e02220c1848f058bf20832780c1e105e2177477ec7f90ee53be64278867062e36344294ec389fe02da6c6c2df11751bbe48a88a5062e22ec16f88ce8207040c3778315015e363411c8ec29deb07840828e869d871a7488d80e906c93ad643d84d910e1393e6a28e5d023a370a6c6c825016e1bbc18a84730d5a36323afc0150417110c10546ef870602bc05b86ef0ebe1ab442f816905b6393a752c69d0d32244e11b820c8ebf209408186ef04721d7a3b7c10512251d7e05b84ff0d323db434c869d041a02dc3af88a510d622b408281e11d06103445086ad0a16229a3afc0a10482198c3b7875f1de91dbe3b782ef05da1ab40828ea503c2246402989129d4b21e4029887a9d4308e41b04e598d5a246272bc6ad10f538860c4820e8ddf3b041c18eb50666040c1c18825016e388427f86ee9147356c4514e218cc6090405780a1020a0bbc3b88761050a0abc72b8e210a123962710cd4b02de234c731811d1b92024c26788ca820702dc71980af02061bbc7108ed09ab738546ec811b1ab51bbe35788ce820702dc081860b0dde0ccc72cce59016d1bbe05b80af0dde38860b48ede9147388473146ef816e040c3058383104a3a8445180b70c161b3476181050d5a23fc77c86851b8e12147488e7d1a920c1c135865b0dde06241cc887b03ea078474489190be20aea750c0b70206182c1c1882511460cd405b860b015e02e40508ea501d60b5476181050d5a23fc44a84d3010e34446378ea11b7a0054030803506424402752cea5062a0d8c1838ef91dfa133c42c4efd820a3bf415584cf111d3bf67308d49023a371a77cc85f11fe225408280870556371a752c0fd0cc60904356885f020a0bbc3b88761050a0aac44a830704d606e41b446078cb6181a081c0b71c660e0c41280af014201f489e8103062a3b7c7688ef901263a9277cc8a30482198c356885f020a0bbc3b887611deb1a141424edf8a4e151a768c6ad121d040e08180af01ca44f43854ecf82be3b26891871c9d871ab442f4103816e44f405780e50706040c760c6af113d040e0818eb58d5e214a081ce33020611cc758c6ad11a539c632d8659013938ce23f84fc870702bc05b8e33070639c41c180af104a028418a83330616058c74e812b00fa023c752cea51d571ab44534ea59d421ab444a4ea18cc6090415582531027204c1424e719ce20c2c0b183629147228c26788a69d3b14340b2812e9ce340f472cc6af1196133c23988d29caf395c44f82b51109395e1578e53855622226c6c8d3062e229a1c1c0af1c66209405b83830d360c44185830f06663632719c0e901ca04aa6c6c8bb115e236c441889b062e0a9c7a78d8d03c207dc49191571de90e0e05780b7104a0e0c0b186cd02ca22ec704c8db1bf31ac448d4383815e02dc81e8115017204ac097807d011e039407185130a0e22ec47c8915115e240c44d8383054e146446d438388e242fc3ac87c3090e0dec1c08383123a00ec491840d1b2633ac7a981e121a5209605780b71c6603946fc882510a2) (ReplayFast.packedGroup 6 0x3244388c990ec60fd4439841d1d2d0216425882b10f605b40a68e6080872134021884b061602440984043820621e4082884d00861f6472b80b9020621e419a852d02d203dc07d8547012600f428a886910e213c415584c708f235247308e1d00c604dc867815e8087040c43c8105109a090438b877705de0c54021887b08e605a443b80fb098e00f443840438a5a130c75a8877007a182c07d807d028e047a011c04105ba010c01186b306be21ac16d882b010a135c43a4085905e040c43c82d310d20b6c415884b010a01fc0828dad014a21dc35681b310f522162fb883890c310dc21a8463072d216e32c869e909b1ab4284887a905f076472b47e18aca1bbe3f687568d67008c1af886c8b33062c103435f86120c8611b8f0483bb08f4129408585b60b4c04b402385ba010c011808483b30c2c377408585b60b4c4188085012e1ab445e84d7116e06cc26588b883671424305408586160e0c0b38e2880470b74021804105b60b4c011830b07060d7c1aa8167010a3aac0ec82db05a60c2c1c1835f06aa059c04281dd08ee06cc19081f91a6a09f46b643219c7a09f478641b3836606840d8832088ef3d0c0fc8d7a864315e409f831f08ee360469a8d771b06317c01586bd00d635fc2cc83211b0911de2bc81f9003e38f46668f4b1e9200ac030820b1e8e16647a68321888e18343f086e883bb0b6c169830b07060d7c1aa8167010a0cd40ee8ee50d6638b46b28ee91dc204fc18f81b3034206c401580651dd615e465886bd1dce1664776828d2145077635681f1032200ec32b81a506160e0c0b3835503ba42f409888f30136040c19041dd8a26141c19088f2810b07c40f081dd05d2361c042891283bb07840f88d4705be02166b3819080470b4c16d81f105ba010c020809700460d7c1aa835b02da02140ee81e1105e11dc6e28d470be60b7c32c8509034a064485e8e4f0076011c47b4477812e041417484771a3e07d46fe482f83c207c4442882f115a01fc01d8dc5032222a41748181122507760b6835b06aa0d7c04b81f103ba2214417807f17d6370c68c8df1020a011c0fc88a51142379428090bc83bb025c0ec81051b9211dc68c81f903b911de2f98103107a01fc44941dd88ee37d46f2827d034a37aa0eccd451c3639ec73f827d03f239cc0d28e6c810b20a40b684730996216a011c2db05a6025c16e8043054a0104042884f109a20a4331824103b207740f082e910ca00ec4308181216a1d4c3ae828505061ab4052819310be216c011805310ba13b435f854d0e550776414809703ba374c0628db083bb20a406880bf1c4907660ec803b10ca078470d8dc3017639720ecc84d03e2064443081811b7e396c05d8e18810b0b6c169809703e201043b781e1010a371472c8d2f1a7e02ec423882d0076064442181811a81021616e804305b60b4c04280970ede078417481051ab60d4c1a681dd03b2224a0eece33020636d44858901097e211a0ecc105012e1dbc0f081f10ec220f401d807f032224440c0814f9b9e046468a4085812e1dbc0ee81d903c2010434c80851eda3732042c0970ede37142f985090a1e39646a88d2f1a7e306401581370176210441b882d029e021472f81031079397e203840b20c939660fa81f7023a397c0db8e5a9b8b34440fa81f71b8a06dc6df4e4f9a5e350c13e8d4a9b9b1d842808e589b9335dc08d8df09b0f07dc0f98d8691e3215c08288f09b6b13f427d864d0bd61a8c1b24d67807639626a3c1f703e6351a489cd6703ea3bba41cc467086920962a885648efb149427d476f9c9e1dbc08c811b1ba51dbe7278d19022e355a3b4c105008e0b7c6a381f31a891d863b788648ddf14340b3812e8643229c487832112311b0620685da8d673b94716827d1db118ce2a881e10bb918c620684ee8207140c081447788ee138c1aa8db48be717cc318882d010e20e2318c08100fe223a2f9c829109a020c42c44e39b5a343c08c8dae88ef36c41748dac840319a481c4043918a010c1008867020a245423b85010a06246c48184b909fe243223bc8c5008608044338105122a38cc27d84fd121a11f448184b90a4a246a100c8af04820c2c23b812f06be0804782888288ef11dc752888288ef0904100432183c210347ac8e4104fa3c52100c30b054a0b6c169884911360e0c0b3891b064204c403e809b04a619643ab869f0ff20804204c5f50bee17b448e88f912460e762a881e1081a1782190c511057f1344481407b8eb61f12021c04310ce0c2c16d82d311360afc03d888306420d7c1c1c77d02550c8616f8181123a00ec49181e11a8a07e473d42df9a8239b40fa8e6e857f0b4c44d88af04820a940be81b7216a1d4c3b682f1057e220c0c881e10076248a15fc30b1e09080648a810388fa13f203dc30b040e083c1af8699025d010e021807b022a0b6c1698849012e226c03f8d111b7e07dc6e1407b822a0b6c0db82d31092025c44d807f1a2237140fa8dc2808722bc120888300f60c7c19082db11060a1c4248883061204544138335036e06241068097113617cc2ff807f124623e46888dcd1b8a010c204904c80f70a9417787710eaa08cc103817d216a0b4c44d4041815e3c6c16d8f1b104a0e0c08186ef016e13fc33a88bb10ce22bc48a8241020a0bbc3ba87d7008218c4319866709ea13c449085150d4a)) (q (ReplayFast.packedGroup 6 0xbfc19547d18fa222fc499808313f122fe03f808713251f464a889c901022a32090c7d102411c4e0238712916f0bfc34f48b58c2622b633986a4914f11ec33e8652913b0eec200485b8ce20b3c34548578aa2158a162c2c504c9214633b832f0d5120be2d4854f0ac6108c3b9c7af0fdd1dae2a8876b0bb51cde2a887e90fee176a390c3110bfe0832389c1250e26121a359cf0f1e46175c79546838aa215942d5c7370fe1063e2fe818f041d11de11984098312081a021c4770812068402185ab0d36184c39045ab90ae08e401183690c2619cc39086a50bee179a021c04308ee10240d088570d061acc4624533807a0752204c23908ee008c0218683118a227443681cd02fa102401d85f5031a230c390862f110e180411e82ab04a21d5c3fc86131182154c2ee85330b5622cc359c4691c51102623b82390046074c0e680430d06231444e886d0082064418383690812230442b86130ce61c842d186a50bee0fbc2f3c54108d5102645f823903a6169c204803d10620ac42efcf550a67365c0fa8f7288ef008c0218683118a227443680410b8e16ec2e881a1081338a445988bf03b2021442888b5072a011c1be882e8087008c7f8840903b21acc02180231106219c042804111f2011c23b81e112461d8c48a81051a8622e40d044779a8a04143b1891488131acc120804300460104341888308ee196408189150a6623e47b8892303c210347208d811ea609cc02382ed10ce1dcc18585110d3e1fe4204453382062454441850f0a66248c01d85f10bce247421a885b06160c1c310886711360644082818105bd14ce44181e10a1e040c48a8659110617dc34f843706160c1c1c788671136064448e8105030239b223bc0430d06240c23b85df1236220c3598023008217dc45384350a0a144c48a8867020a221412081e11d0a39f470d853304e640da453c90308ca229626688ea912719cc8234869862a1a9a42ec89b109f021c43345df88da11c413c891488ef010c34188830d66008c020884f0ba2010c34188830d6621747b8892303c223e44818241004611dc2ef82390c521a6c2fa8361123a0c541c0855105da159c414c7eb0ee1177e0f080230c02188443481ff008e219c1858361062a1a8c17688290ee624543fc85de88ef010c23b88859ee2248a23bc04311f2240c44186b30046078423b87210bea188c48e839907023d140fc8d7c88ef0104310847703f235e469a82751ada184c0d04477808235dc71e8f411e92011c139840d10ce11dc48a86a310512176020802300861acc3418883109e217448d48698c021d043fb85dd0aa6184c490485d8ba208e447c8903004618b4317869b0bea17b41b0891d0732248c351838103c23d842998f5e90af08e4309862c909f23e4481891b11d60e4c235845706f6213c7af8d9f03ea07dc7bf81a31e05213e22b837b1e6a395413a8f96905f34ec6c782751ae520a628384fa8d67010c457868380463fc2021c02300861ab44348683109e229c359876311491ace0828f71115a07846a28047010a2282341c0410046010c35686830d651d8623d85270cea12c2341c8690d06217c28488568d07040c32c88690ec220a428789011ee21a0a414c86910ba1a7a3b0c1030bda17dc34181e1105222dc41746838ec223dc023868290bb1a6c183885d110a3dc448c4885910a224c0238d510d071a0c6a448939eda23da42ec1e1116e20a442e82ab1cfa2214478485d910a2232414c90f020a2732359c0410046010c35688691052217435988931ee224640f089cd020a243c27e864311da1a7c183809d112a021c1558df291db17d42fb8917073223cc1c080471af9224e01180410efa221444948b98c2a17ae2ad85ea91273dc44178beb0ec2078445b482f91e220bc47b81e11cf920be15582b1111a20dc183882e90cb05a41b446b391fe22143be88ed11fa011c08286b28d07350c34181a10b76354a42ec0230082217c42bc8850efa215c42e88931ee22192449c1e1081a3d4c720868304ea3dac45c8f149053010401180430d5a21a434e88930a02142c6a381e11202217442b840d1ea60ac441788289203078445b88f1120122de02388b71af1351e02186ad004621a4449850b0a021a646a34d439a9234bc13a8d429a8f351c7b688649a8f351c6a8cf6d0ec1351e01180411ee223dc5f5c0470d671acc697868304ea354c45c8d4291271a64011804110be224c282890f020a27347b68918939b0784480ce7d1c361a0c13a8e871ce622e62dd81a09127217c011804111e6011c4498f711232078445bcd3504ea35b40d086830b76360a449c85f11e6011c47f8d791a9207846e6803b122e0e641c08d8e90d30c2c0ec88a710d2224c0b185189127076447f84d7108121e62fa869e90d30764185865902061444487812f0262058c04a8841056221a401d891903c23d4c20689cd11e521a644a89170322060477181e10d3e17b448c484d861614440b1812e88f3144c21a40439cae21ac011804308f20aac4348307056220ac417c1690a3111e6417884b0d5a11e442648739bae371c08c8d1c909b1ab443d88730d66041443c87638a021df2359cd491d2a107c20e8e911d2e11a41c9447990f602162858884808721ac01180410086040c43c882b056220bc42581051a923a5470e80a510ee11ec04287f509be) (ReplayFast.packedGroup 6 0x29469847b38a061eca894c38f091942f685e8b36a24f2ec43588b2ea24b0f7c1ec83cd1f75048e40188010e2e1ebc09151238d622822890c5f50aae16cc2b950cb86ea1232249d0cb1b11048e023842702460dd403e8492a23f1abc58c511d8c96168288cc24705f9445e11e8d50a22b1a7417d511387024382887c471221b11bc5d0510388e2021c38951018b4a1a4287ecbb50d622ce287dc6ad0d5e43e625e8b1e96631ab43578b30a1ef06840e550f582c604ca877c5bb0b3543b601e8402a1d3011c09250e1810e18ec6c450df8cde3eda86ec23905b60da286dc19f0b3d43662e18de4a1ab06dc31750d3847a43fc7da50cf847a199c35f50cd847a0942865c6ef04ad43262e3862ea18f193c17d50c58b862a32860c66f0ef542f6565909f14a942e60418928a15f08e479f50ad88ca16e431350a3847a0a9c128509f847a0a9c0c082508ee7109c3b98566a13b19ac2e6509b884e1dcc42b509782d2151a849c4690a89422625e84cf1745421e2e38626a10b11a4313508388a21e6a83fc5c70ae541b683690798d5a1abc4ef4fa38dde095231dc7ef0fe21d6c3e182550c76121a5dbcbb70d5a3e8a836ca090d622792835cb0d20c71ac45c0505f8aae16cc2ba505d8c960b1282dc33120b319dc3545055976a12e45d546798cf2166a826c6750ca540861849020a08f13642638ba6a06b40d41784f819f023e9a7d8c50b1f6140c63379030976f2cf43588bb6a07340e435686af14ed40e654d86b114f540861198210a03f18fc3525019890e402e3e187eea013133c2698b669ffb193432384ac9ff308cc0c58210901f130c26c8b44900b203c4024fe1810e020c4934fbf816e03ea1d1c3a3207642d27dbc2a50d153ed615381dc9f671fec3fe4fb188ce15127d7c5c70ae93e9e5cc86af16253e8e3578b349f1f1ddc1784f87899a133c4f94f85899a133c5b54f8382a2047a7c0c6b10d5a2c6a7b6cdd5066e37627b5c4cd099e12e45ac4f69898626327b3c6570d3d3d8631f86a89ebf13342678a84801b085c006405580c601527aec0652105361e01690c492a301b44a848fd842e23f23c8c36d0f21244e6c38912905f0df44174f5380de41aa02bc22100ad0a0610982809e9b193c17e4dcd88a2373272bc0771cad395600f8e549b930f446e44e19879e3862453c659114d3d1603390ec97cb01e45f24187803a061a79fc5f72275115603384549043087441044618a061182742c43b1d09396600e8e58852319d414841118a0e044279ec06121ed0b1617f901e831f0c340c7408f811e0b1279dc5bb0ba20ed279cc5d11b513cde2c581ec9e6b192c17a4f33830207fa2e4c5c91bc93c6e17086909e1b16fc34848178ba6205a785c32f0e193bbe18a870c8bdf09d472045598ab217bc2ba43ad86d60eb235ac1f3221907b60f686b49ddb3e947d685d71ea93b9e1c08d889dc3226c48e886711f2021c1c08bf09db324ac49484d312693ad6284848e9d57035c6364dcd87960f72407cdcd101d20166e688051a1937361e78dcc9d4b19f4255829e9d2f05d411081949d0f038c04c4e8586da106c2084e7d8b220ed272fc0d91cbd1bf637e83329bf737ec58984bd166d37ee25c84c31635379e6fd8c750372379a24cc3d308420084033843d06d612644998799211a1e2c3db838509a2116224cc3d30842008403384bf098a0e1424c84589cf712fc26284cb173139be1fb803e91e3162c4784e6d8a4e22d2733c4e90a5537a60f390db1bd11206240865287c7193424743dd87c60f5c1ee8fcc87c73eec1f18fbc9cc717f41ca4e5f80d200ca1bcc06906f1396608e80630095395e00e811b0115161e00e80630b0d37261e48dc886f303041bc80329cab07e40264e4f8fc61c0a720c175032938a60f08fd69c4b03046ee400380d608543f386e50d92000c0194e1b879a0f6467a4e1987b60f947de481b82f2206a523c21b148d37f60c082570ad31bbc2b44df58436424a6f7c67d1bdd37ce0fc904a9be334041e08cf89bd70ccc6784de58cd61a226efc2db012d374e062813702bd37361f083e51f9937261e18cf69b8b155c2ba45a38c9a191c259459f8b46191c2cf4dc38a1e182a6afcf5103ea3dba63ccc790095161e08e85869a9f353c733811b1abd353e08e81171a9d36d61b884109b6304f46ef4d85991e31c4629811918dd323e6c28c590236323a6c2c11d022e315a6bec1810ad115b62b683948b0f012c2c3808a951b0b3c54641ed802200140f64d738d460a8a6b6c5f50ae5359e184823706d10936126804a859719c4165868e9acb17f434f4d538ce20b443454d51a1fe09422d5c5ab103d351e1708ff09a8731fc0658ca69a7702ec6424c8b9916036406080cd1b65322e6458dd7018e36ba645c0bd01a6389a5f5c171061605b2546c6710d1d27e60be8227039d2736283869e9393155c2d049518d9e1e741e583a9000e00d235ac6b5032d24ce1b583c1075124060ba88f18446065a3d3c09b012e144424647918876106c20883850f221e9a386c6770d4d003617481f50e1a0434001800d11e11c36386907121b61b6c4108005009123f619b823091ef0c147f048f18426322a055c13d00f202aa2cbc0e101610a462938f7708e606cc76f87610a8a44f4148847b0cb212b42468fe90b2e194a476c7f90fa922fe3fb87528657))) (q (q (ReplayFast.packedGroup 6 0x3b8c0fc8d789227244c7a18d7b03f23b928d4c1e105d93d160108f44874707841d14ba1974246a45d751c3a3862b8c2698af0a387133c8e151c980ea02a28e3c0b1053d44ee89d84d9238d0cfe19f8298a21b3e8c8868b92a38f2abc55a84cf15751af610986bca38b1fdc2ee515380ea04dc3725141a2a645028e1c4d915b945c6235862ea2cb45944bc84dd168d459626b84cf12fd000e01680029ed745947b59171173145ae04a826a970f2e1c8b551c1815a0ed425750458cfa41128dfc0ad053146f6328829aa2c7458c56151bba28a2c1458d84cd166d45168a284d3099e2c0a54ec23f047a2a7225bc0ad096d46d6286869ea2d745ac58d4b87970e12f45c384d712d1263e4c784bd09ae266a4cbc997097a135c4d04b87961e132c4b3498f931e132c5c351b3a36a46cc26a84bf16b145ae59284bf12e92e368b5867f055629824c6c4d309be2632520ca41097a135c49f4a419482132c49e4997971a132c4cb51b9a372134c25e8b56a3732d2c2638b8ca36f2bf42638b0ea36b2e3c4cc84c916991a2e33582d90d1546ce4c284bb1345296e5248a4d097e250a1fdc5d107f5251633f894505720ac452d51b18a8a186435251af8aa2176a8d6c03f03a546ae2348402a35310345bd51a385a60d8a8cdc6af1195466623485d10c59453e11e918e963b11c42378b1ca13f0e0484f505d88ea41728a4c09b0261432e1968472a18f14342a547b58f4a1ed284fc37f168541762a88fd58cd2466484f4fa388e211d45c74ba38a22123a4d4c9a909962e8a088c11120ba453c48b48ed91da3f6a683c4c309ba267a47bc4c31715044647b891911ee341c11d865102221444247848d00fa0dd47ea8fa310f540f68d182509fab23dc6838245112923de35688f7205e248a7d1c1811f46362247bc6ad060a455447b44f38bb623b427948f7822223dc81e8d07048e08ec328902f235245248cd90ca91ef431c08885511a0e091c322823b205e1ac45928aab11ee41ac8d58fd5224d46ae68386510a2213f2865c511219546a6683824522fd432e8658250885f17dc1c4842ea26f145489b519b830237ea8bfd02f20712b2659782a71591445e33e82cd20890d1e476834682230c148aa811120ba2cc4088830522aa417481790fc82230c148aa8110958b169c815881e8223466c8a791ab229e45fc8d4919b158a04448178305176e1abc81c8551164e060423882f515522d443319116a3571abc51451a9a29e23fa8cdd14f205e246a8a7c6ad229d42b62fb90aca29f431c358902f11b542f601e84009f4f1ac419688da9bf71ac45164de9842637a2562c30522aa2b126a8c23d05563542562d02f22fe37ec5db8fa7207215448a78b51217a1abc5628a29163e2aa40c0846f222d42f65d4846f1596466c85e4dfba05e1ab43588dfb164942b630990aca34f23dc3228d06933b135c25e899c91ef17dc47b50cb8eae1fb48658d8880f701ec24351a588da432a7eac40d1fa9468e3778d88a3430b643484fd58cd211d47ea46c78d8e1fa28cfc2d92201467637387b10a3943fe0c0823d08ea19a487f90a2a33719a48ccc23d21fd465e11e82a90106094a816c23d0cd21fea7ead02d1fa9465616e8f0ca32714443bc51918aa217728c7c1810d05463647685daa017121c8058856a31716a440f5189881a108a866c1812199461e2d28de4a30b174c3ff517f860a1ca28bed0330fd1435686a8690a0bb436482e517b8d5e2c228b8c4db1699458681984f0a287192c347505da0ba141c1828878a26f180435247278bea1c9a82ed05d1da2245282ed05d1236420c863c32d22c1420e35888daa0bb44dc8a186ad22e211c448c917911e6103482e87d50f5a17d42e290c706ea420c21151798d5a1abc46950c7860a17d42e290c6a2e31ab48b84679876219e26c6cd8d09e1417e2fa905ea2ef17d42bb517585b603f28a1d14322ea1ab44525175a28645d448d45e18d7e1fec3a987ab0ffa094421381f70bc145d626988e4a287450c8b886ad120545c68a188fea2df145445a41118a5204428b5c2b5154545968b28f6aa2d3133c26984d712fd459e53b82af14cd459626884d516d1458e56584cd157545168a28b12a2c30c1417c514b976211c45cc4f5f9ebe2a1454d84cd151d3d7e8a58f5f09b229f28a5ca8309a62a2a8a2c4d915f944ee56084d315693dae4d68985099a26624a2d149128a251c157895294c32a3c53882af14c12d4689d9144901f2d447b5880f22c12d468a58b5122c5452e5c48b99098e2d1a5a8c4bd09a62d428a4d147229645228b1cb6909762ea28b0cb8f09822d328afc0b10531417682e84ee9523457c4a784cb1521457e26e84c3129945468aa9150a2bb250c2628a4ca0bb145482e5155865a0be28a9c4dd098613644bd515182e20e0a8a7c30505e945068a084cb09be2d428a0c97f098e267282ed05d2281452e15a914aa29b0cb41b1514b854e0acc4ac5149a2922aaa4c3c9a1081a261a8a4c2a912e9451e15582b7056a25528a2cacb054e2cda8a1c3050a2221e2562c6610cc62b128a0c32d0d5121e632b8878a0ff17d483f495785560adc4ab500fa01e1c6289fc67b033e155c2da859ca18f431c2b9513b85560ad455451378cae17ec47b51358b7e1a3a17ac24706620bd222dc5f908b544c6377881ea25f130c26c8b56a25b) (ReplayFast.packedGroup 6 0x4640318015079e3a2c01986cf0da21c7c3a7815f00b208ac0fa8e8086df04540a380fb012d0c9e28481470cb248c410283bd00c648a408c80d905a60cd4296869f06d210b439f9237064e04dc0af871d214a3b7c1d98e8d193e15b41ac4327877a31f41f2856d1c450b4e1a78e4481b308149188119022a48a40a383350a1214b4169836306ce0c1c18482ff01b2151c19384e706b2025c0a380b901f647ec1b744e7835e010c8df8096864f04541de811900c6051c29683b3012e02e407d80b704da0dbc1ac81af064e0f3c64d432782720c9c807815e864f0c9c110821d1ce50dbe0318e93193e3a6c00a813902be1c748528e5e81b3051c169811d0232018c91483350a5a036463788a3002a04e476742d3840a0ef408e811924520b4c0d983658766372c1e78c6e85a7051c32c8509246204541698365060e377a1acc3cf079a328a169c3591c8908160a3836f0d361d348d192330e9a024c2849229040a051c08c893b246e20d2102c50924661d34049923106de10b4914848307e60f9c0a3811900c60cd429682d3040a1f3463e80db2476339427342058d3642c4057869106d2480c10288f9008e220a169c147023214b4169893b9dbe02c2169c3350f9a388c34382d31c391f3603180c519311d361b7869b2462051c919811900c648a429684830e9a1f34747836506d21cfc63e923b0d9e1e3c273893b07e61a04711493b885a0b6c731893a9d1f48c41b7869b0a121964722474da46248cc91483350a5a120c3a64dd385b603ea3e4c49f09c11d3609b811900c61f340af871d214a1f2491d84e1092e127c64f855587ce0eca1b7d2310a1248cc08c806324520cd4296865909061a7c30387cd06de0fcc1f3874d0aaa32666e9871d214a1f2491d84e1093e327a3a6c335022a1f3408c80630906025c0728e8f0d9e1d3491d8ca319321a1c27387c90e3a057c02c813924793a3e19a84830e3e1e3c0af84e709c204e424b80b7065e3a3c3438e9e8aab0cd43e68119022a018c63e8e2324761b3c38f878f02be139c09c86870aaa38723e6c1150172025a1b7c7cd0a12018c9148119028e48cc08a86590c0e1a7c91883350a5a120c1b7923b0d9e1c7c3c7815f027204dc2aa84e1092e403474783670d0e189474f500d906a387e07d832f016d15561a682a11c3d0dbe3e685092452046432c900d246221c41b786590aaa3264343862519451f3628480632452046491986590c0e1a7c19a852d090648e405c84e70f9a1f243c7874f0e3a1b3c0af8059027248ec91ecc9b069e325c18e822aa477005401a5239822a025a91bc0db018a31f291ac6630cc22ac249dc977008e24ea919c14700c648a407a81b3023a046419a852d18de005406d80350d9e1c7c6e980b109c503d60d980fd01ea0b2405b5231828e4772917c04712850bbe12082ee81b3371c06c8c6ea45b36b40608c6e948b05dc0f98a449de32dec0528abe817701d409b80bb023a0074778815e818702ec0618d1ca45314240a392290a8e08e416d836705b643746b382ff0d4648ae7858042a4533f942a552278f2a1b7a406c0711019481e2fa9206a44b0c241cf52238a0213e629284f8954303940594a5fa4462a8415a8a5ea4470abc1558a6ea443140c719521f815a03ea871c06b21c600da8a1c6130b351cee16c818d2286098c34d873aa43b0c04134521b8a12424a90cc07d1d69485e0c6855704c6485634d8574a42711a4202521181261242907c09504c9483632684fca417194432584b09487290c4a084cf1279296e5248a5509a2250a521c4dd09ae290a520ca4114b5482634e848e8e771cec3475203860e480a903c2390b8e18a2902c2c12081480e16087329dc707dc771520189d639d2375c371088600bc09e86eb21ae1ea484a86d70822079c082804ea1e300a487851ff889224ca8fec44306e20ea28fdc3e700a10dde1ed841f06ed47e61a8869ea30705148c151f78c2218a28fac6110bc947ce0c881cea3e301ac01b51ef8ba62a328f6c1f1009147ae813811e903b112c0ba881ca14f116c088415780d2055c8538034878b0f147e251e9871a1c9a8f3c0bd017632b28f2c23f0d7d478e33985a08d6f1adc01b42378bf208dc3144ff986123fe24a8c43d12a142be05d91e29dc3141c27e4e978ba242ba217c50f085d39560328e54830f018c0c342918a120a42219c6571dc10e9e05f83a682530c2c094443188661a6421848fd84e23a5a0f5c2170dd21d3c47e4011800a004422183d103d60ea240ec58b103a23c28f1c137239147861eb801b0069477e7728110a3bb14242a551db8a4e15228ecc30d0312098a8ebc087217d4756186869ea3a7410c81390be9f5f17d47d7514d85fe4532804c03d015a03e25cbd009169613645cb4aa7876a12ca532ca6514ea0aac5534a65856a0abc53251d19092236c159889a8a330c2c0b38518a2cf078413d400d80ca003289dcb5122cd3d7e7af91bb054e44ea8e7c3930aed2e365c68a608ebf01843af51cda39a136426e8834a39b210426f88e4a397193c323829ca36f132c26f88e082b70c2c0b3815aa2c711c4243515d8cf6168289dd13b22c5415e0488165025507ee0f081fa9e8746dc25e84d315fd34ee8ae8a54994f322c6538d3b18e93d0645f85dc9de3415c0454ee5860a46d2771cd691de207d47744d799e82)) (q (ReplayFast.packedGroup 6 0x24742d488eb1ee2248c74f8cf507fe107c23288f89d3f46ac48d8e9f1d2f3a5c8414e9f91f20e64747c40d02062452746d18712413a2e34d8235220d10e6232869d0d3610e2740c235040d39ce23a840d205a1ff42ed4e65861a06241044e638a52456a72fc5450d32189a72bd0d11e79392e32286970d260bec10680429c470cb41978e1f86be010a708c19f238d37de3499106985b13ac54b478780da01ac616434b8f0e0d2a6efc6af14e5377687d8ba89ba71e5c3e34dcb807236de88291fc869b0d344fc4c998ba208d479f4c43a056158a5c6c3db07c2310a530c6d71cb124163cb878c896b10f425a91fc90bb0f9c1f68c468f37153c867424d80ce47f420e824c8de301b48f0434d8d2e0d343cd86f1007a17442348c9724251e6e0b490dc8de30d3437884730f3521665c68a6115860a9c58d479b90ba19643578f428de30d34378879b10b2326432b86410cb21a4c6db85150a4a47d4042890911f6241447786c71215370615a88909b6f326434a86570cb23ec42a286fd07221874623848511f52166322869705f51e6e32185270af91bc632286971b310d3632a86590de2203c1a6863f0c863cec25980ad19210d3632c807d0d2a1a5c3cd81311b960d346e08859099a217a3cdc07d0d2a1a5c34981311b961e6c0b746f1993202e403e86950d2e0ef401e85d117a6005c01c86cb0de204c442e8c0517ce046c72b84cf10bd2ed65cd8f8517692d8e2698db696932d8c7c28b489ba31abc8dd4dcb8d2a195c32c8693072e10dc2354dc180fa1a5434b86930c5e08e4098885502de0d326dbc4d9172936b632b8659072d3536163829a939727ec04189ca93f301f434a86970cb2196c09885f28f0b1d4c3c290a313f20d2a672c2cd20113266340885d80fa1a5434b86550cb2196c098885d1205324632286971921325e34a86570cb21a4c21a839899230bec0204c7d89ae267a637c3911791300634a864317b313f42954bd78cf60a8a279c40d09e50bc611f81e105e12cee7948e4b04fa3e4214bc65906220a5a1cfc309065e0e7a58bc32d06c121a630088688c2b18542cd4a458b8207424cac6af12d925c60c585fd209d24ee0c585fd0ae924be2879128925317d484348a3839a073c01e82e2905319cc30a859c8f9b0054878479f805200ac0178c888e9b11ec39fc67d015a12ca150c2a10c151cce23d857c8d8f11c42a883810ac61034363460788ea18c2102c607040a046c73047258d62117a385c2c30e651a1e2338ff281af06f40dc87250382035a303c11d04090eb67c685891e39035e01f83ef077a3f9405780b104da47bc19f84970dfe193c8ae868706ce035c30383ad1c0e3dcc7c8870b1f310eb61d68e011f1a3c747c580d10b1212144ca43ad8e7e0eb42c48ded1e2e3c7c385c0d1067a44ca1d6c3bd075a1e7c829874d1e2e0cf4385474d8442066a385c70b1676135c58b473f9ede380c19e80d10e150eb61d691fd1f29181e7628ead1d7a3aec75f82210b12066c84583ac81af181c06b46878a823fd40b8830b06c1035e37f83670d0e378c75c8ecb01ae0cdc39f46878d0e1d347b680d7136226642428ecd0b123aba3a6c6870e7e2cec06b8ddd0b123742303c6ff028e0d9c303470b92ea25c42d3872712dd181e06e873f06860ce438586071e311cfe4ba8967099e149c4b6472581c63f940d381bd015e0cfc35d825b0f4d1c2e1a183391ef11aee32491bc8c0f1a1c06e860713620d0c2c48f748c0f1a1c06e89748bb3112c79b456d80c200da273c5c70ab10dbe163819f03990d96287849486b30df42b1434d869a300408e8bd6869b046c08b8bd8864f0c9c08d81171ab90c9e6a6811d1cc90c7618e8d22845708ac68b431d9bba04646e5422b9b8204646e842059ab2045c6a44185923a220c0c0889a82c300547ae4059818a036c06e8c848067051c914803300b206140b085090c0e374c04b416182c2051c284854b085a17d41ca41d7802a01220c2c1470a1209fa0c1c079015105860a3815b8a121bb207ac079021d01662848147006648a402c80e5015e0b0413f809680b314242a5805906c60d9c18482ff01e9055e056804081eb1884386804280b3142402c830b060e025c76f8e1e80b314242a586591c8a0da2019c05901a200ca05dccff09d633ea019c063245200cc02c84830a5a0cd405d8157028e03d40b0871d0de6395c0ad415d858e1c2a0adc18318f9055e296833500c6016400e8033019a3b240b04059828e14242a58147245203d40ad803300b2057400a8335030a060c6d680db026a055a0c2c1370182055a0aec1b30306061463680c518ee0f9c494405983660ef41d9814700c648a407a815b00660cd42968059026a057438e871b0e321b5c1028c77002a012c0248029026a060c3978db701b601e4708892f0816101c35d87e703ae37da102c033245206cc0a380f502b60f3c0c1818598da031424f892c830706cc05840d98a12151a02cc3bd06c900ce08c811d040a0ef401981b3076601641e78dca80b300cc9148119023a31ba019c6590a1248c410280632452045408c80d9028e151c1698315066a0dd42968327060e0c241a6836f23f6025c05c8033192e327c18e8359079a3254650818300b232420c1c57103210166109822b0e961c9400f907b02ee29140c181850bb2405c41485628067) (q (ReplayFast.packedGroup 6 0x6946678c6303ea337a1a4c0570076248c46d88af0b4a24840d0855305ba23141ff82fd05f2226c328864f0d361a7427e8575122a05f48518753219e11d43588ef912190b7616783170b123302167ccd3059e327a06bc5a51bca035a115c15512e2010a06bc0d70342069c82f40d7905622bc2d280d7124204362ab91e281af236c2d280d7039a0a9416e8317118a0bf417c864f2429035e01d89230aa6236c2d2817d037a063444d82a721460b743ab8753062e1fe486788c508da0bf417c864b0d361a7418286a90d4e13f430089150bb618bc2768d9d1d120d2473040578b4a015c06b9187115e08ac01f88490b0a24840d08653021a20ac46d82ad05ba0c5c46283ff0e5216ba16ec3ad037a1482086c2dd07fe04340c887a98bf21c26181820c821b0ffc44d83bd109216940e688a306aa0bfc1c18867012e01fc0864653a30e161449081a1045602bc42488af037208e411a81c311b60ab432983ad06660ffc0c28ef70b123b6a329c317118a0ffc0c28e3104fa3b6a2c2c22b0b4a02bc2c2803e8c5b0cb411980428b5f064445145858ce622d430990ef0b3e19340d6862d0c5211a434c84b317b108ae8c3891d0b4a08ac49088930ce6184c877859f0c9e06b40d38629040e1a6c17d857b80860cca290c2071226220a149c2fd1e9a4472115c5a9007a23aa086c76f04560c742c48df50b5e1f9439a40d780ae04342d28a8d123a224c49085a911d600f406b88db04720b1c75083670d360c2c8ac816c81af1694546810d112624847b889230176231406b81ad046a148206bc5a5151a02ec4628f711246043444989210af624742d488eb007a19dc3548293110617e4103862f034e035c14c42938b4a2a3448e810d112624842d488eb1e7e23e405d88c51ee2248c2bd8335007a157433b81e10526069c6bc91d10cb6090c2f180ff053a194c04c847b016115ee0e181bd0362081c290c52103c2220a086c5a5151a043430a8920821b0cbc05d85a5123a231446d85a911d600f47b888491246043429081e1110617e411a82071cca08348ac81bd11364744188891b02e2219c04b815300fe375a290c29311f2128e0428df885270b9c747829285cf3d8c2c48f148527106448e890307320e047ad85891e25043601e81b1035a0a3c0d38f3f040e23e444181e11af247442f180ff0132219c08187691229015e086805701770cc488c4057821a02ec02b85a50e1216142c485810af61e6448e88c50b5223ac8d58f710aba248c17382930946128465d44a392360784441835f210512861368cd519a2337422182950d46320c66c8079027a128c27585211c9e460a149c2930f510b9e64a8c571942078474f8883193a326420f88f8852719dc17482e7178633548c887fd0ff611b42768653122a0a4c27f8c83094224323d4ccbb05d2324a3ccc5a515191c262d28a8d1241043605d8057115206840868709198e228466585811ee2247a384c5a50e1104362d2810d0e1316246f28920821b068464985a5021a320402080af07fe1c2403b8c7301ca44f46f2914d197e1dfe457889b054e236a384c1a1021a320405b849700820b946498cc70efe1a8c66484eb02821c223bfc1a1021a320402083ff0e52064465787a90b9a0612086c1a10fba3324351849f1976324c66082e9043a04f403c8cc70886317401787a9077a47f43cc879d211a419c2c9877f21220434054832500c6045405c833502d632923d4c5a5079a37944754709998e0dc42218c9302261c24387908d0f5223ba3eecc93027a331c1b88443094613ac29087df0fba42343d288ef875210441de83c308320e5466148a9834219ac33a8921016e24342c485811902332c25186a11991228665d85d7199520de08c81589057055470f40bb8176224a410d22502aa010a2d0c19f0b42193c14d472986060be2011c2c70046055617f82f8817716940aa86910176226c1ff872905bb0b7419947298b4a185235cc8eb235637e205dc5a502aa1a4405d88af0c2b184c86d40bb817616940aa869104da0a9c16e88da8177169405d81550d22248c6678ceb0c26175c67743ff86021ca216ec32d1c3d05568c385a50176248c309859f034a06ac103888302aa0b742eb82e198be32c40fc8ccc85bb31ac67381f9197105566348ee319a902ee339855b0c29015e2d28057017619cc3098154859f0ba4678415599a633ec681859b0bae156c49140bb8b4a19b4347866d19a616948ca82e105b20b3c0aa81ab034a02ec6718207196a07cc41541558af2327c6698cc50b4205e46fa864f0e5a42540aa8cb5032207c480a88211bd505566698179193e319c0fb8a4710420b946f540bb859e0b840578c8919a616940d581a519c6081c65a81f310d602943ff887680af169474683ff220220dc05d85a905ba0b8416780af0342322466285831a06015c0628ca902e202148d5839480af334c0bc821b015e322464f8c6719f620d402b8833235633c40b888410d4632a467f81550232111435c40bba202327c17082cf108602bc0d088a91912331413e80a50b0633c44848d0309fe1a8c05d8910906f319c67d8cf5083e20dc21885f708ca10dc34e85050a260f6464f8c6711ce238c42a8561020a046c65a88b318ee0b8480e82fa906f23d42d488dd05c20b3c8c280af106e228447780a519110ffe6338cfb0b4a) (ReplayFast.packedGroup 6 0x4401885a5110637e474e80850ec6219c47c8915008e10346d083d1017b46ac47540a380f20d7c8aa804280f30c2417f8042802301148c3889b115e08f40148031109202bc15480bd10ce025c03f81dd0ea61d740b0882b029e0d540518db31c06347470280790021053e18a8c8b0532079c3b784e3029e0d4c895813d01821af46ea4161812e02bc171816b194d02f60229187113622bc42482a9015e058446d82e3017a0e0c18288c506660c5c75d80c11c8d02f617188db113622bc42482a9015e05c41298283060a049c46283171c8e02f4700428385520be446283171c8e0294239890c84a7143444d88af10920aa4057823d062a0ccc1828131229201f43b08253050624320b0c115008a461c44d88af10920aa405780310b4a0cd4415830b07060d541ab81d3034215e416e8f511ede364410981f502c10b7602291871136212415482dd1c921d7c69c42dd81922122051c0291c3a3a546a48e9301460046052837100c200541e880110d6d0a660188299017a033470b4299a45a36f2149ce9b0b1239da142c44300c21f32141c669014a204a0f5c475219d078e2d283d107b9053e3338283050a16247124113829e36fa086cd551cb6046c6e7405780523c4473b8d711e5e38dc7968edd02ee018400a807907a20dc435b4045808a16945468057022616640f180450076169449189211106154c0f588db05260a6446281e1063a17d431486010bba200c31787450eee0b7444d827b05c204340e6833702fa07ea170c2cd037a3f942bb42dd831a0b0c0e6429981760112149c19300ae044c2cc888303d6236c01d892303c624842a980450b4a17d405d88c503c218a430085dd0cee1ff4401862f0fe61ddc14981a70aea15dc32683f51fca23ac14c83150d460bb425b8635121a0e842c6429985320b72149c0d7034a0a4a14cc1b1034e35e42ba857706720cdc3278fe505323aca16eccd1034e244a149cc9519a633346678581066e12820f5c0570226166444181e3124200ec4918827008a0cac16388c503c20a4c18e8c9518be33546698ccf199a01942c08443094204fc0f5429380ae044c02285a50526069c16385f50aea15dc3178677065e193c7f283670533039c14e429380ae044c02282c70b4a17d43178851065e0d841b38299061615047fa41138472078c02280570076169454688271246248446d85f5046a220c170857505ba193c323870b05f623140f0829305ce06b40e1829f021a474407380e302250b9e18e8c9518be334c2c0844319ba188466b84a10792019c20e831b063243ca170c5a500ae011454681e3046a220c490803b1246068c0dc831d03c202ec46242dd8d3a169402b8045151a236c0f18235110600ec49185f51242195c2ba864d09fa245425188f9081a0a4c0f088c507fe0b3e8ef8246852733540d682e6848f02ec189422b848e4052089c76f0256219a086cf0f0b123d42022c0570b4a0114089905f03460432114c32d02a9063e19988928227011402b803b0b4a0684089818f04520b3c2bd83490e7608ac0db82e105260c741d681f710d621b416e886e875b32d42c48cae863b334c2c48cba85c315ec46088ab11ae247c43f81e1062e3342167c0570cae063c02282290bea00ec8ef83ff0b4a044c0d0822b036e0b3c78d809702d60b8446b8863108a323c0a58c7085c30a4c18e858919a632d41708c76863b32ec6578c7305c307dc647884a859f015c2d2818f008a08a42fa83ff045606dc2ba864d0c9e0bec34e84fd0cae00ec8ef81131246220c46d8867122a1ac448d808511f2011c2068c68845708a402b8045022606842d28691115e248444d88db054e32fc2c48ce8845301140f2c62d1055063e11a804482271694089818f0bfa3fe449d81c30c9e191c80a82288227068401d85a50372070c089873b07fe22bc4918883118a2484020857b0086078446d8317075a38fc13a8f108227169408985f50aea1934327864703ca08a63478333034222bc46d889b118a24841538317075907962fa803b0cae477c17d869d0d2213f4457892311b6226c4418867122a0a9c358891b010a23e4023840d1b25044e3168820808b015c02281e30456044c19685a5045607941ff83151bca068445788db1136220c4908667047a0a9c114817d037a428c3a9875d050616246af8d908453169445181cd11d600fc07880f302560f3443381e79a9e0c720f2c5fd0e11044e02b804503c608ac0f283ff05ca068418a803b0b4a16640e781d302fa0a948c388af1136220c4908667047a428c0f3875304521d7408980a10509044e0f381130527319c2c48c5c83cf338c2c48cbc82271e7c08985891976331c6498c8103ea084c221813d2095044e3cf8cfb19a6327c6628c89043605e40fa813d00f222040f38de90e7a103c838811284570ccc4b8857a83cb078c0d08045062a015c2d283ff065a236c44f888911ae1a4411e8667054a16640e7886f02fa09443a9875d050616246698c6703ea338a0f1c0570aae1694339914281af0b8406b8c5b03e6318206bc1f503ee32ca022c0570076169411580d7230e209c457892311b60d241498041118a0b3c18b8c9b19a231946798ce1190e078c0f081e500ca110c1b8813d00f21bac3739065081a41c4022810e852708ac46d88af07fe0be4394829311361a6c44182a71b8a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd7c4418293008e213443342938a6e3692144c10308d60f9c1f78779113a094e29588b484770114083891b03fe040c32c80110b4a143c11d82530a561294383848d076a10b444986130d3e18a41a7908284a707fc144823b8a1e17dc21a41ff820e011400885a512063dc40ff823b0022094c08380451d2e246a144c01108ca094e45a83b48477248c48d88f90476180445a83b50776248433a84ff0aa624543548471081a0a0c2ed88010f5e14bc211825306ea0e0430c891d0ae619347fd857d00820cb4704425388460dd42d6423b915a456c1dd41ff820e3dc44918903017200442d2851503fe0eec49084a9094a13fc2558553122a11c4129829311f2103414184ef0afe160c30186050fa61f543fd87ad04760a6434985f505110a661dd84970c4e18a42288fe71fd2108c2128381123a15dc0d18e79198e38e40308db08527041c48181ff00220eec27f891508e2094c1da85a5050b11942fb862684a7041c00883bb09fe24547b889231242154c25283b50a2a1804351828311f2119421885f7086a094c64b869d0a26157417c8867209a231411d810519323c044414283881a46342774253871610c2105c6730aae167432b8893224217d482f86270c5206941f3846b23f610ac0dc82d301f603e4722812702dd07fe0838903008a246c00881fd12060ec445241fd89722432083c0110b4a2042022c0110b4a204400885a5008a07f444181ff04a6082c48a850100a613f41d9865108d2041c17d420b8b4a004402281fd110607fc105825311b60ffc44d88b91246053c7bb80bb0bea2434457905d1239094e04288f91172248c46281e10ec6245420688b5029e3ddc28a85f5121a181c1a3891c841708a491541ff8c2601120fec045002216942fc814f8c263ddc3138469076502f61c4810080af20ac1968042808b011400883bb076a16947b8808508d2015c11c80bd0dea149c148850d0a920e642d6816a817b015c11c8053122a021447c8923081a24842a98469115e199c494860108e61bd414885db0666240c3fe911508e208ec3fd404580220eec1da8f7108d201144418053122a021447c8923081a02ec46281e11d060414433850d0de9015e23491590d321bd2022c2351d163c12008c0570f32011400880570586236c183805b865e3a82022c0570f3237e400883ff008a016c02b8799118a0b0c12191d91106248401885a5017a00ec0c6892303aa03fc0f0822710ce053c042804711f102f602d8921008a00c42d2891d0b5202f202bc01107fe169402b91a11189015e00881df00ae467c46d41df87fe11dc021405780b6068400883ff0082011419a833303fa467c45783170526077c16b884903fe015c2c48e4d014a03044868ec708e605c20ffc01105ae011401885a5031a098448e85a911d646ac0b8812b1ab6219a0efc01100b6068402280310b4a07440c681de83fb004402d85a52342248202dc0110b4a016c16c874880b715e400883ff008a00c42d288c500b622bc309859f03fa07fc02188830af6236c18b85eb124607846bd801500c23d641058f5683ff06248ec81ab040d07f6325864f0b3505860c48e8080b70ffc46282c30486067c8ec859f22ba074c0e888830c0215342ad822702fa248c0fd81e1238a1d02008c5a5230e004402d88db058e058433d832f0b410586022918702c2220c44d801100b6236c19588c5047e0b1c01885a5124208e40ea817d032200ec90389230c02154c0f0832f1e02177475087fd10060c2c3aa874510ce095408d81fe82c3461c02d835f11b5016e02291870062169402d82350bf2166448e86290c260584490405b8022169430a91871242016c0229187006216940efc91d02c316a435c405ba30e248444183350022157c32b803b0bea248c02d822702c2078446282cf05e90586022814f07ca00542d8856d0fca1b4a0a7c55303fa35fc3a085812389016e0229187124200ec49185530bea0cd4008889b0062169405d88c503c218a430085dd0cee1ff4401862f0eaa1ddc13d831506360c64354805b067a0cdc85a817d03f207546ab82cd0e45016e7a48f471aee0f441424011808a461c44d88af0146236c15385a502c2089c11a8883002223140208333062e016c0a788af054e08d4441831700b6077c48a810904a607844424253862e0a9c0188e3f1e9e3f5c6bd81ab0d621db400a83790f09077e3b18df8829f0c5c44d82a7022a041448a8103120602740438e150696077202dcd4b1cfe07dc8504011808a461c0b082351106226c45780a311b60a9c00880b9029e0c144338f71124637e4042876311f22454023840d1b2636046d081ab036e076c0ef8d751ad2006402d4161808a461c44d80a311b622bc01885a502c21a6c317845104a60c14181886711060a6418a82fd0c9e224c0d08283039d0a66022918702c2028c2d2869b0c5e094c1818883060a219c22886290d3a22bc46d82990d463dc427d89231bf22454042915911f223ac023840d07a2368214cc88311360bf4489864f050705f40c88573214637e41ba8757010a1eb447c80470851094e34e869b113622bc46d82a7118a0ccc18b8253040e0c440be88672142041448a810309f6240c04e8d9d010e38546ec4253862e226c441891302fa455c85189230ea607843b68fd682c33c140a7c045230e028c7b8892311b6) (ReplayFast.packedGroup 6 0x34741a187250172066c0af8d290a921c6421f8729016e34946dc822306ce2342394c1931a26072468e83430172057c38c87db07e2066c69484970a3d1c96689860308a202c42558d290a92037421f883f20c11c260c98d130a2f145c69246eb832614e468940ab81560ebe0d785ea81570f8468d83bb0956343c68283af0d9241d40558d108dcf0b341b34005842a1adc85290a921ce001405c880b1a091b3635b845e83d3006435b81e9006d1b068148d188d7b1874695462d8022349469584431a4616442cdc3ed07690ebe35b90e6800b47c40028194815706841dd826d092e02aa1aac3ed0765088e015802d0c5a343a0bacd1702ea348c478873521521e84111859b017216c469386031a2e348c0ba88f10e6a1eec0c983551a25088e22582230b1602e401683af0d7a34a42d883c71a4d1af60c98d13027642440378d1b038e0f3469546b980d2036c01a45b18bd616bc0e08d150336348c0da81c91a2e34742d8861d1a5916c60c98d1302ea23c4854874b0b6234620cdc3b50336345c2ca85ea83370ecc255819b1a5a39f42f5419b8326344c68781370335180e03680710c050efe1df826e8187072406146b780de01ac301cd130326314a2d8c21303e63d4a2d0c06b21c916360d48d1483d31b2485581e91a31064e2f581930b1a348a0c9c5a107e2064a2c6c1c91a3a180c0e381c11a2e345435b8d1b042a390439a87a10a6e16342d889331a1e34840738e6e832734640e08d15038e346c10d81750392064c35b81950e5a42540f48e7d1a5a175c69246b784da345c68e82752132343a347c6a31a51065e0bb821b032d17be3ed851e8337125c111868f0336160c69581c1039234542f78d1c8d1f1cc42c98c190151066e11189010336345413a81bd1a39194e69684471a4918d621d8d248a2f0f1c03881c71a36145c3db83548c5b0a5468b4517a11a47f42cd85170382345228bc371215207240da85171a3a345c69688fd0d46347a30ac2150b4118161a1815e8c0706d42f5c0111a5517660da8d2b079a47f469245b1842a09d472087310b2602ac68845af838e346a2d0c1b51a2d163624b849f0b19166e24d8d288b3301b401b458d9a1e148607380b08a2f145c290458583e608b22bbc07304460f2c2ec453788863492290cc53043201cc1e585d91a2e10f40d48d15003200dc36886d30e9e1eec39282308a2f06d40e08d171a2a0f1c40e44f389da1b3468944ed826a3442271c3e91cf90c061988301104512de7b584a9a2ca45a426f84d91321128e04c9040894326b4358897488ef1ab44ca442b966243f2214cdfb14a9109e3588a54840b081443944259a86032406f8e268847032406a80db1b5d103e20781f703e634da207cd3303ea38ba1eeca4314b50ec61d883dd1376020c4da43dd80fe020450a43b1927a24940438936875b11d414143839ac2383a1bcc3791c26107c69343798842106c6924355887a14e41e3845e869f0924107434b893e126c5fe4327864e376a1a4c105206d0d1e1e583bf19f10cf635788d70417053c10543378aa61b0218ec6af11ad053e2fa85570c2619cc0a7859a8417155c30988b50ce6082c2cd431b8aa2198c6a843198a1a059437642e7812a0b9a17cc19f03a50ae615c886e85cf0c3c170c5110261016e0c8824900b50b7616e84bd099e241a16ec8fb098623fa169c6ad11c90b3e326864922850afe11a8598847717ec11d42b990a6236446788c911620aa60f080471b023514206810511850a660c6905e85271abc7b888d885130e343e587f484a746dc41a423b8a1e0e3c21b40bd8a1e02f20ffc38d0ef105463568916820f041c416810705722222083c2b5056e20ca02dc3111e09011635788c880831abc46a40118d020114083801100822454424891b02060afa020c1070082219c008804502a207fc1878e0908ee010c160805a83ff041c02280110082219c48d81ff07060c2c84141ff808a00440b88239002201140b8835f020e01044338011008a05c4185815100860cbc011836082a3219c1ff830522a101060838885020e004442480451236053408a816d0082103447c81511cba07fc1ff88c503c2220c18685ff1c4107fe08a88491136025c03f8dbc82a3212448d814d022a05b402084e909d6041446283ff1136025c03f8de10a56370c15f4041822a39a4082912b118a0ffc04b4011808a00440ff81030082094c1dd404180220a4c0838f711246011411d81ff0206245447c840d05121444433869d12360ec449085530082145414c88c5020a13cc0a8860106be48aa0a8c8671236236c0b781511cd10a667d382f88083041c149801107623dc4491829907ce07fc23d92110dfe0fbc144869d0d3219642d287330342010417d864f241615cc07281d303a2092611a8190808309240208ffb20990a660ff8293020e0a2428888670d3a1a6411d88f9008a040c48a85a5081a0a641548375071a24742a882cf0bb6180431342cf8ffa20043f587af1b12109c0be8047041e220a154c103122a246c37f890d0a56145c7e08fd10842369a14cc1ff05260a242d2848b0b590a4e08381ff051214444338699047623e40818915008a246c00888eb076a11ac22b8743124610347538da507b2046c685848b1c250a2608381ff0b4a0044022823b051223e44428103122a246c20686b111b6)) (q (ReplayFast.packedGroup 6 0x1d822d1c887056a23122bec3b50b45055e293869d06220c240ab8760823f04148eb9027023d055e18483030a4e1e7c0ab87850afa3f748e0479f8a4e1a7484947998ae244e23c2c33308e51e0e275844523391dbe23d87f48ec305ac2a3475588f63fac3fa474ba17e052c8f54317862e272c040807f151d0c5e4cc8935010e254a026c06300990bbe18b82ee8e93378c8f38e2a8e8708fc34147418d3a38ca39ec1af040d1cee337868d054212ca39aca5f150e2c341538abe8443088410e8f0e8e673fa42d147318c22398a35bc1350d6d0f262fa90c8841716cc105414f8b66053a1a3c3c9068d1cb62da9216801b04fc0064729888636d21dfc43d077d15d62fa85748e4f038c04b46878bee1a1a1cfc2c7073d1c962ad88288e13018491d456d802a15b2375c49b23fd172e2e5873a8dc3142424a44338cb610ca1d3c075074d1b3634c91b0820f041c8e845858b0a46ca360d14712891af65328ac9152d1ade0318836830704f40c1468f8a16152a0ebc1f503ad194e0328df28c6b18d41e783c7078233da31ac63507b60f4c67e46359f760f8467a462d8a121512283c507214d0a5e2fc829684030ab418b82008c37184c78544038776100a100c2410401185628490968c1b19644044609870211bc04087128c0b0e847de411f810e047a2f8c5650dde17c219fc33f015d180e33b91c68b0b1614263898c8b0b161426584d7168916164bc84bd12f5143e287848c881f16142078d348be308fc12a43ab820a052c18b904307560bba2edc40d11da176a2f7c54f08990b0619782c08bd70e5424645dd85fe2c5a2ecc021070a489c02542d185a222ea2d8c13702b116be30d869e8b570344406459b80fe020c4ed45958a9e199431e458d8b4e16aa2c2c40f1c5a07e471e45778c223c2a2bac5c50ae91126224853109360ea46e984e08a6f0ccc35445358702402a176c5dd1dfa0bb228bc69904724322279c611014d13b689d8b51153513462fb8fde88a71844353444d8702158a212cf911eaa0ba474c43af861a062438542c1860e090c90182c1216e0d821aec32f08e50d0e0408083138d0bae73d82eb09ae13745c441438286362c6b581f31b050bc634d836085d739ec5d48e7b09a22e3a14ec69d06c509f613e89ad133212e44d140cb81960a746d980d519090a7606480bf18e909f613e899d132109f62678f68848b1924328829c8447195c6b241ed842607d4825405980b210920f4c23f03020bc40f08f33023609520cdc47b125d065e32d91d4832b0e241b24193871a12440bac64d0e4d057e18784528197032c06f8eaa8287050c7a581f71de5050e0fc81f51dd503ae1839204818717c40bd40ab848a4872003c5350a3d00160ba8143000a02ac68b80b7016209b405c80070d9241a43604007800a001c69180c318a603ac35b90e7077a0eca002c175000a050e687813d1a2100160af8d270286001c69180ab1a2e03ac0618c53095634a41f0852f000a1edc36641759a32050c0038d2301d602ac68b82150186314c35b8029103642442bc83b50186314c07580ab1a2e0ef4002415f82be004435e415f82be001c6918f891a4a34b468c85d70156345c0a180eb042a37d439a87830c11057e69680071a46050c07580ab1a2e08540618c53077a0fb40028d2b100e160c30641438c6a349c3168652800f14dc0558d17000e349c0a180eb042a030c62986b70325050e2c585890d7a34b2003cd190156345c0618c5301d615dc69680071a3e050c68881410d1d050e0558d1702f210f40618c53079603ac10a86b700521f9c84886e10d9242a424b90e7032a02e40528142800f02ac68b8179087a030c62983cb01d6085435b8029000e1f9c84886e10d9242a424b90e7032a02e413e81438162343a003c43d0186314c1e580eb0156345c10a86b70286343c0af81950e6a41a436491f121ce001c05c80b1092e0d720afc1431a1e02ac68b826d04e205d2055cd250156057c69140ab8156349c0088d2b0b2a166a0afc0ab1a4e346400886bd1a5a175c0088d2b01d6030c62983cf03d21632055c5eb0156348c07581a91a2a030c629801902be1b443a786b71a32084c2c240ab81d61adc0618c530b2a06a40558d151a52006421f80dc81d7066c6938d1b01d6004469581bb035e345468b81ed0d9241a40cb8d1883db030c629801907c216620cdcd1b002218946954193879e07b20bac4f31a39057e1e5859881d70ebc68b8579002234ac30f85d11a5a0ed42c58d2281bb0f8429782eb0b31030e2f581931a26037468780c31a4e180c0e381b50382072468d8d171a2a347430a834304ea3904854874b0461030e2d785a50d7a34b41fc80dd1a1e064c68980c30b6234a422681c11a2a04dc01586b70c2a06d40e48d171a3a09d48288e4081bb16940af8d270d7a34b407583f9039234740ba8d29089a066c24b81931a26037429881c71a36088c2f7871884471adc3024175832605d4689419b8326344c09d8d2902eb03742d8415f8326344c276822281d7064c68980b101d634740cd815f1a46145c693415f8336348c05c85a50326344c0e086bd07f2345469685b11a5204ec298849b038e346c35b834302be05d438e908d0bb1066e05c81931a260fc40cd8d290276088c7f18d26844716bc3758615044e064c689860308a21c2469183f10392) (ReplayFast.packedGroup 6 0x55c2ca483f82ae2aca32fc1571465048e32c8329058248d432f887f109a27ac59f8b57020a0e7441f840d08da048a426c24108ea213408288810c7b15440f0863c9103132c4c1484d93ce21344f8487f90aa2ac45568ab910e7041423a883e8cbf26e45188a2f1472286408284751fb6154432f87d290d708f42c6486383b21f92426cfd90739212e16d836689eb103423a8105206a13d23a2c2970cb214443a245a7820a22d44498515062a40da1e2c661047e153c2d383c4908b11b490c4121824213d241fc8ed073918f67c7863c907319d429486a88e8b0c143a248378a4a238a415c03f039d20a611f918e904f209c414841d0836363a414cf950842364a413cd951f42107c7cb4823865e15ea410c51110410b8618582e09043059c13f4265812a099240dcb6b1302132c5a9459596c225f42658b4e878b1654621875b06ea0f1485f481196ca130c5aa410b821608a44084813900e42e2408d02f0fc920360a3812490170cc42394807810e02044a4410ba05e042c27f810b0ec6203a400c1e105d9042e817810a85a72004580410b821623ac04282d290072d9430d8ab48fff1ab44f647258d5a2d6a390c2350e4107ee0fd8824858319dc160457f833e1c920fdc1fb0fe1042e817810b11b908de323872a8217042c3f288e7046e22e447188b50a2a184c785857f16962d34557840d0aa20904331808908ea2d1473688068aff00442bf465f8482198c3fd457f8ce61ffc474423791c6239c7b888df08e2197c5b88b6f0aa2200c2d2880b0c0215fc7858237157628ec1208fb30739202e2a8840d050646bc28a87fd10a22aec12086670ff5200e2a884710702215c3ff87e90cba19dc35f82411575197e34084710702197c3b587ff0c0212f433b867510062d5232fc38116da153c32f84bd18861ab45ab824116ce0d7455c48078d5a2d1a401c3810a9e197c25e8c430d5a090455a8f7715611fce3578b008fcb231c35788ea8ed710343b5410b95ca2b745708aeb02162ba43f28ae70c261fca3f2c4bd0b4e2b7c33a87fe82172b7430886ad0fca2b8a084c109021641923ffc40d07021b1c89b876a8fe72b748e187e5897a3ddc56f47dd8d5a2b8a3edc6650a9e46023ebcfc71f8613ac75144f78dba13da3e5cb4d213e2daa3e1c9c3030227ba3dfc5250d491dd61c08afc867305bc7df430386720c0a3b8c5ed23ed1d36049872e8e970dac1c2436382d20d8a28fc5f70a3d1d167be81108e8311a42e2873b84721d9a139c0d70192103a0cbc5f9032d09c613982711c7509d613a8f30878b01f424a41e98fd21fc43b687450eb607a21a4c47506910d1e1a38d0d078a3f3216ac30701260b5482081de868f37341a38d008e2319dc38847398cea2a9a388c11102270cc4229410d8226043408e81171a811b5608c800c8d1b1a542a243698d2e0da20fdc74503f519be6d18fc9083e3eea175c5f922b109f6175827c889700bc225908e8c1711d458845db803a046c65543fb88d20fea2dfc49d0305147e32c917285470a8c16480b084eb09d472844f1852a0682262c3570666090c33b829e889f127c8fe4445a00a060a1a1c30d031209aa19cc49722822da426289848647142c41c426585860992181d14113462d6426d8ba885df11d408285da854316a42a7835882af11f491141498b2e152a08fc31110cd040632486a4809b0c440ab87dd0686013489181570fba0c443a0804d06860a842df830306121a740a48af91762041417782b316a226b433e811f1732452c04383390ee21dd43df87150fae121c227832306ea107c0808b808673041480b831506721aa4821851522c21c42177c69d05de111403e860a888b2ec41a0c105217e1d4c3ac876d0e2a405c1a0904285df2ec40828483010e475c40187530eb22b2c819876d0e2a19f434641498d620d0a08fc2cd0fca1d32026c3430d621d040ab83110d3a0c0c18685bf05de0d0c15081f1009a2e448c28b5b09aa3b0c4d2404d8d3a0bbc0268ec315e2257c8c284d515c5013602689f71d8624c426a918513d90136082804d023e01fc7618990823f200c56082d113220acc3a5404d820a125c238808721be047c8eb81490ea61d6481987150f860c8c278844f090e111420f8021009a147c3ed86d4868740c43ee830911b50bbe3ff847b0ef21ce439d42a182ae1d04186831106060c2415082ef06861ac44e34343861a0c4418483030e820a84177815706861ac45354343861a0c4418483030e820a841778157020a1fca177ca751382041453442a18f9646142df815706220c34184869d05de14541a182a110161a743588342854319bc23d82a08687351c4a7918515060d0c26a8a8a85df1f2c8c281570e820c3418885bf06060c2434e90c10686201c4068a7714d62a541778a82901b1ac4405ca6d099a29c2403ca990d6229e21a1c47b076a1cea177ca8b08e20dfc27887d30fb21efc3bb848705de0d0c1688a668b7f0c243ee85bf11b6055c3ee85bf1bf1200e7da903b05dd1a3680b8f83062a2ec48a58d8c8c17182c5cc42a18d1a0a8425848018d622d6a3f9c6b1152916fe2df87fe8e9b0ed43a647e58ef21d340b783eb243d1f7e01e921e8fbb0c240ab91788fab103475447cd9caa420436147cb82ae0c34184903886872a2c1a1894e8f5f149c29b47ad89ae137c4f4479f8a4e))) (q (q (ReplayFast.packedGroup 6 0x7723e1cb7509862dca35fc4d9098e2e92331c06d006915e62fa82898b8e473a0eec1dd22f202f41448f430b8e1f0c2bc833c851307742fa91790512233426388c68c1711a42d641dd83ba12f646584bd11990ac658e860a83bb07748bc82b1017a239c331810b098e2332331c0930e9a06542b1c3ff0571077633f81dd0ac60aac42c84bd14e516b62e885ac8ac7077445981dd1e8600448bc81dd05d6247c444823d0d0612f442641dd9ca6077223bc5d10f8507768bc801108ee042c0ee84c7123d0776284866311ee077403e8eb5092a11b41ba880c83bb23dc28486630fde07742b184c71641158e2a88563234a1afa0eec7f10eb607723f7c75303bb07742638a7288ef02f415891790a12198c00882eb08ee3ad424a846d06ea1fbc406c8fb11a91fbe11e888888ef142403e87ef13c228ac23b86ed07f61d640a383890e2a04940238b0a8fdf01f428488d707f61fbc3f883890e2a1d6c0ee89c1142229bc3768047101923ee2a88c4291ef142432c845b11f5235e42b837507f7142437683fb01da0eec2dc9212871711941c585c50b591c1e0be868288ef077453c42b1817a3ac418c90571e8505d61878e9c817b02f448480bd09ae447c0ba84dd0d5e02f41488b3482eb132c40980bd817a240405e84d702ea1abc55141ff8a1207fa0bac4dd099602f43578aa505222aa205ec6af10661abc48986af017a0ac447b896911ae130c4b1817512d902f635782b112de11dc14886850562235c4b18477017a24e4008914f128e0b9c493921b0a4a02144b58965081a011c79c447788ee0ac635782b109ba137c26580bd0e0e0a4457f8175871a05d43fa4707802228a45818b1f12221c1c28885031612277c5938047081a17146d442b18d5e137c26582b1017a0044085892502b624cc173816a92670a4448fca73144a453c59040bd857e24cc48f80bd00221abc23b8197113a259c4b785010a163ddc4b589650c020e043b5492d925612f449644cf92ce133c4b64933817a239c48f8476926324c4261892c923f247c49988e7017924ce357892589ba234a05ec0bd0d5e20ca05ec0bd123f1abc489c4d7119502f635780bd09be244c2fe88c7051317141444913817a137c360c2eb021502f626b867f1f02137426f84cb0cfe0b8c36086af00222c7c58180bd16124884593840d0ba23e9247dc23d11f5244658f81ff16052426357897292031abc4aa459b9fc2166c4b348fd852245e247dc24114d123de148847691eb1abc46c48138d5e2c8a403c8071026270a41bc65b106d23c62e3917691df0eec1fd48ed87423d92473c5f9061a18321bbc06106ed10ce32a84328afb155c2be4823865a208a2edc0670bb5075e03081d6800f10fc00348858b8a2212175c5d105d507b603281ec81bb01b406e437780420dda219ce7108650e9e00b83a6800f04ec00348e391c6135c269896291c7259c26f8afc91af137c46b48d191a212f426b895c91a3256c2658aee90e3137c26389a08b3f17e4306459d8732100214cc29911a2186c46882430cf60b0c0cf85bb0b3e023c82286130b3a1654326887111c645e2438c0931d6a21c22cfc243058619ec0cf829f0b76184c45a859f1d4a02c2471c5bb007a484c042839891a3077c46848d7898e25a2468c3ff031d230e2bd847291830c3c8b5460b8c162c3a231c463071210c2459cb21097a2c52455cd07135122a618590f4914b05942868ede914703b42a548a182d245d244fc30904660e8a44ec67f110f1abc5c34885871a45da10ac21521c510161cc8404910301fc8e9487f8372101232fd0890cbd18c6238863090e30b5c01e809302de03f2431caf50996257a426ca2303022c521eac0471099078e0f18dc919ea0f5467e484d81020012111c31104450a8e35786ad14510a6e33b82a30535212e2869022907f06343854837861e46d2401c03d059a07523ffc4cf097a2de23eec5530505114e2298c7d17151f0e23483bb21d91efe0b486ec8e4b05a48ee468fa25e2d9a1d8c1810761197e47b8b948c7b1a4c317453d8d3214f431345a7872a1fd22cac3b30b3d13d627a894b09962a2227ac4bd09ae2532175c23505d51346166803d02ca487a229c4cb097a264a1d1c2db10c901ee238807b217d0c6e0b4884a860f119c34742d58482078427a410ba05e042a091cf3508a5042e47587e50452048c16a810b02061c9216ac12311ce1f9416a830704da15dc7858601073e0c6c16081050d5a28d44018a8316ce153c11f8f0086371f943ff8f0b065e042c32c8511061616bc85d43079c3e1f9216ac7dd0247239c3f288631166048c16a8307106e2142183c10b060e20fc268831b0482060415582510b1a1d4c3b683a30ce6184c44987bf062a459c5af44d191720c6c1208181055616341d1c15716b90c6e0ab8a80860f196428483290cbd0b564598863021619643f2850906520a4447382d50aee2154042887111c2237443988e885ab239c43188b30246042c32c87e50a120ca4148923505aa0c1c7b8831b020a134423a8a7f16ae060415583a289a3041412085a70c7a22645b683c583020aac2c6431b938627ac3e189f108ea0c6a183d23514ba273c558823f030211d42d38ab70a9e2b1216aca13137228c450c823f08ea0aac2d383c5146d048e08586590fca1424148830705aa13447be81230522) (ReplayFast.packedGroup 6 0x3b4c1fa8ef1083a3b52096c2d7058602cc16181df1ee2055c07f82d9025a079e51689e515562c345928adb165e0b5459e412d8156057c16b82d901fe077c284859502160ee40b5812d03ce28342d48a0a83cf14242ca810b02960b040f383c3064d0b0649d81e707a23612096c03f0e9102ae16b818d11e202ac12f812d10f102ae161818d1f5e057c16b80b50c9e15342ac82d901fe077c05582690d3a0b041d5894312b225d44d889a3133226cc4b0866708de09048c08e28875723c413e816b127600443a442c187c63eba139ca2d13ca2c341ea8b1a84b3282c59c8acd17660eac57d41bf93a6280c10089d882bf057c0e2840882bf132412c81bf05ae0b642e882c104e6057c1db84b684e70b0c16085c70ba2042c26486f901fe3dc416c825904be01f40e481c5037e169416b81df0cb61ce4493855d209a11b423f82fb052a09cc4cc89b3201626ba39cc6f900fa0a4491082fb052a09cc25042c18ba20b5c16c85850586171c2e8810b09921be407f8f7105b2096412f81c9038a06fc16b81df012a0b0408585a50e72250c4c589b3135e24d4023837d213610340ab89a68e73142417d86cd80fa09cc3be82948993058426482d90ba20b5c25b82c305b20b5c2e88585037e02ac33a81df0f5d132616182d7099202bc2e8847b0e71132617385d105ae0b641818157037e02ac7b880ff05b2171c16b8873058617440e481c5016a132408545e38a1a04c22bdc69d0a8d11362a78471089912a616182d901fe077c2bd8f06860303fc0ef88671092231445788db0756245214aca2d1442250c50d89bf07562942096c48b013103fe0b084a906021b3414a818d058620fc34e824301fe04b40ef8faf241a178a366c03b05290c0614a81df053300ec05e42958532253c18082948d3715744534295852a12a604281df22f1128e35786ad0cfe41e45db8ad714523bd45934295929e252c14a920f1ee2077c08185e2852b253c0ef8677052a128c0478323106e149c36644a3929e0a544a581df0d361f7c251869d0f3e12a23efc7df1267149c8e047df83be253234dc94f052a077c4a5869b09461a7437a917886471abc19146f588d21bd234dc4050c2f05bc3ef43b7906e185c7bb4295929e0a54121894b076e24cc047860307320eec0d3869a92673dc40ef89330ec6178a499c67f0d5a1abc87c8f80876f0a544a78243129606a4301808f03be3dc414a83b70bc71abc15c43b78ba20edc08583910ec611ac4994295929e252c2f1824301fe077c14a809912aa256e2938405238125560b787df129b19fc6e84295929e090c4a585e301fe0a5404c469b880220ec08542958cb6077c4a5894f04863dc42f180ff129a19dc14a829f01c6074214ac94f1296178c12180ff1ee2196c0ef870b129a1a6c33b83990776256c085895522e206b414a495b87760e6485e494d813219dc2e883b702160e444ad829f129a038c312863492b719dc2e883b702160e440da829512ab1d8c240c55d09010a5631a81d502de1c3414a80fa92a7068c0d48628886b10dc21a8465072d075630e862103a9253e0ef8948903719fc26b881a929b0a7c74381ca9297077c16189499ee202f24a3c5d1050925162e8908482a7054c0a58a088ab7183c2ad867892731abc47148fb88d2142449c414d92ea05344f2444d8702406422644c984e613223a4c74911f631ea49ec18d1f5e193c133493b9fca24e60b5854a926718d40e08932926f2d245b18bb4926744944998fc5078e3ef2499c3d307823f32493c92712662e6a202c5d1007a11a4202493386f60dfc5c1492786fa0dfc5bb492591060784462414d829a052c59b491f922227d2489c0bd10e524465768abf16fa0eac5864873936624d44d189a712c226bc4c58873128502964fd8af314922ddc5c980a5008e041469741fd85ba240c0fe891a8c1329645078bb9175e2e7c3048b8481bf036c06f8ec48ba7174c16547498e9203340608dba92130e4c480c90107ca0f641ef8cf69077386470d883a870731fc636811d18a90de61bc83831c19240648083db07a63432480ccf907c23f1247ec5bb077123ee8f38c8c87970f2c65f43038606450416048f781be032471a458391ee160c2c48f9e91ef3c842c08f2a87973c841e58f2483c7078c08548d79db635bc0fb8f0e8e6f46e45d78b9f09762dc21a3c7371049078e0f18346907738646f844c992861324526480d9f9e3f2c2eb8f6485830b0426d84c113450b064d684c9175102965c780a51585077e16081de8fdf0264135466d8cda0b6489a459582d61bb22b1d1b71076131c41a44d789be131c4cf44cf833e184c2dd859487172c241c08b128647133c26e84d71625037621f80dc83bb0c3c43c40bd817a3b020cdc2b5154902f635788d90d5e077405e88d722f102f62b181dd017a0c8c0cd838b010a4512191c80d0ac617dc00883230fdd203615f884d03b9158e35788fb017a07748bc880d11ee22942b148fb83ba014c8bc48f78d5e23dc40688fb119621bc4298889013a021c0028047119123ee47e81dc91ef45e40ee88a501792036357880c909b01341a7c5f9069d20368bc880d057e2132473c6572369235e33a852707fe14da426c2eb0216134c465434f869e08323bac37d0ee920368bc81dd0bf2013430647ef8cfe1ab45989039145213b48a741dd8d5e)) (q (ReplayFast.packedGroup 6 0x60443542738aa60eb204ac095098613744d0426b810e37f20fdc6ef1af907368e682910ac5057682f81cd02ba45e20e6c1fb039a14340ae867f0dea0c64442888683f715e414881cd20ae158a0e6c1cd02ba017c008826b03f6139c13985c7057e128a139c5030bea0afc1898f6683f702ec0fd426b80be07ec0ae81cd0bea195c40480bb057e0c4a134c90b098e23a2133c6ad22f50996823868e84c71abc46641cd84c607340ae889c84c7098c0e6815d0645098e0ae81cd127211a40b591da839b07342bc815d08ee45e20e6c57902ba07ec05686770bea17142ba81cd0c9e3fec39985270ece189c30b81ab1ae505760fd832f03f60b1c0ae830b1d4105760fd832f04ca098c0fd826702da0572133c5c50472200a132c74104c708e40fd826504c6214419783670a820f22132c2c703f5098e2fa85c722e10986197831a84bf05a43734259896e203c0b182c9243d09062fa88e682470bfc196812283f70a640fd85fd2041080616d8169007a3efc865804283f7015c14c41e79cae3ada0f1c69d042107565bb8047149107362e29176814b029441d4197a2f238220c7c50504ed04be0978d3a831b17d42e2915882c3184c2dc8160831316e4309908482eb269c206898a82e712ac1fe4161915a19e4295415382a6218a0a6c93109ba053205fc0bf170103fe07f8ac282af41545cd40ff81fe2b1a0a9c4dd098625720a6c4cb13f9052e0a58ac70cca2b3a0a5c6670cd22eb2097c12f09ba130c49f412f9282132c52540ff89722b2a05fc4b916f502565d384cb1355017e1ff805f0cda017c04a81df01fe39b4704409580be19b405f805f01fe02541d78243033e1cb409784cf0b7600f4008857f05f20744113817d1106231448e81fb124504be04a805f0cf6090c05f8e1082431b1410040bf8586025602f81df031d017e345805f01fe077c0428e08811f040c21a4081872e10da02fc3ff02c2017c7f8808101fe077c704408181020c3c02f865b0a1a46d404a8243107e023c132870b073202fc7bb83b70dea1864085803f120102fe30183bb034e06a405f840103c502560408175024206340a68095118616141cc88ee8243017c04081750a1a0c3c0ef865b04d6098c460864b034204bc05785370e461e1443c81210ba207342d784c50d4d04861c8810b200e0ee431a408187fe0202055c9270f95029630e86348103058404084ff1ee21a2c052408180be3fc40b080810156024c7b88121101e00f42e8814b0776167407f818d107e15d434e920d0131052e04080ab0126048440781df007a017c19c41219ee203fc3b180988157020402f80ab0e9a3fc43b181fc815703fc7b8805f06861a2c04c405989e20162040c05f1fe202ac13e8103010102ae3b1808180be3fc40408f71075e029607f80999246219c462888311f20aa448a40818102017c7f880aa810302647b8805f02423fc40ef805f068603fc0f3893d10e602940ab80812245048602f80991ee23fc402f834303be05cc07f81e7084e0484439912302a6418c0238d591aae0ab456881e1153d048602f818d04ce09ac32892088133026402f8ff08133065c04c8f710cb6048412186770901048607f819701323dc402f81df024201f40528189061a1fba052c0a510e6079c14a891f0296055a090c1df01fe02640cb805f068604820cbc0991ee2017c07f81df0a123fc40cb887311f602c401f80ff03be05ac15c8867110609a447c409980be075404c893c83ab06342e58f7100be03fc0ef85090b8e23c4442893b0772004447588051246248448681d502bf0e8440640ab80fa0c02052cbab135e12fc5cd405f82c20ffc25480a501560984187805f03be057c16c80ff1c11057e05280ab012a09840af82d705b2161452084690806070c008814282af2b0c5c98b8f173a2e6c57981571f4609043ed415795862e7c5248e2915e502ae16b82d902ae02ac13e41bfa0d60e047c04157814a053618785e2817f11a40858391077220ea055c2e7014b05841ff82c3017e2a8413080ff05b202ac0af82d703be02940818763073243f4250906b02e6055c51689e515562c940a680472259055e8918153084e011c6b18d5d0ac23552052c2c3017e2a8403e80ab05ae0b6407f81df1ee2244c0f38259052a247c0ab80a50297443c1c084870f7a1d740df814b0e25055e0ef80ff05860b6416b815f015602fc03e865b1ee2244c0f3829504e6097c130815684e7247c0b9912302a6011c69f91270d62041457c415780fa3dc4489891f052a09640f38aa11012055c0ad810b007e0df413489d3141e283450189d9140a199c2a885a9048211d462142698296011c69880c918b1055e0ab88fb200d055e28488fb02160ee440286230d9902fe1ff80ff05b202ac16181df05ae02fc090812d8ec609f2090cf7112263dc4090815713f50486139814b025a18245c98a4916ee2bcc7d1840d020a011c0904157825a12fc501412d8102001414a8047122102fe07f82d901560b0c0ef82d7017e25d435889ad1ee2055c48940bf85860b5c05981df01fe0b0c16c82d7025a3dc40af8269037a1cbc0b981e702a6448c2118c71017e0e0a134c72f03be0b5c0b982d91ee20b0c07f81e702a60b5434e82690ca2124407f82c085ab125407f82c305b2077c7b881e702a60b5c0b982c1860600443a48d631c56) (q (ReplayFast.packedGroup 6 0x14341ba827501ba0114316814705d6351c43388f91136240c48a910311050c262d682748607219c47c889b12060274043837884eb151428686990a92442411c816a81bb1514286862d1f62152418180dd07321d040b540dd9a8e15240b482750a8a143430f862d1f6206e420281b70076004404e80dd018e02f43bf40dd99da3eac7d48dab01b90c0e13a861f10fd09d62a286992211066e063819b15262b1c1538b2484e32cec1388274835b0e6c18181c7035a06e42c18efb1e5220747d6430399de16042c58ced035e32fa180c0c7016d0b6641381910ae23e9420e8d9681af035c50b42d58cd61dec08542d183c23d0485f42cb887a117a161c9d3143643a455f40bf817e2dda15bc02f0886424215ac0a301790a5606380bc852707fc3da8e84841716441dc41ff8876106c40a40cb8162032a0a8c5890ebd034e32482c2818f017c06380d302a2082c16881a905260c044998ce509a207fc04e429385a2065a130c5a31161082e0a880c701a6354c0d4820b01a6054406382611aa606a415f85c7010a00ec00883bb08ee0a541c980bb05660ce4181832d05260cf41bd860485670eec0088921121a23ac12288ec852b054406382611aa6034c0d482bf0bea415c123860c82bf0eec0088923124224340af88ea84c3054442d8e090d5a0c9a122c925124506a644b88d5056a24720a8c0c703520d741228151033e19ec2da89c90aae06a40ec83b3007a228404e85230ca20a52122c2d502a106a60a8819f054a06a419791be82a309841528151035202b4197885109fe472c12285c704720f246b68fe9200106a681f831b020607f20a8d03f01a6054448e40c780be06a406390c5020d06a606382a5065e2144750823907920c2c1b3854102d9031e06988430352031c46a41a98566017c44b40c780be034c42182a5112e0adc48e88bb01a6210c15b891d0ba600fc16582a50162031c197915e818f0b640d481af018e21f217cc1d904f90b8658282bd16350b7e5bd84bb16850af625d8b2484f70c241ab820c84ef08fc176410d8eda1804777827a81af292404389be81a7017c34282bd021a041c19588c51092034c491839f0aa2226c008855f030a220c2f881e900fa020c43382e11205034e02f810704ee017c083889b109200442af81851106064411c872b028615342e885f1007e034c06b42d983521cf2063c0d7018e103a161c651238d0af63388fb6821b004402f86850abe0b0c19582bd1aa6076444f81691136231443381850322043411f807d013a040c2f882550c2a245431b87530a2a04148b042bd85860af433887a2857b1a1405c826d05860cd415e876520ea017c2af835f047206140c8888305b20b7c475900305f202b420742c38d0a157c15283431aa6236c1618085068a0a444ad4345810a23e449080110abe0eec486847711d60e541d0837d1f7a3ee46cd841d068a19bc3128f7a8587157c18082c3099d0d0e6a986851c110be648684c112350b0e02f803d05f2092416141e9830207a216ac05f06be064416a42d980be064416c428f851e072a17cc5c105f10ce646382b511150cb644782b511950c9e44a82b511a50c8e3ff87c2863714ac428430f920a1d2a186c6bf10210c0e6e088cc860319f40568fdd08290b9e026805f069d0b6e051894885af20a454842c18c22251a157c1e5074509de184823321d507a60f48824808b1abc13b815d008a2352156c04d06250aae3088f768527232415a888c808b1a14022426b80be041a03dc381090d011603d82770089044e33b811280f7017c03d80bb055901ee357807b055e0a4c13b917904ee23642a8801102ba142414888b1047e463c13588570fd21fc43ad90bf00fa0aac33088cc85574794236848e84d70a441ba837d02161b843fa807d08da42fc3a991e50cc20bac512407b8d5e0abc14982ad002209dc0ae867f04d608fc03d918f05561d8c16082d710ae1fc43ad91d7217e288c588859b05d6041416683911d210b5e1c0877505d6288a160c67f13b626dc17584d30fc90aae356867f20f20e2c7c082c110ad01ee5db8b1913c61d8c1c0808700f62cb2135c26b05562b4a160c6ef23ad0abe3578277111109ae569838104d50aae3568ad709a61b02149c5d504ee0a4a135ca69143a09ac4ea419b855e0aac0cd42af94e60abc53142ad929209de156815d04ee0542143c047081a36a213bc27705aa0a1c02b4277850e1a04156815d047209dc16d82d70bba042c26c84d310f6217c47988bd0ed2243c08188fe84ef08e415683010d5a0b9c1568957058228f45bf827715790b0617382ad239a17447b882290cfe2a7418182c107ba04bc5298a1f2442293c08287d48607274450383c513790c06163832f02da0d9a173c6ad00be0ab444a42d984720b6c16b42c3833e0b0a16bc5d10a650b0e01e8a44855b0ab4051826184720982156c0a305860a94197835d240619fc11c82ad05e244242c242c3814608e413080a324060b0c156c2c70522142419780b1048a0ab216ac2390b760dba161c0a3058e0044901815d013e0b0c3e88e070ba2042c1ae84d68587028c901835f058e004433f82c305aa0b5c2e8858485af027c77d83b11c0d0b5616180a3240613d2161c35d01450b060c080471ad50ab604b848e855316e42ad429b80be064214cc1410f050a56197829a84ef) (ReplayFast.packedGroup 6 0x3cac7568441043204dc3298d6e873703440678f2507360f8465f80e3007d0e6e0678f2501a20c3c79080511e4e14bc7918f2708c248045ad430f81a2033c792800b078e0c3c1cf85391d5a038441a430f861e11ec1cd9012873f0c3c24b80cf1e4a0f1c0688483001625fc27080e30f1e254465f430f819e3c941e380d111c2127c71a859703ff3ab429c88e481a3033c7928483077a0d74068839f1e3e1ecc0ff8f2107fa0cfc1878d6e867f127c19f80e31c6907fe00583f1197e1bc436987bb001a07fc791400d8a5e00321cfc0d106ba0ef40678f2507ee0fa465f8f21071f35bc00587090d9e1c7c1c7849f1c6a165c756853907331adc73a438f80160e3a068c0cf06ba03447908497077a3c94241800b1ade0c3c78f83f7197e0e3e1bd8f22861f0efc0108421061d03461de8f250906002c1f883e9197e3c7c00d86f10d963c8c413878b01a10cfe24f80b11c69033e067846b067e3c7c791836d0906002c1de838f012602446b78021083e0e143c687950f2e1b4c3848cbf07de1c9c790844f1c690e3e19f8f23071e1ecc78f80cf00163dc47f883991ade107c4c484c313150e664c3899a871f0ef478f836d0906002c24b8d6f0042107c1c2878d0f2a1e5c36991fd0e123c841f78cbe87170dec6b7433f867e0e261f9835c867f11ac067c0cf1e420cfc7f485bb06b90dae0fc81e6867f143c23d835506b903461b68384819f120c00580cf1d5a034478f850f0f660f041b5847b08920032068c389071e0cfc068838381c63f921bdc3cf024d0cfe79184431ade0e3c1c480cf005e106408583cd1e520cfc1e78e6f197d0cfe7568e35026e018c07d81c1038e3b6c78b801f03f241dc1098f0e81ab060c73a40cf8016033c1c4838f1ade3c8c06a900701c232fc71a8299879e077e24f81279b6e1c2206acfe501a332fc1e7810a819f002c78f850f0f6611ec37185971e4e39d471a849d088a1baa006c52b1e4d002e05c80d11d5a002c792833f197e23dc06a8ded227a0034067817117d640fc25b851f08d5033e02f80d11d5a002c792833f197e23dc06a8ded0b2e003405c80cf024e30547f7809b0a861dbc23d842d10f2169a067c16b03be025a006c0cf1e2e0344756833f197e23dc0058f25001a3c3c10985411e4e14b406a8ded0b2e125c6b7806100520a62006c0b901a23ab46b780cf1e2e05b408a8e7506f63c740068f0e86f70344756833f197e03546f680b911ee05c4197913c819f0cfc65f80d51bda0344756800b1e4a02e460a84690c4605b40b880cf02510a6673a82991e450de602f8096867f002c79280b9065b00fc121c3f906b9002e005832d1e3e02e447b836f197d002e00580b90161002e05c80af06ba0cb478f800b1bda02e473780d5197d002e24b80d11d5a0de41968f1f1ade02e41ae8e6f1cea3c3c791800b022a05ac04b835704860cfa005ccbf002a019c2288cb700161b64795908d09c63c841e591fc86f30cb478f837901720dba1bcc32d1e3e0de402f8d6f00ce03447568cbf0396074c00a85990ae21b2c36b88f701aa37b480d811523da0a6a1bcc0b9077a46b4737833987c232fa196c0b9065a0ef41eb803f197d0cb66b7842100420dd4228832d1e4610c41b6838500be120c05c888d0136020c6f6432d865a32fc6b7879506710cb66b780b9007e0d741f884991e410346068832c868b10842ec40d1868a03446f643458172036c65f834506df39bc1aec0111e510d1605c805f012e026c8c980b08687017c04f433d80be026a19cc6d30ad90cb60628e34864f1a8c7954309823239d2181c11d1ffe42ba161c3db07ca0f3c78f8f2909c63c82144c6a31e3909d65fa869e84e306042b286ef21690956403897913d201fc53e41d588e2021c869412584e222ba052c05f00f70494052807b03aa3ec406e837911b904962a2850d0c5a0272052cfb101ba18b41c9407b9f62151434c850d00f6037402281250c5a0292127c0c710b1029648483930149075606e85450a1a18b444588df010e215203dc24f00f6173c2a2869921a904960dc81c10c5d01ee7d888f9113618b47d880dd024a157c055824f02fa1514286828903aa095403d86370c76159a12acb4d04ea1fc43ad825704aa031c11e8ac284eb36241508b9f0c1e2e720eac7c10f8a1fb43ad8638824b226c316824f02fa03742a285010a1a3ec413a81d5024a240c04389f506f627ca092c24f02fa1514286862d1f6215240a3812501ba23ac7d881d506f623e20eac5450a022454316824f0a8a14347d8854903aa0a26427890283ab05f4286814705121f148b1812593f60b0c12b87590e2a04940c581d48587031c28b8858851305f40a387170eb6095c12a80c7047a062c16142758156282c5d98b9b08e2021c24387c50eb6095c12a80c7047a2b32127c0dd0a8a1a643168fb10512093c30f8de50a8a14347d880dd0c5a0e44181424f81ba3ec431685450a02143434e86990a920c2431785a50b9e16ec13a80ab0722093c052ce7d0149093e7bf8f03200e07241088d9f1c1e093c7cb43099f6218b42a2850d0a02037434c862f0b4a173c2dd827501560e4434e8549078e0c247bd86351dfe401c0e482111b36382c7c9824f83f2093c50b43098a8a1a6431780dd1cf909d65428b6b168627cc5a68b6116de021c22640dd9f62151428083090a92))))) (q (q (q (ReplayFast.packedGroup 6 0x164c3e786cf09c2120c0498cbf01da0d0a049c00b0741013e00f8f1f000214b400583c1009e120c0548e35093e024c3e440a98002013c00f876f1e3e0f04296800b0b2e3ab473a80b101c632fc02ac01b00d200d4367871f0d6e35ba027c01f1e3e00840058d6f1e46013c71a8e87197e0ddc1bd84970b2e0c24756404f9e46110c00f8f1f0782002c24f826f0067013c3ce401f803e122c010839a803f0004296800b00663c8407a8f251ade3c8c00f8055197e1c241bd86cf09361c7c793854107323ab202ac01f00663c84791844301ea3c946b780010a5a002c1fa8383200e38d47568063061202a200fc0331e4203d47928d6f000214b400583bd079e0f3465f8f290706401c0e081c71c6a3ab476d8f17026e007c0fc830900a903d60198f2101ea1edc08c8f2281eb00cc79083c7087a03d465f81831e4503d601980f508a2008400088a30685060e000852d00da05ce0cc845882330f1c005908d214a47f424b833f074232fa07acf21023203d465f83c7071d03d62418f21078e0004296800b067e03d208cc4831e420f1c000852d0016125c07ac4e101271f1c3cb81da80670084000852d001603d465f83eb007e0e6c07184831c6a03440198f25073e13843e3907501a900ce07a8cbf07d600fc0718e3501a200841cd80011ade401c75680330126002c60a8fe302e61d542168fed055a0b9473a811917c903d66b78021001603d4792839b091205cc20c892f03ce07c414d88d682e73fa483781678b660d7207acd6f03b2033e00583e10e121b4c3dd8061000214b40b98458804335bc73a80f51d5a033c65f801500c2008478f8001022a14b400586b70e3a1c6c85286d70e12012c20c90c707ca0f3c7948f211fd216cc83740f5819e32fc00a81150002002c0b38e7501ea38d42cb805303063c940ef83391e49060e0b2800b0a823c9c79184eb107903d6005813d056e150479385bf0df6419c0c180f4856f32fc03080291e4a0be40b982b685f33c9465f800b0d920f8438442b7827a002c83a87050fce400c0f7831f04da0b941998f1c83bf00c40ecc41d1e45033e0108f1f0002033c756816506dd033e06780010a1a0cea054c1370b62127c0548718819f00040108f1f019e0454296800b07ea0e0c8038e351d5a16c438e907d03b23c8406880d483b3008478f83831c6a045400580010a5a033c1fa90071d5a16c438e907d093e0352093cf2b04323c5a067c06700c63c9475681651fc90086000802100ce01840318f25197e3ab40b2832c80430dd4000850d022a008471a80cf197e0ec4071876f0166034c24640cf80160ddc7914021819e1274793802106ea0454000852d0016049c20c804b0db61c7c2d88ead0a8210c2093c00103b2008408a852d0016049c02586db0e3e16c475681651fe2262c3578964819f008408a80cf0db6012c093c41f1e45033e005804f8b260352018c70900c20dca003c6250c3a3c5c79582190d8500061ae80cf00620ec465f80071e3e3c8c1b68001009e0ef400583ed1e42110c6b78709083e049c364849709361e247938e67082100c67918001009e0ef40058e3506ba0fb41fc8f21197e127c0184071997e002c01c4031824e35ba003c04f071200060678f25000214e4756800701c20cf2003c0071e3e013c1de800b1c6a00446b78f231e520fdc1f48cbf03be3c82000cf25001601c40188e35000205ce21d8f228003001c78f804f0002127c0a08f20800305cc7908001027a39d20ccc41d1add05ce0038f1f009e05061f4835c80033c9402783bd0016000405486c90282198c65f4141800e3c7c02783f706b901c602783af00e102a63cb90750752003c0544071997e3ab402783bd1ade002c38486cf0e3e0e62018c0e11081001e792804f077a033c00580311e4e14bc21f81411d5a001c71a83b1197e1bc436987bb07562052003c43f0a5e127400380710f621ee41d58458828339d40188f271e4a05cc71a849d087e14bc00581410b7e1c0c3f1851d030713ac7914173819e03841d8816d056e32fa018c3751e4a013c067800b00623ab40b98e35076e03b40b68171102e045417c8d6f1cea125c7a2819903050ede067804f06ea00c475681731c6a3c940058cbf0de21b2483a8e750306125c149cff103f905ce2cb83b102e500c61ba8f25009e033c29c80311c6a0ec465f83fd202213a41498f228763038c19e4031809e00c465f83af807a033c19e403181423c9429c8071028e033c00580310de203ec367871f0b6204541a143ab884235ba15bc00b022a11546b7425b84b60272027c04f1e3e0adc65f830f87b6042c2e3835c856f033c7f884b7101e013c07182b70afa41fa15bc10b009e3c7c1e083d91e423cec794404f819e013c7f8880e809f125c1878f210016013c65f83cf056e1e8436983a0856f0c3c79081dba3fa3c8a027c497019e401c01f80e31d5a38d41c980cf00be027420c8137061e3c840058d6f1e46018c06a844306e2045437d907d0f4a1b5c15b8413009e076c787439b80be0272187c0cf072e00441da85b31e5107fe359898281a3125c1d940cf861e3c840678f2503fe32fc068839b1c6a0e7c00583b3092e39d40c185930d9e0e863848d6e83ff033c79280d1061e3c841cd8e35073e401c0ff439f80560f4c1ef83e11e3e3ca465f81c1038e138c8038edb1e2e) (ReplayFast.packedGroup 6 0x2a2024c0311e4a3c8c7908443197e0f2c01940318052007479080091d5a3c8c0058049006202ba024c0091d5a01242a0804b10a205aa025c0091d5a00a400e8f211e46002c018c0e70061012601480091d5a00747918f2100163fd4018c38b197d00a60048ead1e42000424b849b1e4e00c40148f250dc61cbc14940299e4200740048ead005200c47fa8cbf079e002c0008ded002e01b401a86cb0dae35bc79180011bda176c73a40319e42126c7938029092e0024756801d1e46110c29685411e4a0f1c0198cbf01ce02d4069803080673c8c0008ded0016005c03680350da61eec0b9403180023ad40048ead1bda002c0b580b5065640fc0758e7524460c5c496898f020a2342014c497003a02dc24b80291e42126c7938cbf079e045401886bb1ade00247568f231e420dc4221800b001e1c2437186c909d21a8c3c486b3082d00c6790849b1e4e045424b80091d5a35bc0078ee10dc500a624b80091d5a148400ecf211c6a127c00e8f231e4200c437d87a50e5200a49008f2680533c847918e35005200c437d87010f02419c8fe80491e1e012c01986a31e3a39d410e8335027a0ba4192404b822a39d478780011bda01d43a8828880933c8479183710886007401886fb0f4a1acc209403380123ab46ce83c71e4900c671a800b01a900a60058032803b3c8c00e80491e3d007671a80291e4a106479080091d5a35bc0188cbf07ea127c2f38f27095e0514470801d079a019479481c71e2d007624f80011bda01d479184430016472437287030f4247f41e6801d1e5100c6791800b053100a60cc8f22803b189430e812680130074004813b001614c4014810f02b100a600e800902763c8c0008ded0e36419c027401d800237b408e8d6e8013051c79180011bda3c9c00484430876111c7908f251e5600a400e8cbf002e1ae4364907500623c7c1f380511c6a03448574031828e3c9c791800908863c8421d8f25088e3cac01480011bda007465f80170d721b2c3c5848506da012a00ec1471e4e3c8c00484431e4210ec792800107de007478f8051000237b42428f23001638d403a811a805300041de82c3197e007478f83d91cfa3ca200ec0cf1fc9002607180091e5600741618cbf021e0ef40188f1d02723c9c0a3800100523c7c7f280f700a23c847878221005e0f343748f290e9e07040e38edb0d6a3c5a014c0091e5600741618cbf077a3c9c79183c107b23c84794820b1ade125c25580711c6900760188f1d027200046f6801d197e005c0348221005100760188f1d021e0154110801c80ab3c9c071802f1e4200ac71a84ab1fc500760048f2b00623c7409c87e70e3235bc09c80011bda002c08e80b100aa188478b400980623c7409c8f27028e3c8c0008ded0016180411280091e3e35bc00e8063023a02c40a48029197e3f9407b91fb1e4200bc1b8844b051a06b438c80551e2d00a60148118829300046f68d6f023a018c0188f1d044a04e479383bd029232fc01483cf21223c841d380511c6905261de8d6f016200046f6806300123c7c0188f1d044a04e47938147007e03dc8fd8f21005e0f3486b8f290dae070446b81868233412435c40099e4600046f6800b090a0464004811b9ade107c2c341199e4600c478e8139044a00046f68d6f00c6107c53090d6821f018c6b740f58f16012e1c28049883e35ba018c0011bda012478f84851e46002c6b7841f0062161a024cf27009232fc1ae8f0f0382071c76d8f17064e05dc79180011bda175c1408d6e80933c9c0718f0f000237b4005806900920f3c1618f211e5615548fd821f092e454c71a404980d200046f680171e1e1ae436586d71ade047402481d711ae3c5c008804a81c702c46b740cf80a203da058c0011bda047400740a981ce00fa049cdb7006901de65f80771db6002c312861d1e2e3cac10c85a10da21d3c3618d6e80ef15c41f98395000237b420c8d6f00ee022e08d8e7480ef01840008ded002e002c63c404b83763ca2007c0011bda003c018c0771ce9003e7928067000237b400e800b1e46107402586d90dbe1bcc3dd808b001e13347fb400f801e002c0008ded003a3c94791841d006232fc241806700961b7c3dd843b08b212e41268f2107d60ed41cb83931e1a17ec23c8f8680630f84018400f9e4a3c7c1e98f251e3e002c0008ded1e8a1b643798067090a3094007834480e304dc0008ded00c6002c85783030df614b436b8e590832107c28d8f1e80ab01bc885404f9cea01dc275810e804310641c9401f82820eca000c0010042007c78f80551c6a013c79283ab00e23a1c06740718a121dbc0a4404f809e3c8400f8f1f000202a4049876f1fc60ecc65f83bd003601c2049c0551c6a007c78f80211d0e32fc1ed80928153013c79080551c6a007c78f8021000214b400586cf0f1e02a41d984970ede3a1c65f83db09ca0d7400f802100aa38d4000804f1e420ecc3b784a7095630542c7825b008a142c02f809f01c2151a054c04f1e420fb41ae4055809e3c8400f8f1f0042000402a83d307b23c94794805f013a1dbc1aa4055809e3c8400f8021000239d40548055197e017c04e876f1fc6477202acead003e3c7c000852d00160152054c01f1e3e008400080a91e4e150479283ab0162033e65f80cf1add02c60768378815339d401080010a5a002c24e85bf0e06)) (q (ReplayFast.packedGroup 6 0x74013802f0062017c0048001000e00e406691e71dae00cc01a8e6b00fe30b201cc001000e206400380391bc6017c00e8001005500e601d8025003a009c06d802e806b283c502840d13e900ce013805f003a000401d85f50cae1434772822310960b8c82c828b048a390a018c009004a00ec013801d001e001c6768fa501be00be0ba89b2804f00940ae818b004a05740be803b00be00740078001000e00bc05e905b20b20c5440c8026805f000442880568057036404f4029934e2e4c26a8b60803f24d44f984d513f500762fa801f0ae6009400080070a8e142400e8392803f000400385470a1a009428485f5003a473c34e80090076153432385570ad61a241da883b1ffa007c02f81b707460b3405e8abb169a2d844f98a8505c2052c0ea401f873603f2004c01d0002009400385c7001245dc06c839280130004003857b0b8e00740dc803b0316009400f81bd0d22069c0038241074600a40158009040a00e400880bd1eaa3dcc6cb8dab04da361a015c0c7017a00e2014c05f0002001c2a385090482027200fc03f003b000423485f50b8a00ca000c001031a089c2e385f5210a001c0ad805f0a2a053c29386a1002211dc2e6800f013600ac1dd812b034605f40db85f3003e3ca2000c5c7004a00ec2938de500520afc000801d036e057401c401d8002009401d852700520afc2fa85c71bca017c32b83c90c523fb435180390046091c05e40018bea171c01d80250a4e00a415f80111bca001c00086290d4600e41b3829500390006012803b0a4e00a415f85c70bea00446f2805f0cae08e401c815d017a068c0dc80bb00020c4c7f640298bea171c008814f07723794003803b0cae143477282231096152c159812b017a031c0148f551f4a3a647628d971f3a04d4017844304d207b477686211ee500a602f82cd039a026a013c6af0095009618380078b8e4364003803b0bea195c01285410a7e18bc3138011010a0aec2d7820300be06dc0d181b9000202f445788db11f2226c15382d91f51000613680c71f5233b46cb8f5500020f840054025a1b200ec2fa86571f6200cc23485430062009c012831523f200d430080491dca07741888333029e19dc014831d11ea154c357886f1162222411f88008053248449185530051012632b85f523f2001c86c803b03160122025c8b110a6233c8598888809300e405e86af20b60ae201cc0111106219c49188f9050e245201ac5f50066150c32b803b004e00948fc800708d2436431480110dfa017c0db89531dca0bcc3b08035017a22bc46d889b12460a9c77640358022031c88b913f1dda09a40af4033814a189a012c03302ca05a4012805f057e446418940258d56184c01d90d90d3a1514012803302d2188405e81a103a6039c0088124806717d434e8657006622dc4288e1e8067001c0c580330d3a151423490d90076053c82c8473017a0aca019c5f50cae3b940b54025a1b2001c12e835b004a4164171403188c213da012c6a902ca0d6c003825d0c960bf40c58312800f17d400385c30e8d001e02f8007004a14542938525125200ae82f803b0c0202140ae8921124623e448a827312190096003802500f61a92003c541004a119c0ae86a50c4218741038011000d00a630086a91136248c4628245062a09da013c6570bea3fba012c6471f5d00864c5922f1269007e0028e071bce38140a88e02803b3e4474c8ec51eaa3dcc36a8d96802f3dc400b850509f617dc2e3850510f210e432b88b704f2194423f83b305fa379416780bb0d4602f40af40178bee1414047401380be226a007c05f054a00347f88106801b031c051400ba2da15b2003c14311050006004800f0002050478f400180120ef40008ded000e32fc00b800b001a1b2c01c400d800237b42428007197e3c8c1b68009002e0ef407a4009800e32fc004830f1e3d002600780d1001a3c94791800f06ba138c7958447000e32fc1f080091e4e14bc0194009801a3c940038cbf07c2007c00e8013001e00247568001001612ac25280f912ee05b45d18020803f00740038cbf001a3c940368f23001e0d742718f2b088e00046f68017001610641f080350da61eec22c852f1e4e12ac1da80f9018607fa00ec00d1e4a001c65f83e111c1004e007835d003e138c7bb400d86ba01dc003c0071e4a003479483df00250036007800d1e46001c79284e30382071c7958edb1e2e01cc0138f0e8027003c00683eb076a059c085400d801e00341f8835c801b00046f68f1f000e3c9424283d311be3c7c79180071e4a0f4c0008ded004a12143c884e908361bfc1b286e1001a2d02003c00f07de000400385551fd2004c0b383968027370c0d9846a800f002475680011bda002c78f8485003a001c71a80e71fea1b846b7808b1255001e78f835d03823b6c6b780011bda01d40158f2306da00940148007002500a6791836d083e00046f68485004a00a41c38075001605fc04680070ded00a63c980078e9e001a00ec00f07de0024756832d02ca11ac28985f7086d003e0048ead003a003c0148243015100a67908cbf079e00046f6801700523c8c790800b1b95003e0188115001e35ba018c029003a3c840048ead1e4600046f6800b00623c940248ff5197e0f2c00b806d012501260188f2500520024756801d1e423c8c29680491ade019c20e84b5077a) (q (ReplayFast.packedGroup 6 0x1de3358673006224840388763172619dc5618675171e017c5478b9b0a9e07ac3a987e9149243340c0800f049e462c4248201169900c6018919a80eb153c2a98bb880e319d433581fc80db0c8c05f40698c960b1402140318012028a013c0311129008e1518428801300248bc800900463dc4013402380121abc736805d052224cc47140098aee001c1af88510d5a149c011887b0012245a02cc1810fc2428a00ec01d00b2042c84e891480b3000402c82d300024274893405986be000402c8023008501664118154803b01647688001021608a400e80a280bb11a402f8f770a4e037200ec0c700390106163804080b301643f980690d5e2ca4000805c80d319fc02f803500221abc53a8ad5047e1ab459382eb144e463c0c08b2d0b1a22e4595405d8d5a2c9a02cc05900ba2524032c001004501764a4805d0d5e2ca202ec1130d5e289c004880b004d0166115894880a7014c0fb81f91839014e60581f5181900ae1a68bee805342d445f839c803b0b1c2e8804080131ab402f867f112a00ac0c0917901460cbc00885770c3600741958239058e22f40048041223608fc42085d10d0637bc5cb400981723fc403285c70ba216ec02e805900d2387c004851904b20c2c7508239052e00a40c8828f0d35002605c8ff100ca017402c8069001200a42e385d100d21bfc6e18394805302e406540098172003c7f880650ba2017402c80690b8e01b425b80710b0a002402980291b8e041457584d515e501c626f810a80db01942e88ff101720c5c26f825480d316ec2e3806900da0d4411c90f706420642036c5bb0b8e08e4912819121ed01a62e8823900d20cbc1788129012d01a632c809f0a32096202cc05d00ca16ec2e382391ace0d9c0c880590395017603285d100b901061af8239065e0102032c00f04720d7c4118040801f02e4007404580ca013402240658bfe00e423d86990bfa17aa01cc039009a1de434c8045846a083201cc38d05cd00c685a88bc80470afc01185c7007208ec05d803b002200c406390c5096e0b347aa91790489010600880408047171c05d8011018e0cbc1af80230472010621285df10d900e62e3803108d62a3401c819680631724018832f032d00c601885c9032d00c600880c7066a171401182391b2e3a6421285df1f223dcc032813f045d007e0fd90cc800f009c0188079003a007c01380070e4a3c2c197862104bd00c6013801d000e00c4164832f06c500c600e8007055e009e131805f098e007c00e80070d5e01a44448463017a1abc0139057008a05f40638011047e09443ab87ed000200c4020837510ae2362034c0010215009e05d88b0803f007c35784bc803f001c00e8169004e131c00f82b50592042c197829d0f7d009e02f8007003a009c0b482b505923c2c197829d04be18848614027803e007400380111026009c35788b2804f377c3b186af161e3d0c158808506322c1c4ee80870a69007e000801d85ba0ad4003801d00fa017c35686af112a007c1328fd30592186c197922504520c3445e8553004e21ea00fc42f0d5a246402f86ad112a031c00e807d000e0244022817d04ae1d4c819801f00d2241a00fc103003e45e2034c6af0d5a040c479905b065614543038b26803b19fc397801d06561ab43578331176e3f4c58f8b270e1a4164449819508ea180428a8b330fba012a00ec01d0d5a22f402f8895047e01a4397831a80d3017c35688950d5e031c008867f176e3f4c0c9819508561c1c022401d818e001c00e829700be004433f86ad0d5e2edc81c82a3117a3f4c0c9823f231e10aa00ec5111151001e02f800700e200748a088ab071a47a40c9864d0f4d0076003806900e2142402f80070cb201b40008049003a1abc14b815b0652116c0a389e114f22ca44b7888115b10076000807108c60a6c022807500e1001e003801d0996211a00ec00700be21c4129809500e2118c28480751342226433f800d00220114500817d00fe007412b83750ad1001e0388077052e01dc003867f001a0044088812f02a6017c16b4077800e19fc15a8011029a017c5488077025e07a405d815280ef017c54891410cfe00341158153047e1a0c0be8c990089001e2b180710a12118c03a800700be20b4265889080eb2084357883309962332003c2b50abe01c402f867f001a0044022817d0d06007411f837509260a6c1158831099601fc0034071802219fc4cb800f00e2114c15a805f09ea1abc5c3835f14820cac8c7823f11a101c633f800104f901b6081867f025901a6000881a80c7017c171405789b6135447f405582460442018c0310dc101460638734809f029472f404b84ce41aa024c67f001900e62e3873a806b031c35e4019803241ca019c0c71ebd00c63b783fa805f031c276402b818e028c276402783c2031c85f82d1021a1d4a012c63310d246a2010c943142e020c524401f8636387a00ec09709290036006826a800f27fc4e289d70e862802000c5c70002140400386ed0002140401285f509f211f436e4009803e1eb476c40018b8e37940088031000e00940008ed3001234240158027003a0afc6d480db004100ae013801d0066030442440018012009c01d85f50cae00bc000850d1dca088c1228cda80030024000802f000e00ec012801d004e017c01a8039005631ea01cccad022e328a017c03b004a) (ReplayFast.packedGroup 6 0x1b45de8077001e195c32a865907222f241e08927179615bc25588b9000d01b603980770cae195432c86931b5a2f241e083d917962f4c30e806d0772203c0bd8687000e249a036c00b178a01cc03b8dad17920f645e9861d17aa0864007849700da15045e0806f018a2f342238db1177d01b61a68bbb00e601dc6d68bc900da2f1c32b86550cb212dc49b80ef06fe2f0429d88fe80e701dc00586930c7a18ac5e783c707a62f2c2718bc880db028402482a501f6003c34a86570cb21a4c04085e680af01dc32b865907220f6c1e78c3e801f01cc043805700ee01b4007861d203d01b66d680578c8618fc02b84ad0cb201cc234865503f9015e039805700da01fe008885c80db18fc32184b107da119423486570caa19640088c5117fe01fc036849d0702020e0048b8e80af015c7b0828b1921015e03980831872027c02b8c07011e11a429880a707da01e2053c65911fe30e431f86550c8630cc256849b1bb9023e03b8083010e195c32c83db072e30c202bc073010e023c041809f001630a432b8659014e01dc1ed83cf186230cc01a83910f3210642338be1181e015c1b540a78d2a1a5c234817102de0384098409f80161a5c349836106d209ec41140838106023a04ec6550cb2203c24b834c811f18fc32184b1011e30e4024808700e6195432c80fb01f202746268555013e311204ec049069602a2047c08700e6195432c865b011e2fdc02480fb01f2029c5fd834b0139029e32a86590aaa2fe404fc3db013e01da047c49d010e01cc32a8659014e0324047880f01f603e41de80a917c21c2436490750b7e300a054c6550cb2196c04ec19b02c60272053c6570cb211a4233839100ee002c34b86550cb6023c1ed8865033630c2043c0730d2a18fc32a86590cb6190c5e88087177a12c424e808f069a2eec053880f0a8e05a4077819b178d029e32a8659013f11a40fe40958ba218a2043c073010e024e32c865b011e125c1a6809b1775023e32a865904fa11a42c24087810e2f4403986950caa196407480e51782151c5dd8531069a23fc24b849b090a203c5e583e71791021e5e886950caa196c5e38049010e125c1a68bbb012203845e085470a6200ba043c301178d020e0638c9080e7002c31e86950c7e195432c86430a8a01cc05084b1011d01ce005808701061e1c0398bc4810f021c5e7408f8ba2203a043c6950a8a002c349862b0c7a18fc32a86590c8637dc03b880f171a138c25640838d2a1514005863d0cb2196c0478bd101062ef404987b90e3e021c04a8bbb0122026a04ac6550cb20d34242849709362f2440783e91795024600580e501c20da2043c6590a5e23fc32a865b005e45fc5de8bc7012203a40728bc1177604ec04385aa812714bc21f86570cb2117c22e83bd07c20f4c20c8c6e8123002c32a86591bee12da047c00b0c7a0f842e88076811b004460d408b8cb2196c04d4083979e19645e8868d0a5e23fa03dc00b185e304c0f98c2680a7002c0298bdf17b607cc5ee406180162f141ed8c2a806b01dc01a800e80a300445e940358cae19641f38396805b002c0638e4a802b195c32a86590cb606a4127838100a1003e1f283db188d002e00586570cb2196c1cb82350322003c016801517c500b600586590cae1a4c34a80810caa00240554015982207dc611400f846a1964005807700f621dc25d887480171a5432286970caa1a4c32d8643002213f417d800b010607c410782330376068c0dc8c05184e2f9c6278c3b18362f4c00a800f04c200d40168179043601840f3840b080e0422041c00b0022020c06385d11875020e34b864505f6010c2e8808c80171a4c32085e90d2e191417d8011077a19540d581c3038a06dc60d8bd3184e2f9c1078245001609b415a407f8cbe055a03dc07b018e020a024c00f0caa0124424407b80fe18fc322808301163534041807f06ae0d4c03d80ad092e1a5432c865b005609fc04f407b8116020c03f807b0c7e191414f835317ad022e041819f00f5020e0f2807f80f601fc2dd808c80ff01ec34a86450d2e1964349865b0b76067c88b801113f2452404e827480f7022c0e38655001201ec03f823904d6020c0dd81c503a22f1c31285d1186e0f8403b407f847201fa046c6410e5602f4041407f80fe022e0048083846a195c32a865b002209240c28c1280ff01fc32286970c3e3664053407f80f6191488b407b835606bc0d080c700f3004461d407785aa042c03288eb056a00ec08540758a1a3a748a440718002017c188834e8063142c430400980120b6a009c23700e201e40428677056a01dc08580130cd619cc490807500e21d8c33a910d00621974055807b09762eaa03cc07100f201fc11c919880ff11a402f86a101b9004e3358677056a004a03dc5a9188608f425d8ac680f301c4042866b0cee0ad4339867500e200c402f8079152612ec54284bf00f501e603c80710cd619dc15a80770cea00c4175810b0976243203cc66b0cee0ad40388673006219d403c8ac7097612fc55d807b88ee212203cc66b0cee0ad403887630ce6248403b80750cea4434018865d047a433c3a99197109211dc08580ab057a12ec153873705be2e842f08a4c80ef0004038403180e20004038876300be19ac33b86730cea00c44908b93151e2e3c5618b9b0a9e07ac3f4807705d62d34150808516ed)))) (q (q (ReplayFast.packedGroup 6 0x1dc2af876305563ddc7368291010a00140158601016e02b42d4876b014d003e015817d00ee157c02f87631eee39b414880050c0202dc2d4800f010a02b43b580870302022a007c0771cda02dc2d48f770ec6001414885270abe17e4026800f015a0e443eb861f0411001e3908006800700bc02e805f2072032c05b854f007200143988e630a5220e40158601062a0054062823f05da078401185f9008a01347c080030032012c889906c802b00ac02f9039002a005c23080bf20d900e606580b7005e00e43fe87eb0022207a01cc0b100ba174414286011e7e030c0158039018a18cc11a8022807302c402e80c30056119401c8f8100be40e401791a720da43841ba843081870b04058c05d00723e0406580b70a9e19d4017804b0162159c3f487f7003a030c89b833680733dc402e842f0096017c01c855f032200bc015840d0022174478440cb80ba017c017855f055216e430988b5215a00ac73185150096001420680c31f0200e40c880111e11030e773917d0c6100be02e855f00be40e40c0884d004500767b8802a800f045414b80ab1ee200ac06580c300be00bc2fc80072072031411f80b1207a05f411a801c81971ac404a40c59bfe023a061c2bf0011030611a87a8817f02c48708f808013002448e40218012008205ec00901fd02e60048848816f002449040b580120912058c009037d02be004910c815b002449340ab8012047a054c0090309029e00488f88143002444d409f801222ba04ec00910cd026e004891a8133002448640958012236a049c00915ed02460048a92811f002456d408d80122afa045c009147d021e0048a8681030024586407f801226fa03dc00914f501e60048a8e80eb0024555407380122b0a037c009149101b60048a2c80d7002444140618012288202bc009153d014e0048af280a3002446240498012286a01ec00913c900de0048a4c806b002450140318012274a016c00913f500ae0048922801b092c006802b20ae0c2c1278165114a066c06382a51f7e00f425d807680573a74006402191261aa435389210a2a18043ee401d8d32078a001c003031d006e00190248033000c4e640158006141a007c0031fbd002e001845a800f000c34f4005801200146a38914800b0014004902f1091001600e902f09be2452001c0070006003c1fc800500161a4c314400f800a002c349862a800f001c001800500161a4c0e48628800f001c03b86550cb2196c0078033049e134c00d400f805a001e03b80050006002c32b8659187a30a410c800718660f341e08c3b186207041c88c0f08321f345f040078006001461e800700ee195432c86931b5a30c41ec8c3b0382003c1dc817b186a1cdc2eb8c1e801f002c6148c0f00060f6461d81b5000a195c32086450d2e195432c8693092e411401580ed06d217941048c1f017a07cc52b837f1491001e01f8002800b000c00381bd000a0d340088009000e000c00586570d2e195432c86930cb6005442484bf151e2e6c0e48c13030208240104005800e000c0e4801501161a4c00586970422005400786550cb200148ac83dc802b0054007c00700321a4c00586970422003a00cc1bd0005003e0018007003203c400780090d2a1a5c0998053006100160058be917da07e4002403180ee195c32a86590cb6295c52480d706fe0e5c5f84019800e000c00581bd039206c4415400f800e000c079803e800f002400380490cb6195434b800b0032219432c824f001e006e32b86970cb21a4c32d803100ea0e542194019801e001c063800b0caa196432d8e4b0065003e00380150091001e003800f0caa196432d801504fa125c04d802a802b00f4001400f802a30ec30e8c370032003c6194019986e0f1c03b401580ee36b41ec8c30800f001c30e8078800f30dc005863d0d26003c0038c32801f000c27183f118620f4c03b4007878e442403b4003802a000c2e886950c8613f4001800b1e7e191434b82f7001e001c32b86550cb600242798f05039e016c04c400f8006003c00c8034802b003c001800b0d261a8c04a4007800600d4234800f1802001c001803508d2003c320852902c20682003c035000617442328015001e002c34a86450d2e195432c865b0c8600243b880070e7e14a417d8f0522920262003c695001e001c0014015800617440288003006a01fc00a8003006a0fb40058011185d005600d800f000600d4005869307da18a435183bd00d600dc368874f00d600d400183ed00ae01b40018465046208b419a801500c101b610b821318410186005800307da004403d81a50bbd015e046801b00060ef400586570cb608540f891f2806b000c0058df680331a54003c64308d22f62001c00f00ee001c00c806f000600d42dd856e803301b403b8007079e0f8402b84671895000e03b800700de00d447e8077000e0f6c32b865900da01bc233839117f2003c2a08c09026e018401a861d18920864064806b0d26125c62084470006006460b8953182101be005869300e501b603b8007079e003c005863f0caa19643498643101e01b4259806f00e718f431584e3171901be03b80070c7e196432a880f0c86003c1e7806d09663cec01a406d813a196432a84b7101e196c2558bf3012203940198c32800f195432c865b00e601b45de8093000e119c04e8bbb012203940198bc6800f) (ReplayFast.packedGroup 5 0x3dc4235800f000a003431385b70b66026c01580a700120e5422b8d3c801b000444985f910460032007c00b000211ac30984ff076616ec31382cf0d3213f2005c00b000208e4006c19d032d002e2fb8613222100068178085014e3dc40058013205e00040048763000a00ac2a8840d001a02bc00a86a50a2a13bc3e987eb001e01dc0088358801f1d8c002902f00561034005800d015e004c00a86a50a2a13bc3e987eb0002002402f80110d8e20940078078802b40bc3b180050056002c009840d001a02bc01080010012180430986a3235e02dc3fe87eb054201dc2348038801f0604175806e801b40bc0158001001201747368f7700ee003c05b86010b520d1a005c763000a40bc00080090522002c30086130c2202dc015854f081a46bc3fe87eb054201dc90d8515075a0262005c00d002a17b4817802b00be002c0504015801a17e400a88230d4d0056785800d0bf201a2006d02f003a1d8c002840d052240bc0008009001a19cc05b894500ee20bc228862d0ec600148178515002900361488763000a40bc3528515001a251400ac0b70002002403b82a10fd240cc3038098801b10643b18005081a40bc0008009031201dc1be85bb00220e547e1400b800200240018763000a154400a800d0052002c057802f0182014a005c029001a000400480030ec6175400280170aa21424005804480530034000800900061d8c2ea8005002a005c206855100be00a40358509022a0604023877306ea0df424a80770c16025a014c001001202bc04188cb00e63f54037400d8002002400187630baa001400a80170aa200340578083119601cc0168fd500e201ba006c0010012000c3b185d5000a005c20685510a5a017c025803120ae003405c80b300c600a41728e49019233ac01f8e951b260ef423481ef1f42209c387806707d61eec1658f9a80531544001803708ea00a4030804900da08fc3348120805311d42a881810052023c7ea8056806300f401a803121fe01fa025c0ab0b3d011602f8045119a066c0498341108a00ba022c40d08ea00bc0478057047a19a473990d30112180403e851502023ad2017c23f020a3f6c3e987d90ff61ddc32e9017062a008200bc005005e017c01580a1002e026201bc091012600dc0c08028805f19dc0158005081a00bc0108475013100be2af8331013a017c03880a9016a016c77440178cee11d401083150aa2005c11f82ef226e0d2200bc33100a100562418013002a005c017851500730294352402f88e2154436382830b4a180429e804e802f151428a80110d8d0056206838108a211a48c480770f5620bc81980b722de0e92001c1970006)) (q (ReplayFast.packedGroup 4 0x153c00280031f01001600980868007001423883350bde1fa481c80030f3602f2003c011002e1694000805f205e006c03d8007234e1d1404088cb003a01b40888015007601d40048381003e1744019401d8182001e817801b002200040038017001a031c817801b011e017c03d800b016e169403680650012153c138401b8022005c000835f00aa0034063867700ca15dc00e4015802200043884013811601640464011802e173c00b85c70036004c00a800b00be3dc4008401b8146004e00a80171ee20084009801b00520bfc03280248053005c01080130036005402f824680273dc400a80650cee031c00b80010e1a3c2c19885cf00be00ac009800880430054032869d1ee219dc17a8020802b3dc401480c1002900a602f80010456031c1af80170b4a171c8178009005a00a40be8e80805b005c2e7802a805303143a190388027031401180132071009633b8021818e216c00ec05f0056002403580510026028200bc017002a0004063885b0082065a00bc0c1045202ec7b8800b00be005c6f28011802202dc015800900d6028404a809f0aa6016200bc00121b2065a006c5cf00190056817800d801e010c0064013830242d43ab87530ff21db411f8024801f0d7c006c001032d002e00585bd112600047118196801701dc00586130002) (q (ReplayFast.packedGroup 1 0x3400780650012031c19a903900461ac40c09131004d000e060801100021d1418291a7001602dc0038335002e169402f8111002a00ec2f680090032) (ReplayFast.packedGroup 0 0x170b9e001c00b85a50016000402f80b70006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33008 : (runProg 6 (evenMask 217) (s33008,get4 s33008 0) p33008).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 36, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h44 h64 h69 h84 h108 h120 h127
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u69 (R u65 Z20 65) 69)
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u71 (R u69 Z318 69) 71)
  have u79 := (R u71 (R u69 Z324 69) 71)
  have u87 := (R u71 (R u69 Z325 69) 71)
  have u103 := (R u71 (R u69 Z326 69) 71)
  have u20 := (R u84 Z970 84)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u70 := (R u71 (R u69 (R u65 Z221 65) 69) 71)
  have u77 := (R u71 (R u69 (R u65 Z231 65) 69) 71)
  have u85 := (R u71 (R u69 (R u65 Z232 65) 69) 71)
  have u101 := (R u71 (R u69 (R u65 Z233 65) 69) 71)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s33008 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3808,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5025,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R Z1868 u108 108),(R Z6234 u77 77),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2825,Z7128,Z2825,Z2825⟩⟩,⟨⟨Z453,(R u69 Z4240 69),Z453,Z453⟩,⟨Z1361,Z5355,Z1361,Z1361⟩,⟨(R (R Z2131 u73 73) u97 97),Z6751,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨(R u64 (R u44 Z3088 44) 64),(R (R Z7336 u77 77) u85 85),(R u64 (R u44 Z3088 44) 64),(R u64 (R u44 Z3088 44) 64)⟩⟩,⟨⟨Z602,(R u69 Z4576 69),Z602,Z602⟩,⟨(R u126 Z1533 126),Z5590,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u126 Z2377 126),Z6867,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3428,(R Z7540 u101 101),Z3428,Z3428⟩⟩,⟨⟨Z882,Z4843,Z882,Z882⟩,⟨Z1729,Z5736,Z1729,Z1729⟩,⟨Z2619,(R (R (R Z6976 u70 70) u85 85) u101 101),Z2619,Z2619⟩,⟨Z3611,(R Z7712 u101 101),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3875,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1146 7),Z5233,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1937,(R Z6458 u85 85),Z1937,Z1937⟩,⟨(R u120 Z2914 120),(R (R Z7182 u77 77) u101 101),(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨Z493,(R u69 Z4328 69),Z493,Z493⟩,⟨Z1392,Z5432,Z1392,Z1392⟩,⟨Z2204,(R (R Z6773 u77 77) u101 101),Z2204,Z2204⟩,⟨(R u127 Z3254 127),(R (R Z7371 u77 77) u101 101),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R u69 Z4704 69),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1565,Z5619,Z1565,Z1565⟩,⟨(R Z2427 u63 63),(R Z6893 u70 70),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3473,Z7590,Z3473,Z3473⟩⟩,⟨⟨(R (R (R Z969 u67 67) u81 81) u87 87),Z4872,(R (R (R Z969 u67 67) u81 81) u87 87),(R (R (R Z969 u67 67) u81 81) u87 87)⟩,⟨Z1773,Z5794,Z1773,Z1773⟩,⟨Z2663,(R (R Z7016 u70 70) u101 101),Z2663,Z2663⟩,⟨Z3651,(R Z7754 u101 101),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z261,(R u69 Z4024 69),Z261,Z261⟩,⟨(R u57 Z1248 57),Z5268,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u7 Z1987 7),(R Z6606 u101 101),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2951 121),(R (R Z7232 u85 85) u101 101),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z551,(R u69 Z4404 69),Z551,Z551⟩,⟨Z1421,Z5466,Z1421,Z1421⟩,⟨(R u44 Z2247 44),Z6809,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3326,(R Z7447 u101 101),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z720 7),Z4777,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u64 Z1616 64),Z5656,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨Z2489,(R (R Z6918 u70 70) u77 77),Z2489,Z2489⟩,⟨Z3527,(R Z7633 u85 85),Z3527,Z3527⟩⟩,⟨⟨(R u84 Z1012 84),Z4939,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u44 Z1820 44),Z5970,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u84 Z2702 84),(R Z7055 u77 77),(R u84 Z2702 84),(R u84 Z2702 84)⟩,⟨Z3712,(R Z7805 u101 101),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u7 Z335 7),(R u69 Z4100 69),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1328,Z5317,Z1328,Z1328⟩,⟨(R Z2056 u56 56),(R Z6720 u70 70),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u57 Z3021 57),(R Z7297 u77 77),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z573,(R u69 Z4480 69),Z573,Z573⟩,⟨(R u84 Z1440 84),Z5524,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u44 Z2264 44),Z6830,(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨Z3382,(R Z7501 u85 85),Z3382,Z3382⟩⟩,⟨⟨Z784,Z4824,Z784,Z784⟩,⟨(R Z1654 u128 128),Z5685,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2576,(R (R Z6940 u70 70) u101 101),Z2576,Z2576⟩,⟨Z3575,(R Z7664 u85 85),Z3575,Z3575⟩⟩,⟨⟨Z1032,Z4985,Z1032,Z1032⟩,⟨(R u44 Z1836 44),(R Z6062 u70 70),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7079,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3823,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1124 u85 85),Z5040,(R Z1124 u85 85),(R Z1124 u85 85)⟩,⟨Z1874,Z6318,Z1874,Z1874⟩,⟨(R Z2848 u56 56),(R Z7139 u101 101),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z461,(R u69 Z4264 69),Z461,Z461⟩,⟨Z1370,Z5373,Z1370,Z1370⟩,⟨Z2171,Z6757,Z2171,Z2171⟩,⟨(R (R Z3118 u108 108) u128 128),(R Z7343 u77 77),(R (R Z3118 u108 108) u128 128),(R (R Z3118 u108 108) u128 128)⟩⟩,⟨⟨Z615,(R u69 Z4600 69),Z615,Z615⟩,⟨(R u126 Z1541 126),Z5601,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 Z2386 126),(R Z6872 u101 101),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3445,(R Z7555 u101 101),Z3445,Z3445⟩⟩,⟨⟨(R u84 Z901 84),Z4852,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1749,Z5754,Z1749,Z1749⟩,⟨Z2623,(R (R Z6986 u70 70) u101 101),Z2623,Z2623⟩,⟨Z3620,(R Z7722 u101 101),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u69 Z3976 69),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1196,Z5240,Z1196,Z1196⟩,⟨(R (R Z1950 u46 46) u54 54),Z6494,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R u120 Z2926 120) u128 128),(R Z7196 u101 101),(R (R u120 Z2926 120) u128 128),(R (R u120 Z2926 120) u128 128)⟩⟩,⟨⟨Z515,(R u69 Z4348 69),Z515,Z515⟩,⟨Z1397,Z5436,Z1397,Z1397⟩,⟨Z2232,Z6786,Z2232,Z2232⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R Z7386 u77 77) u101 101),(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨Z691,Z4739,Z691,Z691⟩,⟨(R Z1579 u63 63),Z5626,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u127 Z2439 127),(R Z6898 u70 70),(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3495,Z7595,Z3495,Z3495⟩⟩,⟨⟨(R u84 Z1000 84),Z4883,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1787,Z5800,Z1787,Z1787⟩,⟨Z2669,(R (R Z7025 u70 70) u101 101),Z2669,Z2669⟩,⟨Z3670,Z7761,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R Z268 u5 5),(R u69 Z4044 69),(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R (R Z1282 u73 73) u81 81),Z5275,(R (R Z1282 u73 73) u81 81),(R (R Z1282 u73 73) u81 81)⟩,⟨(R u7 Z1995 7),Z6626,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2956 121),(R Z7251 u101 101),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u44 Z555 44),(R u69 Z4428 69),(R u44 Z555 44),(R u44 Z555 44)⟩,⟨Z1426,Z5486,Z1426,Z1426⟩,⟨(R u44 Z2251 44),Z6815,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3351,(R Z7455 u101 101),Z3351,Z3351⟩⟩,⟨⟨Z761,Z4787,Z761,Z761⟩,⟨(R u64 Z1626 64),Z5666,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R (R Z2505 u108 108) u128 128),(R (R Z6922 u70 70) u77 77),(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,⟨Z3546,(R (R Z7637 u85 85) u101 101),Z3546,Z3546⟩⟩,⟨⟨(R u84 Z1016 84),Z4946,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1824,Z5998,Z1824,Z1824⟩,⟨Z2706,(R Z7059 u77 77),Z2706,Z2706⟩,⟨Z3727,(R Z7818 u101 101),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u7 Z339 7),(R u69 Z4192 69),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1339,Z5327,Z1339,Z1339⟩,⟨(R u120 Z2073 120),(R (R Z6725 u70 70) u101 101),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u57 Z3034 57),(R (R Z7301 u77 77) u101 101),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z578,(R u69 Z4500 69),Z578,Z578⟩,⟨Z1461,Z5528,Z1461,Z1461⟩,⟨Z2295,Z6841,Z2295,Z2295⟩,⟨Z3388,(R (R Z7506 u85 85) u101 101),Z3388,Z3388⟩⟩,⟨⟨Z803,Z4829,Z803,Z803⟩,⟨(R Z1658 u128 128),Z5691,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R (R Z2586 u54 54) u58 58),(R (R Z6953 u70 70) u101 101),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3585,(R (R Z7675 u85 85) u101 101),Z3585,Z3585⟩⟩,⟨⟨(R Z1046 u5 5),Z4992,(R Z1046 u5 5),(R Z1046 u5 5)⟩,⟨Z1847,Z6114,Z1847,Z1847⟩,⟨(R (R (R Z2770 u85 85) u101 101) u125 125),(R Z7089 u101 101),(R (R (R Z2770 u85 85) u101 101) u125 125),(R (R (R Z2770 u85 85) u101 101) u125 125)⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3833,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1128 u70 70),Z5195,(R Z1128 u70 70),(R Z1128 u70 70)⟩,⟨(R Z1893 u5 5),Z6370,(R Z1893 u5 5),(R Z1893 u5 5)⟩,⟨(R u127 (R u120 Z2853 120) 127),(R Z7152 u101 101),(R u127 (R u120 Z2853 120) 127),(R u127 (R u120 Z2853 120) 127)⟩⟩,⟨⟨Z479,(R u69 Z4280 69),Z479,Z479⟩,⟨Z1379,Z5383,Z1379,Z1379⟩,⟨(R Z2186 u108 108),(R Z6765 u77 77),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R (R Z3123 u108 108) u128 128),(R Z7354 u77 77),(R (R Z3123 u108 108) u128 128),(R (R Z3123 u108 108) u128 128)⟩⟩,⟨⟨(R Z624 u5 5),(R u69 Z4628 69),(R Z624 u5 5),(R Z624 u5 5)⟩,⟨(R u126 Z1546 126),Z5609,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u126 Z2393 126),(R (R Z6885 u70 70) u77 77),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3451,(R Z7569 u85 85),Z3451,Z3451⟩⟩,⟨⟨(R (R Z915 u66 66) u81 81),Z4861,(R (R Z915 u66 66) u81 81),(R (R Z915 u66 66) u81 81)⟩,⟨(R Z1759 u97 97),Z5761,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨Z2645,(R Z6994 u70 70),Z2645,Z2645⟩,⟨Z3635,Z7739,Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z141,(R u69 Z3996 69),Z141,Z141⟩,⟨(R (R Z1207 u20 20) u56 56),Z5249,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R (R Z1972 u70 70) u101 101),Z6538,(R (R Z1972 u70 70) u101 101),(R (R Z1972 u70 70) u101 101)⟩,⟨(R u57 Z2939 57),Z7205,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R (R (R Z541 u67 67) u73 73) u79 79),(R u69 Z4372 69),(R (R (R Z541 u67 67) u73 73) u79 79),(R (R (R Z541 u67 67) u73 73) u79 79)⟩,⟨Z1404,Z5445,Z1404,Z1404⟩,⟨(R Z2238 u108 108),(R Z6794 u85 85),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u64 (R u62 Z3280 62) 64),(R Z7417 u101 101),(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨(R (R Z703 u70 70) u77 77),Z4744,(R (R Z703 u70 70) u77 77),(R (R Z703 u70 70) u77 77)⟩,⟨(R u127 Z1592 127),Z5632,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u44 Z2461 44),(R Z6902 u70 70),(R u44 Z2461 44),(R u44 Z2461 44)⟩,⟨Z3503,Z7603,Z3503,Z3503⟩⟩,⟨⟨(R u84 Z1004 84),Z4896,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1799,Z5821,Z1799,Z1799⟩,⟨(R (R Z2692 u20 20) u56 56),(R Z7041 u85 85),(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩,⟨Z3683,(R Z7776 u101 101),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R Z272 u5 5),(R u69 Z4068 69),(R Z272 u5 5),(R Z272 u5 5)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5290,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2030,Z6702,Z2030,Z2030⟩,⟨(R u121 Z2963 121),Z7263,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u44 Z559 44),Z4441,(R u44 Z559 44),(R u44 Z559 44)⟩,⟨Z1430,Z5504,Z1430,Z1430⟩,⟨(R u44 Z2255 44),(R Z6820 u85 85),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3357,(R Z7474 u101 101),Z3357,Z3357⟩⟩,⟨⟨Z774,Z4793,Z774,Z774⟩,⟨Z1635,Z5673,Z1635,Z1635⟩,⟨(R u57 Z2512 57),(R (R (R Z6926 u70 70) u77 77) u101 101),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3551,(R Z7645 u85 85),Z3551,Z3551⟩⟩,⟨⟨(R u84 Z1020 84),Z4959,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1828,Z6018,Z1828,Z1828⟩,⟨(R u120 (R u84 Z2711 84) 120),Z7069,(R u120 (R u84 Z2711 84) 120),(R u120 (R u84 Z2711 84) 120)⟩,⟨Z3733,(R Z7834 u101 101),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u7 Z343 7),(R u69 Z4208 69),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1346,Z5342,Z1346,Z1346⟩,⟨(R u57 Z2089 57),Z6733,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3048 121),(R (R Z7314 u77 77) u101 101),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z586,(R u69 Z4524 69),Z586,Z586⟩,⟨(R (R Z1472 u30 30) u61 61),Z5544,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6849,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3413,(R Z7516 u101 101),Z3413,Z3413⟩⟩,⟨⟨(R (R Z809 u72 72) u79 79),Z4833,(R (R Z809 u72 72) u79 79),(R (R Z809 u72 72) u79 79)⟩,⟨(R u1 Z1672 1),Z5703,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2602,(R Z6962 u70 70),Z2602,Z2602⟩,⟨Z3593,(R Z7691 u101 101),Z3593,Z3593⟩⟩,⟨⟨Z1076,Z4998,Z1076,Z1076⟩,⟨Z1854,Z6138,Z1854,Z1854⟩,⟨(R u126 Z2806 126),(R Z7107 u85 85),(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3854,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1139 7),Z5210,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1924,(R Z6426 u101 101),Z1924,Z1924⟩,⟨(R u120 Z2907 120),(R Z7174 u77 77),(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R (R Z488 u66 66) u73 73),(R u69 Z4300 69),(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,⟨Z1388,Z5397,Z1388,Z1388⟩,⟨(R u44 Z2193 44),(R Z6769 u77 77),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u126 Z3207 126),(R Z7360 u77 77),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z654,(R u69 Z4660 69),Z654,Z654⟩,⟨Z1555,Z5613,Z1555,Z1555⟩,⟨Z2403,(R (R Z6889 u70 70) u85 85),Z2403,Z2403⟩,⟨Z3469,Z7579,Z3469,Z3469⟩⟩,⟨⟨(R Z941 u20 20),Z4866,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R Z1763 u66 66) u97 97),Z5772,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨Z2658,(R (R Z7003 u70 70) u101 101),Z2658,Z2658⟩,⟨Z3644,Z7746,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R u69 Z4012 69),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u120 (R u84 Z1226 84) 120),Z5254,(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨(R Z1976 u70 70),Z6558,(R Z1976 u70 70),(R Z1976 u70 70)⟩,⟨(R u57 Z2946 57),(R Z7221 u101 101),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z546,(R u69 Z4388 69),Z546,Z546⟩,⟨Z1413,Z5450,Z1413,Z1413⟩,⟨(R u44 Z2243 44),Z6805,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3320,Z7442,Z3320,Z3320⟩⟩,⟨⟨(R u7 Z713 7),Z4771,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1612,Z5641,Z1612,Z1612⟩,⟨(R u44 Z2472 44),(R Z6907 u70 70),(R u44 Z2472 44),(R u44 Z2472 44)⟩,⟨Z3519,(R Z7618 u101 101),Z3519,Z3519⟩⟩,⟨⟨(R u84 Z1008 84),Z4925,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R Z1816 u67 67) u103 103),Z5858,(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,⟨(R u120 Z2698 120),(R Z7047 u101 101),(R u120 Z2698 120),(R u120 Z2698 120)⟩,⟨Z3692,(R Z7797 u101 101),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u7 Z314 7),(R u69 Z4084 69),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1317,Z5308,Z1317,Z1317⟩,⟨Z2052,(R Z6716 u70 70),Z2052,Z2052⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7281 u101 101),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z563,(R u69 Z4456 69),Z563,Z563⟩,⟨(R u84 Z1435 84),Z5515,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u44 Z2259 44),(R Z6826 u85 85),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3375,(R Z7489 u85 85),Z3375,Z3375⟩⟩,⟨⟨Z780,Z4811,Z780,Z780⟩,⟨Z1643,Z5678,Z1643,Z1643⟩,⟨(R u121 Z2538 121),(R Z6936 u70 70),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3569,(R (R Z7654 u85 85) u101 101),Z3569,Z3569⟩⟩,⟨⟨Z1025,Z4977,Z1025,Z1025⟩,⟨(R u44 Z1832 44),(R Z6042 u70 70),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2738,Z7073,Z2738,Z2738⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z398 1),(R u69 Z4224 69),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1352,Z5346,Z1352,Z1352⟩,⟨(R u57 Z2102 57),(R Z6742 u101 101),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z3058 121),(R (R Z7326 u77 77) u101 101),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z596 u108 108),(R u69 Z4548 69),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R (R (R Z1497 u77 77) u85 85) u125 125),Z5570,(R (R (R Z1497 u77 77) u85 85) u125 125),(R (R (R Z1497 u77 77) u85 85) u125 125)⟩,⟨(R (R Z2344 u77 77) u125 125),Z6861,(R (R Z2344 u77 77) u125 125),(R (R Z2344 u77 77) u125 125)⟩,⟨Z3422,(R Z7525 u101 101),Z3422,Z3422⟩⟩,⟨⟨(R u1 Z823 1),Z4839,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1718,Z5718,Z1718,Z1718⟩,⟨Z2613,(R (R Z6972 u70 70) u85 85),Z2613,Z2613⟩,⟨Z3606,Z7703,Z3606,Z3606⟩⟩,⟨⟨Z1088,Z5015,Z1088,Z1088⟩,⟨Z1863,Z6202,Z1863,Z1863⟩,⟨(R u126 (R u120 Z2813 120) 126),(R (R Z7112 u85 85) u101 101),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3809,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1113,Z5027,Z1113,Z1113⟩,⟨(R Z1869 u108 108),(R Z6254 u77 77),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2837,Z7130,Z2837,Z2837⟩⟩,⟨⟨Z456,(R u69 Z4248 69),Z456,Z456⟩,⟨Z1363,Z5356,Z1363,Z1363⟩,⟨Z2136,(R Z6752 u85 85),Z2136,Z2136⟩,⟨(R u64 Z3089 64),(R (R (R Z7337 u77 77) u85 85) u101 101),(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨Z603,(R u69 Z4584 69),Z603,Z603⟩,⟨(R u126 Z1535 126),Z5591,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 Z2380 126),Z6868,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3430,Z7541,Z3430,Z3430⟩⟩,⟨⟨(R Z885 u20 20),Z4845,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1730,Z5741,Z1730,Z1730⟩,⟨Z2620,(R (R Z6980 u70 70) u85 85),Z2620,Z2620⟩,⟨Z3613,(R Z7718 u101 101),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3881,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1148 7),Z5237,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z6462 u85 85),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u120 Z2920 120),(R Z7186 u77 77),(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨Z496,(R u69 Z4332 69),Z496,Z496⟩,⟨Z1393,Z5433,Z1393,Z1393⟩,⟨Z2207,(R Z6777 u77 77),Z2207,Z2207⟩,⟨(R u127 Z3257 127),(R Z7375 u77 77),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R u69 Z4716 69),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1574,Z5621,Z1574,Z1574⟩,⟨Z2428,(R Z6894 u70 70),Z2428,Z2428⟩,⟨Z3488,(R Z7591 u101 101),Z3488,Z3488⟩⟩,⟨⟨(R u84 Z997 84),Z4874,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1776,Z5796,Z1776,Z1776⟩,⟨Z2664,(R Z7017 u70 70),Z2664,Z2664⟩,⟨Z3661,(R Z7756 u101 101),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z262,(R u69 Z4028 69),Z262,Z262⟩,⟨(R u121 Z1265 121),Z5270,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u7 Z1990 7),Z6610,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2952 121),(R Z7236 u85 85),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z552,(R u69 Z4408 69),Z552,Z552⟩,⟨(R u84 Z1422 84),Z5471,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u44 Z2248 44),Z6810,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3328,Z7450,Z3328,Z3328⟩⟩,⟨⟨(R u7 Z722 7),Z4782,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1623,Z5661,Z1623,Z1623⟩,⟨Z2495,(R (R Z6919 u70 70) u77 77),Z2495,Z2495⟩,⟨Z3531,(R Z7634 u85 85),Z3531,Z3531⟩⟩,⟨⟨(R u84 Z1013 84),Z4940,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1821,(R Z5982 u85 85),Z1821,Z1821⟩,⟨(R u120 Z2703 120),(R (R Z7056 u77 77) u85 85),(R u120 Z2703 120),(R u120 Z2703 120)⟩,⟨Z3713,(R Z7806 u101 101),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u7 Z336 7),(R u69 Z4104 69),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1336,Z5318,Z1336,Z1336⟩,⟨Z2067,(R Z6721 u70 70),Z2067,Z2067⟩,⟨(R u57 Z3022 57),(R Z7298 u77 77),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z574,(R u69 Z4484 69),Z574,Z574⟩,⟨Z1443,Z5525,Z1443,Z1443⟩,⟨(R u44 Z2266 44),Z6832,(R u44 Z2266 44),(R u44 Z2266 44)⟩,⟨Z3384,(R Z7502 u85 85),Z3384,Z3384⟩⟩,⟨⟨Z796,Z4826,Z796,Z796⟩,⟨(R Z1655 u128 128),Z5687,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6944 u70 70),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3579,(R (R Z7667 u85 85) u101 101),Z3579,Z3579⟩⟩,⟨⟨Z1038,Z4987,Z1038,Z1038⟩,⟨Z1837,(R Z6070 u70 70),Z1837,Z1837⟩,⟨(R (R Z2766 u101 101) u125 125),Z7080,(R (R Z2766 u101 101) u125 125),(R (R Z2766 u101 101) u125 125)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3824,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z1125 u70 70) u85 85),Z5045,(R (R Z1125 u70 70) u85 85),(R (R Z1125 u70 70) u85 85)⟩,⟨Z1876,(R Z6354 u85 85),Z1876,Z1876⟩,⟨(R (R Z2849 u56 56) u63 63),Z7145,(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩⟩,⟨⟨Z462,(R u69 Z4268 69),Z462,Z462⟩,⟨Z1373,Z5375,Z1373,Z1373⟩,⟨Z2180,(R Z6758 u101 101),Z2180,Z2180⟩,⟨(R Z3119 u128 128),(R Z7346 u77 77),(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨Z618,(R u69 Z4608 69),Z618,Z618⟩,⟨(R u126 Z1542 126),Z5602,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u126 Z2388 126),(R Z6873 u101 101),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3446,(R Z7556 u101 101),Z3446,Z3446⟩⟩,⟨⟨(R u84 Z903 84),Z4857,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1750,Z5755,Z1750,Z1750⟩,⟨Z2632,(R Z6990 u70 70),Z2632,Z2632⟩,⟨Z3627,Z7733,Z3627,Z3627⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u69 Z3984 69),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1203 u20 20),Z5241,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z1961,Z6502,Z1961,Z1961⟩,⟨(R (R u120 Z2928 120) u128 128),Z7200,(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩⟩,⟨⟨Z519,(R u69 Z4352 69),Z519,Z519⟩,⟨Z1398,Z5441,Z1398,Z1398⟩,⟨Z2233,(R Z6787 u101 101),Z2233,Z2233⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),(R Z7405 u101 101),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨(R (R Z699 u70 70) u77 77),Z4741,(R (R Z699 u70 70) u77 77),(R (R Z699 u70 70) u77 77)⟩,⟨Z1580,Z5627,Z1580,Z1580⟩,⟨(R (R Z2449 u79 79) u103 103),(R Z6899 u70 70),(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨Z3498,Z7596,Z3498,Z3498⟩⟩,⟨⟨(R u84 Z1001 84),Z4885,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1788,Z5805,Z1788,Z1788⟩,⟨Z2674,(R (R Z7026 u70 70) u101 101),Z2674,Z2674⟩,⟨Z3671,Z7766,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R Z269 u5 5),(R u69 Z4056 69),(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z1288,Z5278,Z1288,Z1288⟩,⟨(R u7 Z1996 7),Z6634,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2957 121),Z7255,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u44 Z556 44),(R u69 Z4432 69),(R u44 Z556 44),(R u44 Z556 44)⟩,⟨Z1427,Z5492,Z1427,Z1427⟩,⟨(R u44 Z2252 44),Z6817,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3352,Z7459,Z3352,Z3352⟩⟩,⟨⟨Z770,Z4789,Z770,Z770⟩,⟨(R Z1627 u30 30),Z5668,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R (R Z2506 u108 108) u128 128),(R (R Z6923 u70 70) u77 77),(R (R Z2506 u108 108) u128 128),(R (R Z2506 u108 108) u128 128)⟩,⟨Z3547,(R Z7641 u85 85),Z3547,Z3547⟩⟩,⟨⟨(R u84 Z1017 84),Z4950,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1825,Z6002,Z1825,Z1825⟩,⟨(R u84 Z2707 84),(R Z7061 u77 77),(R u84 Z2707 84),(R u84 Z2707 84)⟩,⟨Z3729,(R Z7821 u101 101),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u7 Z340 7),(R u69 Z4196 69),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1340,Z5333,Z1340,Z1340⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z6730 u70 70),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z7305 u77 77),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨Z580,(R u69 Z4508 69),Z580,Z580⟩,⟨Z1464,Z5530,Z1464,Z1464⟩,⟨Z2310,(R Z6842 u101 101),Z2310,Z2310⟩,⟨Z3390,(R Z7510 u85 85),Z3390,Z3390⟩⟩,⟨⟨(R (R Z805 u72 72) u79 79),Z4830,(R (R Z805 u72 72) u79 79),(R (R Z805 u72 72) u79 79)⟩,⟨(R u1 Z1663 1),Z5696,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2596,(R Z6957 u70 70),Z2596,Z2596⟩,⟨Z3586,(R (R Z7676 u85 85) u101 101),Z3586,Z3586⟩⟩,⟨⟨(R Z1047 u5 5),Z4993,(R Z1047 u5 5),(R Z1047 u5 5)⟩,⟨Z1848,(R Z6122 u85 85),Z1848,Z1848⟩,⟨(R (R (R Z2771 u85 85) u101 101) u125 125),(R Z7095 u85 85),(R (R (R Z2771 u85 85) u101 101) u125 125),(R (R (R Z2771 u85 85) u101 101) u125 125)⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3837,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u7 Z1132 7),Z5196,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z1894 u5 5),Z6394,(R Z1894 u5 5),(R Z1894 u5 5)⟩,⟨(R u127 (R u120 Z2856 120) 127),(R Z7158 u101 101),(R u127 (R u120 Z2856 120) 127),(R u127 (R u120 Z2856 120) 127)⟩⟩,⟨⟨Z482,(R u69 Z4284 69),Z482,Z482⟩,⟨Z1381,Z5388,Z1381,Z1381⟩,⟨Z2187,(R Z6766 u77 77),Z2187,Z2187⟩,⟨(R u126 Z3204 126),(R Z7355 u77 77),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z625 u5 5),(R u69 Z4636 69),(R Z625 u5 5),(R Z625 u5 5)⟩,⟨Z1547,Z5610,Z1547,Z1547⟩,⟨(R u126 Z2394 126),(R Z6886 u70 70),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3454,(R Z7570 u85 85),Z3454,Z3454⟩⟩,⟨⟨Z917,Z4862,Z917,Z917⟩,⟨(R (R Z1760 u66 66) u97 97),Z5766,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨Z2647,(R (R Z6995 u70 70) u101 101),Z2647,Z2647⟩,⟨Z3639,Z7741,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R u69 Z4000 69),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1219 84),Z5250,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R Z1973 u70 70) u101 101),Z6542,(R (R Z1973 u70 70) u101 101),(R (R Z1973 u70 70) u101 101)⟩,⟨(R u57 Z2940 57),(R Z7209 u101 101),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R (R Z543 u67 67) u73 73),(R u69 Z4376 69),(R (R Z543 u67 67) u73 73),(R (R Z543 u67 67) u73 73)⟩,⟨Z1406,Z5446,Z1406,Z1406⟩,⟨(R Z2239 u108 108),Z6795,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3317,(R Z7423 u85 85),Z3317,Z3317⟩⟩,⟨⟨(R Z704 u70 70),Z4745,(R Z704 u70 70),(R Z704 u70 70)⟩,⟨(R (R Z1600 u79 79) u87 87),Z5633,(R (R Z1600 u79 79) u87 87),(R (R Z1600 u79 79) u87 87)⟩,⟨(R u64 Z2462 64),(R Z6903 u70 70),(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3505,(R Z7606 u101 101),Z3505,Z3505⟩⟩,⟨⟨(R u84 Z1005 84),Z4899,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R (R (R Z1813 u67 67) u97 97) u103 103),Z5826,(R (R (R Z1813 u67 67) u97 97) u103 103),(R (R (R Z1813 u67 67) u97 97) u103 103)⟩,⟨(R u120 Z2693 120),Z7043,(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3689,(R Z7782 u101 101),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u7 Z304 7),(R u69 Z4072 69),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5294,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2031,(R Z6713 u70 70),Z2031,Z2031⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7266 u101 101),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z560,(R u69 Z4444 69),Z560,Z560⟩,⟨(R u84 Z1431 84),Z5511,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u44 Z2256 44),(R Z6822 u85 85),(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3359,(R Z7477 u101 101),Z3359,Z3359⟩⟩,⟨⟨Z777,Z4797,Z777,Z777⟩,⟨Z1637,Z5674,Z1637,Z1637⟩,⟨(R u57 Z2518 57),(R (R Z6930 u70 70) u77 77),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3563,(R (R Z7646 u85 85) u101 101),Z3563,Z3563⟩⟩,⟨⟨(R u84 Z1021 84),Z4964,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u44 Z1829 44),Z6022,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u84 Z2712 84),(R Z7070 u85 85),(R u84 Z2712 84),(R u84 Z2712 84)⟩,Z3737⟩⟩,⟨⟨⟨(R u7 Z344 7),(R u69 Z4212 69),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1347,Z5343,Z1347,Z1347⟩,⟨(R u57 Z2091 57),Z6735,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u127 (R u121 Z3055 121) 127),(R (R Z7320 u77 77) u85 85),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨Z589,(R u69 Z4528 69),Z589,Z589⟩,⟨Z1474,Z5549,Z1474,Z1474⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6850 u101 101),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3415,Z7520,Z3415,Z3415⟩⟩,⟨⟨(R Z810 u72 72),Z4834,(R Z810 u72 72),(R Z810 u72 72)⟩,⟨Z1680,Z5708,Z1680,Z1680⟩,⟨Z2607,(R Z6963 u70 70),Z2607,Z2607⟩,⟨Z3594,Z7695,Z3594,Z3594⟩⟩,⟨⟨Z1077,Z5000,Z1077,Z1077⟩,⟨Z1856,Z6142,Z1856,Z1856⟩,⟨(R u126 Z2807 126),(R Z7108 u85 85),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3861,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1141 7),Z5220,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1925,Z6442,Z1925,Z1925⟩,⟨(R u120 Z2908 120),(R (R Z7176 u77 77) u85 85),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R (R Z490 u66 66) u73 73),(R u69 Z4308 69),(R (R Z490 u66 66) u73 73),(R (R Z490 u66 66) u73 73)⟩,⟨Z1389,Z5401,Z1389,Z1389⟩,⟨(R u44 Z2194 44),(R Z6770 u77 77),(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨(R u126 Z3208 126),(R Z7363 u77 77),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z657,(R u69 Z4668 69),Z657,Z657⟩,⟨Z1556,Z5615,Z1556,Z1556⟩,⟨Z2412,(R Z6890 u70 70),Z2412,Z2412⟩,⟨Z3470,(R Z7582 u101 101),Z3470,Z3470⟩⟩,⟨⟨(R Z942 u20 20),Z4868,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1765,Z5777,Z1765,Z1765⟩,⟨Z2660,(R Z7009 u70 70),Z2660,Z2660⟩,⟨Z3645,(R Z7748 u101 101),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R u69 Z4016 69),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1235,Z5256,Z1235,Z1235⟩,⟨(R u7 Z1981 7),Z6562,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2947 57),Z7225,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z547,(R u69 Z4392 69),Z547,Z547⟩,⟨(R Z1415 u20 20),Z5452,(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨(R u44 Z2244 44),(R Z6806 u85 85),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3321,Z7444,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z714 7),Z4772,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u64 Z1613 64),Z5645,(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨(R u64 (R u44 Z2473 44) 64),(R Z6909 u70 70),(R u64 (R u44 Z2473 44) 64),(R u64 (R u44 Z2473 44) 64)⟩,⟨Z3521,(R Z7620 u101 101),Z3521,Z3521⟩⟩,⟨⟨(R u84 Z1009 84),Z4927,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u103 103),Z5958,(R (R (R Z1817 u67 67) u97 97) u103 103),(R (R (R Z1817 u67 67) u97 97) u103 103)⟩,⟨(R u120 (R u84 Z2699 84) 120),Z7051,(R u120 (R u84 Z2699 84) 120),(R u120 (R u84 Z2699 84) 120)⟩,⟨Z3696,Z7798,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u7 Z315 7),(R u69 Z4088 69),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1322,Z5314,Z1322,Z1322⟩,⟨(R Z2053 u56 56),(R Z6717 u70 70),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7293 u77 77),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u44 Z564 44),(R u69 Z4464 69),(R u44 Z564 44),(R u44 Z564 44)⟩,⟨(R u84 Z1437 84),Z5519,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u44 Z2260 44),(R Z6827 u85 85),(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3376,Z7491,Z3376,Z3376⟩⟩,⟨⟨Z781,Z4816,Z781,Z781⟩,⟨Z1644,Z5680,Z1644,Z1644⟩,⟨(R u121 Z2544 121),(R Z6937 u70 70),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3570,(R Z7660 u85 85),Z3570,Z3570⟩⟩,⟨⟨Z1027,Z4981,Z1027,Z1027⟩,⟨(R u44 Z1833 44),(R Z6046 u70 70),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7074,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3750⟩⟩,⟨⟨⟨Z410,(R u69 Z4228 69),Z410,Z410⟩,⟨Z1355,Z5350,Z1355,Z1355⟩,⟨(R u121 Z2112 121),Z6746,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3059 121),(R (R Z7332 u77 77) u85 85),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z597 u108 108),(R u69 Z4556 69),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R (R (R Z1498 u77 77) u85 85) u125 125),Z5575,(R (R (R Z1498 u77 77) u85 85) u125 125),(R (R (R Z1498 u77 77) u85 85) u125 125)⟩,⟨(R (R (R Z2345 u77 77) u101 101) u125 125),(R Z6863 u101 101),(R (R (R Z2345 u77 77) u101 101) u125 125),(R (R (R Z2345 u77 77) u101 101) u125 125)⟩,⟨Z3424,Z7529,Z3424,Z3424⟩⟩,⟨⟨(R u1 Z827 1),Z4840,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1723,Z5723,Z1723,Z1723⟩,⟨Z2616,(R (R Z6973 u70 70) u85 85),Z2616,Z2616⟩,⟨Z3608,Z7705,Z3608,Z3608⟩⟩,⟨⟨(R (R Z1098 u30 30) u54 54),Z5019,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z1865 u108 108),Z6206,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u126 Z2815 126),Z7118,(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3818,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1115,Z5034,Z1115,Z1115⟩,⟨(R Z1870 u108 108),(R Z6286 u77 77),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2838,(R Z7131 u101 101),Z2838,Z2838⟩⟩,⟨⟨Z457,(R u69 Z4256 69),Z457,Z457⟩,⟨Z1364,Z5361,Z1364,Z1364⟩,⟨(R u44 Z2151 44),Z6754,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u64 (R u44 Z3090 44) 64),(R (R Z7338 u77 77) u85 85),(R u64 (R u44 Z3090 44) 64),(R u64 (R u44 Z3090 44) 64)⟩⟩,⟨⟨Z609,(R u69 Z4592 69),Z609,Z609⟩,⟨(R u126 Z1536 126),Z5596,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u126 Z2382 126),(R Z6869 u101 101),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3441,(R Z7546 u101 101),Z3441,Z3441⟩⟩,⟨⟨(R Z887 u20 20),Z4847,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1734,Z5748,Z1734,Z1734⟩,⟨Z2621,(R (R Z6981 u70 70) u85 85),Z2621,Z2621⟩,⟨Z3614,(R Z7720 u101 101),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u69 Z3918 69),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1149 7),Z5238,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z6470 u85 85) u101 101),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u120 Z2923 120),(R Z7190 u85 85),(R u120 Z2923 120),(R u120 Z2923 120)⟩⟩,⟨⟨Z503,(R u69 Z4340 69),Z503,Z503⟩,⟨Z1394,Z5434,Z1394,Z1394⟩,⟨Z2226,Z6780,Z2226,Z2226⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R Z7377 u77 77) u101 101),(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4734,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1577 u63 63),Z5623,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u127 Z2430 127),(R (R Z6895 u70 70) u101 101),(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3491,Z7592,Z3491,Z3491⟩⟩,⟨⟨(R u84 Z998 84),Z4876,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1777,Z5797,Z1777,Z1777⟩,⟨Z2666,(R (R Z7022 u70 70) u101 101),Z2666,Z2666⟩,⟨Z3663,(R Z7757 u101 101),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z265,(R u69 Z4032 69),Z265,Z265⟩,⟨(R u121 Z1268 121),Z5271,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u7 Z1992 7),Z6618,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2953 121),(R Z7242 u101 101),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u44 Z553 44),(R u69 Z4416 69),(R u44 Z553 44),(R u44 Z553 44)⟩,⟨Z1423,Z5474,Z1423,Z1423⟩,⟨(R u44 Z2249 44),Z6811,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3339,Z7451,Z3339,Z3339⟩⟩,⟨⟨(R u7 Z723 7),Z4784,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u64 Z1624 64),Z5663,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R (R Z2501 u108 108) u128 128),(R (R (R Z6920 u70 70) u77 77) u85 85),(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,⟨Z3534,(R Z7635 u85 85),Z3534,Z3534⟩⟩,⟨⟨(R u84 Z1014 84),Z4943,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1822,Z5986,Z1822,Z1822⟩,⟨(R u120 Z2704 120),(R Z7057 u77 77),(R u120 Z2704 120),(R u120 Z2704 120)⟩,⟨Z3715,Z7810,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u7 Z337 7),(R u69 Z4108 69),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1337,Z5319,Z1337,Z1337⟩,⟨(R u120 Z2068 120),(R Z6722 u70 70),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u57 Z3032 57),(R Z7299 u77 77),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z575,(R u69 Z4488 69),Z575,Z575⟩,⟨Z1447,Z5526,Z1447,Z1447⟩,⟨(R u44 Z2267 44),(R Z6833 u101 101),(R u44 Z2267 44),(R u44 Z2267 44)⟩,⟨Z3385,(R Z7503 u85 85),Z3385,Z3385⟩⟩,⟨⟨Z797,Z4827,Z797,Z797⟩,⟨(R Z1656 u128 128),Z5688,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R (R Z2582 u54 54) u58 58),(R (R Z6947 u70 70) u85 85),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3581,(R Z7671 u85 85),Z3581,Z3581⟩⟩,⟨⟨Z1041,Z4989,Z1041,Z1041⟩,⟨(R u44 Z1838 44),(R (R Z6078 u70 70) u101 101),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R (R Z2767 u85 85) u125 125),(R Z7083 u85 85),(R (R Z2767 u85 85) u125 125),(R (R Z2767 u85 85) u125 125)⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3825,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1126 u70 70) u85 85),Z5049,(R (R Z1126 u70 70) u85 85),(R (R Z1126 u70 70) u85 85)⟩,⟨Z1879,Z6358,Z1879,Z1879⟩,⟨(R (R Z2850 u56 56) u63 63),(R Z7146 u101 101),(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨Z464,(R u69 Z4272 69),Z464,Z464⟩,⟨Z1377,Z5376,Z1377,Z1377⟩,⟨(R Z2183 u108 108),Z6762,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R (R Z3120 u108 108) u128 128),(R (R Z7347 u77 77) u101 101),(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨(R Z620 u5 5),(R u69 Z4616 69),(R Z620 u5 5),(R Z620 u5 5)⟩,⟨(R u126 Z1544 126),Z5606,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u126 Z2390 126),Z6876,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3447,(R Z7567 u85 85),Z3447,Z3447⟩⟩,⟨⟨(R u84 Z905 84),Z4859,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1752,Z5757,Z1752,Z1752⟩,⟨Z2639,(R Z6992 u70 70),Z2639,Z2639⟩,⟨Z3632,Z7734,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u69 Z3988 69),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1205 u20 20) u56 56),Z5245,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z1962,Z6514,Z1962,Z1962⟩,⟨(R (R u120 Z2929 120) u128 128),(R Z7203 u85 85),(R (R u120 Z2929 120) u128 128),(R (R u120 Z2929 120) u128 128)⟩⟩,⟨⟨Z529,(R u69 Z4356 69),Z529,Z529⟩,⟨Z1400,Z5443,Z1400,Z1400⟩,⟨(R Z2236 u108 108),Z6791,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7413,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R (R Z700 u70 70) u77 77),Z4742,(R (R Z700 u70 70) u77 77),(R (R Z700 u70 70) u77 77)⟩,⟨(R u127 Z1583 127),Z5628,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2454,(R Z6900 u70 70),Z2454,Z2454⟩,⟨Z3500,Z7598,Z3500,Z3500⟩⟩,⟨⟨(R u84 Z1002 84),Z4887,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1789,Z5809,Z1789,Z1789⟩,⟨(R Z2690 u20 20),(R Z7037 u77 77),(R Z2690 u20 20),(R Z2690 u20 20)⟩,⟨Z3675,Z7768,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R Z270 u5 5),(R u69 Z4060 69),(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1291,Z5283,Z1291,Z1291⟩,⟨(R u7 Z1997 7),Z6642,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2961 121),Z7258,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z557,(R u69 Z4436 69),Z557,Z557⟩,⟨(R u84 Z1428 84),Z5497,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u44 Z2253 44),(R Z6818 u85 85),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3353,Z7461,Z3353,Z3353⟩⟩,⟨⟨Z771,Z4790,Z771,Z771⟩,⟨Z1633,Z5670,Z1633,Z1633⟩,⟨Z2507,(R (R Z6924 u70 70) u77 77),Z2507,Z2507⟩,⟨Z3548,(R Z7642 u85 85),Z3548,Z3548⟩⟩,⟨⟨(R u84 Z1018 84),Z4953,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u44 Z1826 44),(R Z6006 u101 101),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u120 Z2709 120),(R (R Z7062 u77 77) u101 101),(R u120 Z2709 120),(R u120 Z2709 120)⟩,⟨Z3730,Z7825,Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u7 Z341 7),(R u69 Z4200 69),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1341,Z5340,Z1341,Z1341⟩,⟨Z2083,Z6731,Z2083,Z2083⟩,⟨(R u121 Z3046 121),(R (R Z7308 u77 77) u85 85),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z583,(R u69 Z4516 69),Z583,Z583⟩,⟨(R (R Z1469 u30 30) u61 61),Z5540,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2313,Z6846,Z2313,Z2313⟩,⟨Z3408,(R Z7511 u85 85),Z3408,Z3408⟩⟩,⟨⟨(R (R Z806 u72 72) u79 79),Z4831,(R (R Z806 u72 72) u79 79),(R (R Z806 u72 72) u79 79)⟩,⟨(R u1 Z1666 1),Z5698,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2598,(R (R Z6959 u70 70) u85 85),Z2598,Z2598⟩,⟨Z3589,(R (R Z7677 u85 85) u101 101),Z3589,Z3589⟩⟩,⟨⟨(R Z1048 u5 5),Z4995,(R Z1048 u5 5),(R Z1048 u5 5)⟩,⟨Z1850,Z6126,Z1850,Z1850⟩,⟨(R u126 (R u120 Z2800 120) 126),Z7097,(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3839,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1135 7),Z5198,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z1895 u5 5),Z6410,(R Z1895 u5 5),(R Z1895 u5 5)⟩,⟨(R u127 Z2862 127),(R Z7161 u101 101),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z485,(R u69 Z4288 69),Z485,Z485⟩,⟨Z1384,Z5390,Z1384,Z1384⟩,⟨(R Z2188 u108 108),(R (R Z6767 u77 77) u85 85),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u126 Z3205 126),(R (R Z7356 u77 77) u101 101),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z652,(R u69 Z4644 69),Z652,Z652⟩,⟨Z1553,Z5611,Z1553,Z1553⟩,⟨Z2401,(R Z6887 u70 70),Z2401,Z2401⟩,⟨Z3456,(R (R Z7572 u85 85) u101 101),Z3456,Z3456⟩⟩,⟨⟨(R Z938 u20 20),Z4863,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z1761 u66 66) u97 97),Z5768,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨Z2649,(R Z6996 u70 70),Z2649,Z2649⟩,⟨Z3641,(R Z7742 u101 101),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z163,(R u69 Z4004 69),Z163,Z163⟩,⟨(R u120 (R u84 Z1221 84) 120),Z5251,(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R (R Z1974 u70 70) u101 101),(R Z6546 u101 101),(R (R Z1974 u70 70) u101 101),(R (R Z1974 u70 70) u101 101)⟩,⟨(R u57 Z2941 57),Z7217,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R Z544 u67 67) u79 79),(R u69 Z4380 69),(R (R Z544 u67 67) u79 79),(R (R Z544 u67 67) u79 79)⟩,⟨Z1407,Z5447,Z1407,Z1407⟩,⟨(R Z2240 u108 108),Z6799,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3318,(R (R Z7428 u85 85) u101 101),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z707 7),Z4749,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1606,Z5634,Z1606,Z1606⟩,⟨Z2463,(R (R Z6905 u70 70) u85 85),Z2463,Z2463⟩,⟨Z3506,Z7607,Z3506,Z3506⟩⟩,⟨⟨(R u84 Z1006 84),Z4921,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u103 103),Z5841,(R (R (R Z1814 u67 67) u97 97) u103 103),(R (R (R Z1814 u67 67) u97 97) u103 103)⟩,⟨(R u84 Z2696 84),Z7044,(R u84 Z2696 84),(R u84 Z2696 84)⟩,⟨Z3690,(R Z7785 u101 101),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u7 Z305 7),(R u69 Z4076 69),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5296,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2032,(R Z6714 u70 70),Z2032,Z2032⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7267,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u44 Z561 44),(R u69 Z4448 69),(R u44 Z561 44),(R u44 Z561 44)⟩,⟨Z1432,Z5513,Z1432,Z1432⟩,⟨(R u44 Z2257 44),(R (R Z6823 u85 85) u101 101),(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3372,Z7481,Z3372,Z3372⟩⟩,⟨⟨Z778,Z4800,Z778,Z778⟩,⟨Z1638,Z5675,Z1638,Z1638⟩,⟨(R u57 Z2521 57),(R Z6932 u70 70),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3566,(R Z7650 u85 85),Z3566,Z3566⟩⟩,⟨⟨(R u84 Z1022 84),Z4966,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1830,Z6026,Z1830,Z1830⟩,⟨Z2719,Z7071,Z2719,Z2719⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z389 1),(R u69 Z4216 69),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1349,Z5344,Z1349,Z1349⟩,⟨(R u57 Z2095 57),Z6738,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u127 (R u121 Z3056 121) 127),(R Z7322 u77 77),(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨(R Z594 u108 108),(R u69 Z4532 69),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R (R Z1495 u85 85) u125 125),Z5552,(R (R Z1495 u85 85) u125 125),(R (R Z1495 u85 85) u125 125)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6856,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3417,Z7522,Z3417,Z3417⟩⟩,⟨⟨(R u1 Z814 1),Z4836,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1712,Z5710,Z1712,Z1712⟩,⟨Z2608,(R (R Z6965 u70 70) u101 101),Z2608,Z2608⟩,⟨Z3595,Z7698,Z3595,Z3595⟩⟩,⟨⟨Z1079,Z5010,Z1079,Z1079⟩,⟨Z1857,Z6162,Z1857,Z1857⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z7109 u85 85),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3866,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1143 7),Z5222,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1928,(R Z6450 u85 85),Z1928,Z1928⟩,⟨(R u120 Z2910 120),(R Z7178 u77 77),(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨(R (R Z491 u66 66) u73 73),(R u69 Z4316 69),(R (R Z491 u66 66) u73 73),(R (R Z491 u66 66) u73 73)⟩,⟨Z1390,Z5424,Z1390,Z1390⟩,⟨(R u44 Z2196 44),(R Z6771 u77 77),(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨(R u126 Z3209 126),(R (R Z7364 u77 77) u101 101),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z663,(R u69 Z4688 69),Z663,Z663⟩,⟨Z1558,Z5617,Z1558,Z1558⟩,⟨Z2423,(R Z6891 u70 70),Z2423,Z2423⟩,⟨Z3471,Z7588,Z3471,Z3471⟩⟩,⟨⟨Z943,Z4869,Z943,Z943⟩,⟨Z1768,Z5781,Z1768,Z1768⟩,⟨Z2661,(R (R Z7010 u70 70) u101 101),Z2661,Z2661⟩,⟨Z3647,Z7752,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),(R u69 Z4020 69),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u57 Z1239 57),Z5261,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u7 Z1984 7),Z6566,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7227 u85 85),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z548,(R u69 Z4396 69),Z548,Z548⟩,⟨(R Z1419 u20 20),Z5457,(R Z1419 u20 20),(R Z1419 u20 20)⟩,⟨(R u44 Z2245 44),Z6807,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3322,Z7445,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z716 7),Z4774,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1614,Z5648,Z1614,Z1614⟩,⟨Z2482,(R (R Z6911 u70 70) u101 101),Z2482,Z2482⟩,⟨Z3522,(R Z7621 u101 101),Z3522,Z3522⟩⟩,⟨⟨(R u84 Z1010 84),Z4930,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1818,Z5962,Z1818,Z1818⟩,⟨Z2700,(R Z7053 u77 77),Z2700,Z2700⟩,⟨Z3707,Z7801,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u7 Z316 7),(R u69 Z4092 69),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1325,Z5315,Z1325,Z1325⟩,⟨(R Z2054 u56 56),(R Z6718 u70 70),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨Z3018,(R (R Z7295 u77 77) u85 85),Z3018,Z3018⟩⟩,⟨⟨(R u44 Z565 44),(R u69 Z4472 69),(R u44 Z565 44),(R u44 Z565 44)⟩,⟨(R u84 Z1438 84),Z5522,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u44 Z2261 44),(R Z6828 u85 85),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3378,Z7492,Z3378,Z3378⟩⟩,⟨⟨Z782,Z4817,Z782,Z782⟩,⟨Z1646,Z5682,Z1646,Z1646⟩,⟨(R (R Z2556 u81 81) u97 97),(R Z6938 u70 70),(R (R Z2556 u81 81) u97 97),(R (R Z2556 u81 81) u97 97)⟩,⟨Z3572,(R (R Z7661 u85 85) u101 101),Z3572,Z3572⟩⟩,⟨⟨Z1028,Z4982,Z1028,Z1028⟩,⟨Z1834,(R (R Z6054 u70 70) u85 85),Z1834,Z1834⟩,⟨(R (R Z2741 u54 54) u61 61),Z7075,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3752⟩⟩,⟨⟨⟨Z440,(R u69 Z4232 69),Z440,Z440⟩,⟨Z1358,Z5353,Z1358,Z1358⟩,⟨(R u121 Z2115 121),(R Z6748 u77 77),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3060 121),(R (R Z7333 u77 77) u85 85),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z598 u108 108),(R u69 Z4560 69),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R (R (R Z1499 u77 77) u85 85) u125 125),Z5588,(R (R (R Z1499 u77 77) u85 85) u125 125),(R (R (R Z1499 u77 77) u85 85) u125 125)⟩,⟨(R (R (R Z2346 u77 77) u101 101) u125 125),Z6864,(R (R (R Z2346 u77 77) u101 101) u125 125),(R (R (R Z2346 u77 77) u101 101) u125 125)⟩,⟨Z3425,(R Z7533 u101 101),Z3425,Z3425⟩⟩,⟨⟨Z864,Z4841,Z864,Z864⟩,⟨Z1724,Z5730,Z1724,Z1724⟩,⟨Z2617,(R (R Z6974 u70 70) u85 85),Z2617,Z2617⟩,⟨Z3609,(R Z7706 u101 101),Z3609,Z3609⟩⟩,⟨⟨(R (R Z1100 u30 30) u54 54),Z5022,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R Z1866 u108 108),Z6222,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u126 Z2816 126),Z7119,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3821,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1123 u70 70) u85 85),Z5037,(R (R Z1123 u70 70) u85 85),(R (R Z1123 u70 70) u85 85)⟩,⟨Z1873,Z6310,Z1873,Z1873⟩,⟨(R (R Z2847 u56 56) u63 63),Z7135,(R (R Z2847 u56 56) u63 63),(R (R Z2847 u56 56) u63 63)⟩⟩,⟨⟨Z459,(R u69 Z4260 69),Z459,Z459⟩,⟨Z1367,Z5371,Z1367,Z1367⟩,⟨(R (R Z2161 u46 46) u58 58),Z6755,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u44 Z3091 44),(R (R Z7341 u77 77) u85 85),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨Z611,(R u69 Z4596 69),Z611,Z611⟩,⟨(R u126 Z1539 126),Z5599,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u126 Z2384 126),(R Z6871 u101 101),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3443,(R Z7552 u101 101),Z3443,Z3443⟩⟩,⟨⟨(R Z888 u20 20),Z4850,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1737,Z5753,Z1737,Z1737⟩,⟨Z2622,(R Z6983 u70 70),Z2622,Z2622⟩,⟨Z3616,(R Z7721 u101 101),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u69 Z3966 69),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1182,Z5239,Z1182,Z1182⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6486 u85 85),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R u120 Z2925 120) u128 128),Z7192,(R (R u120 Z2925 120) u128 128),(R (R u120 Z2925 120) u128 128)⟩⟩,⟨⟨Z514,(R u69 Z4344 69),Z514,Z514⟩,⟨Z1395,Z5435,Z1395,Z1395⟩,⟨Z2230,Z6783,Z2230,Z2230⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R Z7383 u77 77) u101 101),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨Z690,Z4738,Z690,Z690⟩,⟨(R Z1578 u63 63),Z5625,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u127 Z2433 127),(R Z6896 u70 70),(R u127 Z2433 127),(R u127 Z2433 127)⟩,⟨Z3493,Z7594,Z3493,Z3493⟩⟩,⟨⟨(R u84 Z999 84),Z4881,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1782,Z5798,Z1782,Z1782⟩,⟨Z2668,(R (R Z7024 u70 70) u101 101),Z2668,Z2668⟩,⟨Z3665,(R Z7758 u101 101),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z267,(R u69 Z4036 69),Z267,Z267⟩,⟨(R u121 Z1274 121),Z5273,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u7 Z1993 7),Z6622,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2955 121),Z7248,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z554,(R u69 Z4424 69),Z554,Z554⟩,⟨(R u84 Z1425 84),Z5479,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u44 Z2250 44),(R Z6812 u101 101),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3341,Z7454,Z3341,Z3341⟩⟩,⟨⟨Z758,Z4786,Z758,Z758⟩,⟨(R u64 Z1625 64),Z5665,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R (R Z2503 u108 108) u128 128),(R (R Z6921 u70 70) u77 77),(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,⟨Z3545,(R Z7636 u85 85),Z3545,Z3545⟩⟩,⟨⟨(R u84 Z1015 84),Z4945,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u44 Z1823 44),Z5990,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u120 (R u84 Z2705 84) 120),(R Z7058 u77 77),(R u120 (R u84 Z2705 84) 120),(R u120 (R u84 Z2705 84) 120)⟩,⟨Z3725,Z7815,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u7 Z338 7),(R u69 Z4116 69),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1338,Z5320,Z1338,Z1338⟩,⟨(R u120 Z2070 120),(R Z6724 u70 70),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u57 Z3033 57),(R Z7300 u77 77),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z577,(R u69 Z4492 69),Z577,Z577⟩,⟨Z1459,Z5527,Z1459,Z1459⟩,⟨(R u44 Z2268 44),Z6838,(R u44 Z2268 44),(R u44 Z2268 44)⟩,⟨Z3386,(R Z7505 u85 85),Z3386,Z3386⟩⟩,⟨⟨Z800,Z4828,Z800,Z800⟩,⟨(R Z1657 u128 128),Z5689,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6950 u70 70),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3583,(R (R Z7673 u85 85) u101 101),Z3583,Z3583⟩⟩,⟨⟨(R Z1044 u5 5),Z4991,(R Z1044 u5 5),(R Z1044 u5 5)⟩,⟨Z1845,(R Z6094 u70 70),Z1845,Z1845⟩,⟨(R (R (R Z2769 u85 85) u101 101) u125 125),Z7085,(R (R (R Z2769 u85 85) u101 101) u125 125),(R (R (R Z2769 u85 85) u101 101) u125 125)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3830,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1127 u70 70) u85 85),Z5052,(R (R Z1127 u70 70) u85 85),(R (R Z1127 u70 70) u85 85)⟩,⟨Z1885,Z6362,Z1885,Z1885⟩,⟨(R u120 Z2852 120),Z7147,(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨Z478,(R u69 Z4276 69),Z478,Z478⟩,⟨Z1378,Z5380,Z1378,Z1378⟩,⟨(R Z2185 u108 108),(R Z6764 u77 77),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R Z3121 u108 108),(R Z7353 u77 77),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R Z621 u5 5),(R u69 Z4624 69),(R Z621 u5 5),(R Z621 u5 5)⟩,⟨(R u126 Z1545 126),Z5608,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u126 Z2391 126),(R Z6884 u70 70),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3449,(R Z7568 u85 85),Z3449,Z3449⟩⟩,⟨⟨Z908,Z4860,Z908,Z908⟩,⟨Z1755,Z5759,Z1755,Z1755⟩,⟨Z2642,(R Z6993 u70 70),Z2642,Z2642⟩,⟨Z3633,(R Z7735 u101 101),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u69 Z3992 69),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1206 u56 56),Z5247,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R Z1971 u101 101),Z6526,(R Z1971 u101 101),(R Z1971 u101 101)⟩,⟨(R (R u120 Z2930 120) u128 128),Z7204,(R (R u120 Z2930 120) u128 128),(R (R u120 Z2930 120) u128 128)⟩⟩,⟨⟨(R (R (R Z540 u67 67) u73 73) u79 79),(R u69 Z4364 69),(R (R (R Z540 u67 67) u73 73) u79 79),(R (R (R Z540 u67 67) u73 73) u79 79)⟩,⟨Z1401,Z5444,Z1401,Z1401⟩,⟨(R Z2237 u108 108),Z6793,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7415,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R (R Z702 u70 70) u77 77),Z4743,(R (R Z702 u70 70) u77 77),(R (R Z702 u70 70) u77 77)⟩,⟨(R u127 Z1586 127),Z5630,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u44 Z2459 44),(R (R Z6901 u70 70) u77 77),(R u44 Z2459 44),(R u44 Z2459 44)⟩,⟨Z3501,(R Z7599 u101 101),Z3501,Z3501⟩⟩,⟨⟨(R u84 Z1003 84),Z4892,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1790,Z5812,Z1790,Z1790⟩,⟨(R (R Z2691 u20 20) u56 56),Z7038,(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩,⟨Z3677,(R Z7770 u101 101),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R Z271 u5 5),(R u69 Z4064 69),(R Z271 u5 5),(R Z271 u5 5)⟩,⟨Z1302,Z5285,Z1302,Z1302⟩,⟨Z1998,(R Z6666 u101 101),Z1998,Z1998⟩,⟨(R u121 Z2962 121),(R Z7259 u101 101),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z558,(R u69 Z4440 69),Z558,Z558⟩,⟨(R u84 Z1429 84),Z5501,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u44 Z2254 44),(R Z6819 u85 85),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3355,(R Z7468 u101 101),Z3355,Z3355⟩⟩,⟨⟨Z773,Z4792,Z773,Z773⟩,⟨Z1634,Z5672,Z1634,Z1634⟩,⟨(R u57 Z2509 57),(R (R Z6925 u70 70) u77 77),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3550,(R Z7643 u85 85),Z3550,Z3550⟩⟩,⟨⟨(R u84 Z1019 84),Z4954,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u44 Z1827 44),Z6010,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u120 (R u84 Z2710 84) 120),Z7068,(R u120 (R u84 Z2710 84) 120),(R u120 (R u84 Z2710 84) 120)⟩,⟨Z3732,Z7832,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u7 Z342 7),(R u69 Z4204 69),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1343,Z5341,Z1343,Z1343⟩,⟨(R u57 Z2086 57),(R Z6732 u77 77),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3047 121),(R Z7309 u77 77),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z584,(R u69 Z4520 69),Z584,Z584⟩,⟨(R (R Z1470 u30 30) u61 61),Z5542,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6847,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3412,Z7513,Z3412,Z3412⟩⟩,⟨⟨(R (R Z808 u72 72) u79 79),Z4832,(R (R Z808 u72 72) u79 79),(R (R Z808 u72 72) u79 79)⟩,⟨(R u1 Z1669 1),Z5700,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2599,(R Z6961 u70 70),Z2599,Z2599⟩,⟨Z3591,Z7690,Z3591,Z3591⟩⟩,⟨⟨(R Z1049 u5 5),Z4996,(R Z1049 u5 5),(R Z1049 u5 5)⟩,⟨Z1851,Z6130,Z1851,Z1851⟩,⟨(R u126 Z2803 126),(R Z7101 u101 101),(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3841,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1137 7),Z5206,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z1897 u5 5),Z6418,(R Z1897 u5 5),(R Z1897 u5 5)⟩,⟨(R u120 Z2905 120),(R Z7173 u77 77),(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨(R (R Z487 u66 66) u73 73),(R u69 Z4292 69),(R (R Z487 u66 66) u73 73),(R (R Z487 u66 66) u73 73)⟩,⟨Z1386,Z5395,Z1386,Z1386⟩,⟨Z2189,(R Z6768 u77 77),Z2189,Z2189⟩,⟨(R u126 Z3206 126),(R Z7357 u77 77),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z653,(R u69 Z4652 69),Z653,Z653⟩,⟨Z1554,Z5612,Z1554,Z1554⟩,⟨Z2402,(R Z6888 u70 70),Z2402,Z2402⟩,⟨Z3458,Z7578,Z3458,Z3458⟩⟩,⟨⟨(R Z940 u20 20),Z4864,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1762 u66 66) u97 97),Z5770,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨Z2651,(R Z6999 u70 70),Z2651,Z2651⟩,⟨Z3642,Z7743,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R u69 Z4008 69),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u120 Z1223 120),Z5253,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R (R Z1975 u70 70) u101 101),Z6550,(R (R Z1975 u70 70) u101 101),(R (R Z1975 u70 70) u101 101)⟩,⟨(R u57 Z2945 57),Z7218,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R (R Z545 u67 67) u73 73) u79 79),(R u69 Z4384 69),(R (R (R Z545 u67 67) u73 73) u79 79),(R (R (R Z545 u67 67) u73 73) u79 79)⟩,⟨Z1410,Z5449,Z1410,Z1410⟩,⟨Z2241,(R Z6800 u101 101),Z2241,Z2241⟩,⟨Z3319,(R Z7438 u101 101),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z710 7),Z4768,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1611,Z5636,Z1611,Z1611⟩,⟨(R u64 (R u44 Z2471 44) 64),(R Z6906 u70 70),(R u64 (R u44 Z2471 44) 64),(R u64 (R u44 Z2471 44) 64)⟩,⟨Z3517,(R Z7612 u101 101),Z3517,Z3517⟩⟩,⟨⟨(R u84 Z1007 84),Z4924,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R Z1815 u67 67) u97 97),Z5848,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R u120 Z2697 120),Z7046,(R u120 Z2697 120),(R u120 Z2697 120)⟩,⟨Z3691,(R Z7786 u101 101),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u7 Z306 7),(R u69 Z4080 69),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1314 u30 30) u58 58),Z5301,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2041,(R (R Z6715 u70 70) u77 77),Z2041,Z2041⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7278 u101 101),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u44 Z562 44),(R u69 Z4452 69),(R u44 Z562 44),(R u44 Z562 44)⟩,⟨(R u84 Z1434 84),Z5514,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u44 Z2258 44),(R Z6824 u85 85),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3373,Z7486,Z3373,Z3373⟩⟩,⟨⟨Z779,Z4806,Z779,Z779⟩,⟨Z1640,Z5676,Z1640,Z1640⟩,⟨(R u121 Z2535 121),(R (R Z6934 u70 70) u85 85),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3568,(R Z7653 u85 85),Z3568,Z3568⟩⟩,⟨⟨Z1024,Z4970,Z1024,Z1024⟩,⟨Z1831,(R (R Z6038 u70 70) u77 77),Z1831,Z1831⟩,⟨Z2735,Z7072,Z2735,Z2735⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z392 1),(R u69 Z4220 69),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1350,Z5345,Z1350,Z1350⟩,⟨(R u57 Z2100 57),Z6741,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u127 (R u121 Z3057 121) 127),(R Z7323 u77 77),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R Z595 u108 108),(R u69 Z4540 69),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R (R Z1496 u77 77) u125 125),Z5557,(R (R Z1496 u77 77) u125 125),(R (R Z1496 u77 77) u125 125)⟩,⟨(R (R Z2342 u101 101) u125 125),Z6858,(R (R Z2342 u101 101) u125 125),(R (R Z2342 u101 101) u125 125)⟩,⟨Z3418,Z7524,Z3418,Z3418⟩⟩,⟨⟨(R u1 Z817 1),Z4838,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1717,Z5715,Z1717,Z1717⟩,⟨Z2612,(R (R Z6971 u70 70) u85 85),Z2612,Z2612⟩,⟨Z3596,(R Z7699 u101 101),Z3596,Z3596⟩⟩,⟨⟨Z1082,Z5014,Z1082,Z1082⟩,⟨Z1860,Z6194,Z1860,Z1860⟩,⟨(R u126 (R u120 Z2812 120) 126),(R Z7111 u85 85),(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3868,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1145 7),Z5228,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1931,(R Z6454 u85 85),Z1931,Z1931⟩,⟨(R u120 Z2911 120),(R Z7179 u77 77),(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R Z492 u66 66),(R u69 Z4320 69),(R Z492 u66 66),(R Z492 u66 66)⟩,⟨Z1391,Z5429,Z1391,Z1391⟩,⟨(R u44 Z2198 44),(R Z6772 u77 77),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),(R Z7368 u77 77),(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R u69 Z4696 69),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1564,Z5618,Z1564,Z1564⟩,⟨(R Z2426 u63 63),(R Z6892 u70 70),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3472,Z7589,Z3472,Z3472⟩⟩,⟨⟨(R u84 Z952 84),Z4870,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1771,Z5784,Z1771,Z1771⟩,⟨Z2662,(R Z7011 u70 70),Z2662,Z2662⟩,⟨Z3649,Z7753,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z4021,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨(R u57 Z1242 57),Z5266,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u7 Z1986 7),Z6602,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2949 121),(R Z7229 u85 85),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u44 Z550 44),(R u69 Z4400 69),(R u44 Z550 44),(R u44 Z550 44)⟩,⟨(R Z1420 u20 20),Z5462,(R Z1420 u20 20),(R Z1420 u20 20)⟩,⟨(R u44 Z2246 44),Z6808,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3325,Z7446,Z3325,Z3325⟩⟩,⟨⟨(R u7 Z719 7),Z4775,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u64 Z1615 64),Z5654,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z2484,(R (R Z6917 u70 70) u77 77),Z2484,Z2484⟩,⟨Z3524,(R Z7622 u101 101),Z3524,Z3524⟩⟩,⟨⟨(R u84 Z1011 84),Z4935,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1819,(R Z5966 u77 77),Z1819,Z1819⟩,⟨(R u84 Z2701 84),(R Z7054 u77 77),(R u84 Z2701 84),(R u84 Z2701 84)⟩,⟨Z3710,(R Z7803 u101 101),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R u69 Z4096 69),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,⟨Z1326,Z5316,Z1326,Z1326⟩,⟨(R Z2055 u56 56),(R (R Z6719 u70 70) u85 85),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z3020 57),(R Z7296 u77 77),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u44 Z566 44),(R u69 Z4476 69),(R u44 Z566 44),(R u44 Z566 44)⟩,⟨Z1439,Z5523,Z1439,Z1439⟩,⟨(R u44 Z2262 44),Z6829,(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨Z3380,(R Z7495 u101 101),Z3380,Z3380⟩⟩,⟨⟨Z783,Z4819,Z783,Z783⟩,⟨Z1649,Z5683,Z1649,Z1649⟩,⟨Z2560,(R Z6939 u70 70),Z2560,Z2560⟩,⟨Z3574,(R Z7662 u85 85),Z3574,Z3574⟩⟩,⟨⟨Z1030,Z4984,Z1030,Z1030⟩,⟨(R u44 Z1835 44),(R Z6058 u70 70),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7076 u101 101),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3753⟩⟩,⟨⟨⟨Z452,(R u69 Z4236 69),Z452,Z452⟩,⟨Z1359,Z5354,Z1359,Z1359⟩,⟨(R u121 Z2121 121),Z6749,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3071,(R (R Z7334 u77 77) u85 85),Z3071,Z3071⟩⟩,⟨⟨Z600,(R u69 Z4564 69),Z600,Z600⟩,⟨(R u126 Z1530 126),Z5589,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R (R Z2347 u77 77) u101 101) u125 125),Z6866,(R (R (R Z2347 u77 77) u101 101) u125 125),(R (R (R Z2347 u77 77) u101 101) u125 125)⟩,⟨Z3427,Z7539,Z3427,Z3427⟩⟩,⟨⟨Z873,Z4842,Z873,Z873⟩,⟨Z1726,Z5733,Z1726,Z1726⟩,⟨Z2618,(R (R Z6975 u70 70) u85 85),Z2618,Z2618⟩,⟨Z3610,Z7707,Z3610,Z3610⟩⟩,⟨⟨(R (R Z1101 u30 30) u54 54),Z5023,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1867,Z6226,Z1867,Z1867⟩,⟨(R u126 Z2818 126),(R Z7122 u101 101),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3806⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33008 ok33008)
