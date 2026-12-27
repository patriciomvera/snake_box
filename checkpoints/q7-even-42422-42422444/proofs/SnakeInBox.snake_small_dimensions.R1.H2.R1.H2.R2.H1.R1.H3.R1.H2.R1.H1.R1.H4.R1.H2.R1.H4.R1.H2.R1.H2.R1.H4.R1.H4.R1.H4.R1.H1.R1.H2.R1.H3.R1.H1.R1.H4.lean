import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s34401 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1277980) (lf 118754235842586) (lf 155653)) (node (lf 4094074901) (lf 123156577386536) (lf 4094074901) (lf 4094074901)) (node (lf 52232909840411) (lf 117661971955796) (lf 52232909840411) (lf 52232909840411)) (node (lf 7986798647) (lf 138000520839210) (lf 7986798647) (lf 7986798647))) (node (node (lf 10805764245) (lf 128655075131446) (lf 891809490222497840) (lf 10805764245)) (node (lf 12684992669) (lf 139649520484396) (lf 12684992669) (lf 12684992669)) (node (lf 12986944728738600517712) (lf 8634103159368411021388) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9445881521099733975230) (lf 7674521149379438624776) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 3422871587) (lf 136354743648356) (lf 3422871587) (lf 3422871587)) (node (lf 12175328513094859710530) (lf 8634112153373526245428) (lf 12175328513094859710530) (lf 12175328513094859710530)) (node (lf 66528037642343) (lf 8412724223781565628506) (lf 66528037642343) (lf 66528037642343)) (node (lf 3244331) (lf 882787994900283404) (lf 3244331) (lf 3244331))) (node (node (lf 58826892337187) (lf 8043699236229295472668) (lf 58826892337187) (lf 58826892337187)) (node (lf 102762974708232082422267924) (lf 9371999931821271629878) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1144046262788374758) (lf 1130534357481406472) (lf 1144046262788374758) (lf 1144046262788374758)) (node (lf 3244383) (lf 8191327227616722354196) (lf 3244383) (lf 3244383)))) (node (node (node (lf 1188972292932182020) (lf 1376296) (lf 7969741127546529169444) (lf 1188972292932182020)) (node (lf 7986470967) (lf 9371900844932887904296) (lf 7986470967) (lf 7986470967)) (node (lf 6510321741) (lf 139652339056726) (lf 6510321741) (lf 6510321741)) (node (lf 13872496543863466164312) (lf 1130534360165761072) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 50029859676187) (lf 1835104) (lf 999903577860980798) (lf 50029859676187)) (node (lf 139650796044470) (lf 8412697176895033917484) (lf 139650796044470) (lf 139650796044470)) (node (lf 7181492323) (lf 8486466160781729382484) (lf 7181492323) (lf 7181492323)) (node (lf 3449251) (lf 720650712136286216) (lf 3449251) (lf 3449251))) (node (node (lf 125906229469349) (lf 7822176177757792567324) (lf 125906229469349) (lf 125906229469349)) (node (lf 1062970472298815684) (lf 123157516910646) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 58830516477995) (lf 8855464099248444571744) (lf 58830516477995) (lf 58830516477995)) (node (lf 3227961) (lf 972865486348091404) (lf 3227961) (lf 3227961))) (node (node (lf 90673421238059478307651620) (lf 8486466129995403804700) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 48934106488855) (lf 8043699252721969889338) (lf 48934106488855) (lf 48934106488855)) (node (lf 141303419117745) (lf 137998775828502) (lf 141303419117745) (lf 141303419117745)) (node (lf 3424615) (lf 82470351749142) (lf 3424615) (lf 3424615)))) (node (node (node (lf 2214731789) (lf 112161729380396) (lf 8191210143922015158310) (lf 2214731789)) (node (lf 8120623157) (lf 9372026945722454507560) (lf 8120623157) (lf 8120623157)) (node (lf 1826911) (lf 131956697071716) (lf 1826911) (lf 1826911)) (node (lf 1007709) (lf 122053643190346) (lf 1007709) (lf 1007709))) (node (node (lf 85837127663781805736280084) (lf 139651667968076) (lf 972891875701358672) (lf 85837127663781805736280084)) (node (lf 14295867589) (lf 9150638997438796218412) (lf 14295867589) (lf 14295867589)) (node (lf 107598678076773038304280612) (lf 9150611997831264501844) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3244303) (lf 8781397851398063046664) (lf 3244303) (lf 3244303))) (node (node (lf 126456052383911) (lf 9150395794262824747036) (lf 126456052383911) (lf 126456052383911)) (node (lf 1712209) (lf 7896161326730020814902) (lf 1712209) (lf 1712209)) (node (lf 7584194637) (lf 9372026978707803340900) (lf 7584194637) (lf 7584194637)) (node (lf 3211591) (lf 104460584468492) (lf 3211591) (lf 3211591))) (node (node (lf 4228243499) (lf 9150638988642703196188) (lf 4228243499) (lf 4228243499)) (node (lf 9076770979996205891734) (lf 8412697184591615311930) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 679987) (lf 16844931098) (lf 679987) (lf 679987)) (node (lf 3391859) (lf 972859989864153110) (lf 3391859) (lf 3391859)))) (node (node (node (lf 46732801187861) (lf 119858847760436) (lf 891817184522125354) (lf 46732801187861)) (node (lf 1126004373065261234) (lf 8412553061706957799468) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 105785658223678075989245982) (lf 8486457149184428113996) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 1810621) (lf 74769609359368) (lf 1810621) (lf 1810621))) (node (node (lf 6375596059) (lf 123159932829786) (lf 6375596059) (lf 6375596059)) (node (lf 14564335815) (lf 126455917625396) (lf 14564335815) (lf 14564335815)) (node (lf 108203214782563847118798886) (lf 9371927891819419615318) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3326235) (lf 882780298721918984) (lf 3326235) (lf 3326235))) (node (node (lf 57727649128485) (lf 8633913981795782049820) (lf 57727649128485) (lf 57727649128485)) (node (lf 5839167571) (lf 8634058111277509328950) (lf 5839167571) (lf 5839167571)) (node (lf 1957999) (lf 138003608412254) (lf 1957999) (lf 1957999)) (node (lf 3391829) (lf 81370839990292) (lf 3391829) (lf 3391829))) (node (node (lf 16107577516) (lf 9150404808059149271080) (lf 16107577516) (lf 16107577516)) (node (lf 16711885015) (lf 8855491099955487916090) (lf 16711885015) (lf 16711885015)) (node (lf 991349) (lf 137999715483684) (lf 991349) (lf 991349)) (node (lf 3441021) (lf 6979665946) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 548883) (lf 119857237147676) (lf 7969741125347505913888) (lf 548883)) (node (lf 99517816152213) (lf 131952670539816) (lf 99517816152213) (lf 99517816152213)) (node (lf 104576584816600607743361050) (lf 126458065109076) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 16712130775) (lf 16844931114) (lf 16712130775) (lf 16712130775))) (node (node (lf 14563942551) (lf 119859250413626) (lf 8191327243009885143088) (lf 14563942551)) (node (lf 34638576148511) (lf 8412634126500250615852) (lf 34638576148511) (lf 34638576148511)) (node (lf 123710025179345) (lf 8634112166567665778764) (lf 123710025179345) (lf 123710025179345)) (node (lf 17249018097) (lf 720650709317664776) (lf 17249018097) (lf 17249018097))) (node (node (lf 87650737709102135901454371) (lf 136354877866086) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 44535388921925) (lf 7822257256844736544822) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129454227497) (lf 9371954915616207143002) (lf 62129454227497) (lf 62129454227497)) (node (lf 3457325) (lf 82470351585292) (lf 3457325) (lf 3457325))) (node (node (lf 10994736874783114616866) (lf 8633995046589074866204) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 117112149942421) (lf 112162668904506) (lf 117112149942421) (lf 117112149942421)) (node (lf 139654017663206) (lf 137999715434508) (lf 139654017663206) (lf 139654017663206)) (node (lf 3342687) (lf 972859988789903382) (lf 3342687) (lf 3342687)))) (node (node (node (lf 42334217707533) (lf 119858042454056) (lf 7969786163542802956324) (lf 42334217707533)) (node (lf 93696104730988573316399126) (lf 8265123222106065813544) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 6241755165) (lf 128657491050586) (lf 6241755165) (lf 6241755165)) (node (lf 136905708437720) (lf 1130517868430622782) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 10404224882845128286226) (lf 1966192) (lf 1071964470836527172) (lf 10404224882845128286226)) (node (lf 5033746499) (lf 9150593961442522431532) (lf 5033746499) (lf 5033746499)) (node (lf 7181459491) (lf 8634058127770183745620) (lf 7181459491) (lf 7181459491)) (node (lf 3178761) (lf 6493992579054663139336) (lf 3178761) (lf 3178761))) (node (node (lf 125356406538405) (lf 6641602571436743295004) (lf 125356406538405) (lf 125356406538405)) (node (lf 129757137707204) (lf 131953610063926) (lf 129757137707204) (lf 129757137707204)) (node (lf 109412288167125515646877738) (lf 9371981940512506298464) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3440955) (lf 91262283989004) (lf 3440955) (lf 3440955))) (node (node (lf 103915728511141) (lf 8855419025868775440412) (lf 103915728511141) (lf 103915728511141)) (node (lf 65426780905495) (lf 9150503897146556252218) (lf 65426780905495) (lf 65426780905495)) (node (lf 9445818464107209818288) (lf 1130507970141470742) (lf 9445818464107209818288) (lf 9445818464107209818288)) (node (lf 3391851) (lf 7969849206241004863510) (lf 3391851) (lf 3391851)))) (node (node (node (lf 3288473609) (lf 123156845821996) (lf 8191246172719034187814) (lf 3288473609)) (node (lf 1405189058061565992) (lf 8633886968994110799916) (lf 1405189058061565992) (lf 1405189058061565992)) (node (lf 53332690001999) (lf 131956831289446) (lf 53332690001999) (lf 53332690001999)) (node (lf 761917) (lf 1130525566220091472) (lf 761917) (lf 761917))) (node (node (lf 121506840682645) (lf 125358553464916) (lf 1071978764487688286) (lf 121506840682645)) (node (lf 125358554316997) (lf 7896026217641687826484) (lf 125358554316997) (lf 125358554316997)) (node (lf 130307497435301) (lf 9371981933915436531796) (lf 130307497435301) (lf 130307497435301)) (node (lf 3195157) (lf 972852292208640008) (lf 3195157) (lf 3195157))) (node (node (lf 26940786663461) (lf 7822239228152575868956) (lf 26940786663461) (lf 26940786663461)) (node (lf 62127843418129) (lf 8486457137089800208438) (lf 62127843418129) (lf 62127843418129)) (node (lf 7315497005) (lf 9371999958209550696550) (lf 7315497005) (lf 7315497005)) (node (lf 3342663) (lf 6979928076) (lf 3342663) (lf 3342663))) (node (node (lf 7449600047) (lf 94569274638376) (lf 7449600047) (lf 7449600047)) (node (lf 53332287348821) (lf 9150566947541339553850) (lf 53332287348821) (lf 53332287348821)) (node (lf 2007219) (lf 138003608223770) (lf 2007219) (lf 2007219)) (node (lf 3252619) (lf 87963749056538) (lf 3252619) (lf 3252619)))) (node (node (node (lf 14295474325) (lf 128654940913716) (lf 104460584468522) (lf 14295474325)) (node (lf 1548349) (lf 9150422824656682041388) (lf 1548349) (lf 1548349)) (node (lf 140202699612375) (lf 9371900864724097204300) (lf 140202699612375) (lf 140202699612375)) (node (lf 69826975227967) (lf 999873890375270408) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 1318945) (lf 131956025983066) (lf 1318945) (lf 1318945)) (node (lf 14564237449) (lf 139650057355316) (lf 14564237449) (lf 14564237449)) (node (lf 135805726941351) (lf 9150593984532266614870) (lf 135805726941351) (lf 135805726941351)) (node (lf 3178785) (lf 936823494653067272) (lf 3178785) (lf 3178785))) (node (node (lf 7046832169) (lf 112160655638556) (lf 7046832169) (lf 7046832169)) (node (lf 6107586627) (lf 8855446061760190873654) (lf 6107586627) (lf 6107586627)) (node (lf 62129856929839) (lf 1130494775062216712) (lf 62129856929839) (lf 62129856929839)) (node (lf 3359063) (lf 7010483405318030360596) (lf 3359063) (lf 3359063))) (node (node (lf 3691421747) (lf 7896044225443127574568) (lf 3691421747) (lf 3691421747)) (node (lf 15101272277) (lf 9372026955618059157562) (lf 15101272277) (lf 15101272277)) (node (lf 2040053) (lf 1130525563267301412) (lf 2040053) (lf 2040053)) (node (lf 3359103) (lf 104458571202586) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 4630585349) (lf 128653330300956) (lf 7969849211738563002400) (lf 4630585349)) (node (lf 1098977826827436180) (lf 8043699242826365239336) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 137453719216338) (lf 139652204838996) (lf 137453719216338) (lf 137453719216338)) (node (lf 17114783927) (lf 16845176874) (lf 17114783927) (lf 17114783927))) (node (node (lf 14563844233) (lf 128655343566906) (lf 891817186803892286) (lf 14563844233)) (node (lf 69823216672815) (lf 9371864818334892130348) (lf 69823216672815) (lf 69823216672815)) (node (lf 141302345375905) (lf 8855491109851092566092) (lf 141302345375905) (lf 141302345375905)) (node (lf 3162371) (lf 855758700152045576) (lf 3162371) (lf 3162371))) (node (node (lf 55528357437477) (lf 139653681234026) (lf 55528357437477) (lf 55528357437477)) (node (lf 42336231399437) (lf 8412553067204515938358) (lf 42336231399437) (lf 42336231399437)) (node (lf 1925227) (lf 9150621008329054142554) (lf 1925227) (lf 1925227)) (node (lf 3309873) (lf 4966268940) (lf 3309873) (lf 3309873))) (node (node (lf 26941055131685) (lf 8043735265026314502172) (lf 26941055131685) (lf 26941055131685)) (node (lf 9002984002601856041108) (lf 123157785346106) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 62129856716849) (lf 104461859536908) (lf 62129856716849) (lf 62129856716849)) (node (lf 3514795) (lf 8191075027137100775446) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9887797121270329483268) (lf 128654135607336) (lf 972867686445547556) (lf 9887797121270329483268)) (node (lf 135802505322663) (lf 8486529186987256873000) (lf 135802505322663) (lf 135802505322663)) (node (lf 14832853149) (lf 125359358771296) (lf 14832853149) (lf 14832853149)) (node (lf 1007723) (lf 1071961172771455038) (lf 1007723) (lf 1007723))) (node (node (lf 18143888236565) (lf 117661435084876) (lf 972886378143219782) (lf 18143888236565)) (node (lf 1613893) (lf 8855464070661142249516) (lf 1613893) (lf 1613893)) (node (lf 128658297356515) (lf 8412724220483030745172) (lf 128658297356515) (lf 128658297356515)) (node (lf 3293449) (lf 6494001586253917896712) (lf 3293449) (lf 3293449))) (node (node (lf 56628540153895) (lf 7822194192156302082076) (lf 56628540153895) (lf 56628540153895)) (node (lf 6376005711) (lf 7896125297933001785398) (lf 6376005711) (lf 6376005711)) (node (lf 137454793089250) (lf 9372063005305799114848) (lf 137454793089250) (lf 137454793089250)) (node (lf 3244351) (lf 4966400012) (lf 3244351) (lf 3244351))) (node (node (lf 129754184655012) (lf 8634085118581622439964) (lf 129754184655012) (lf 129754184655012)) (node (lf 122610110881991) (lf 8265096210403906191418) (lf 122610110881991) (lf 122610110881991)) (node (lf 1007735) (lf 1130534358420930582) (lf 1007735) (lf 1007735)) (node (lf 3285391) (lf 882787995303313430) (lf 3285391) (lf 3285391)))) (node (node (node (lf 5436219409) (lf 131952938975276) (lf 972868785957175334) (lf 5436219409)) (node (lf 33539064422427) (lf 8412535047308448284716) (lf 33539064422427) (lf 33539064422427)) (node (lf 69825498701855) (lf 136355146301546) (lf 69825498701855) (lf 69825498701855)) (node (lf 2056413) (lf 138003608305758) (lf 2056413) (lf 2056413))) (node (node (lf 120958896832669) (lf 136353669906516) (lf 120958896832669) (lf 120958896832669)) (node (lf 1468229558850871362) (lf 8855274923874838855732) (lf 1468229558850871362) (lf 1468229558850871362)) (node (lf 9003074083391570215076) (lf 9150666041026793046100) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3277079) (lf 792708306174345224) (lf 3277079) (lf 3277079))) (node (node (lf 3288670247) (lf 8855256896282189807644) (lf 3288670247) (lf 3288670247)) (node (lf 101553901350691461298487312) (lf 8265105215404137693238) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 15906726061) (lf 9150666053121420951658) (lf 15906726061) (lf 15906726061)) (node (lf 3391821) (lf 675621309711040532) (lf 3391821) (lf 3391821))) (node (node (lf 62125695672361) (lf 98967321215016) (lf 62125695672361) (lf 62125695672361)) (node (lf 12691900407449987498068) (lf 8486529196882861523002) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 2023603) (lf 137999447048224) (lf 2023603) (lf 2023603)) (node (lf 3449251) (lf 87967909806106) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1237015) (lf 102266795671606) (lf 1071965570347876394) (lf 1237015)) (node (lf 4094074925) (lf 117659287601196) (lf 4094074925) (lf 4094074925)) (node (lf 139653010940118) (lf 8634058123372137234508) (lf 139653010940118) (lf 139653010940118)) (node (lf 14093884496544902529086) (lf 666607514460258312) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10625756950164884652048) (lf 126458870415456) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 114362498449544) (lf 9150539922645040398388) (lf 114362498449544) (lf 114362498449544)) (node (lf 1108016365720846502) (lf 8855473100950141190230) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3326241) (lf 8781650052977196253192) (lf 3326241) (lf 3326241))) (node (node (lf 92919941079177) (lf 123155772080156) (lf 92919941079177) (lf 92919941079177)) (node (lf 14698602707) (lf 8855464076158700388406) (lf 14698602707) (lf 14698602707)) (node (lf 69826438324303) (lf 891787500862357512) (lf 69826438324303) (lf 69826438324303)) (node (lf 3227993) (lf 8781370836397368541204) (lf 3227993) (lf 3227993))) (node (node (lf 3691405347) (lf 8486340035802906968104) (lf 3691405347) (lf 3691405347)) (node (lf 16711950553) (lf 119860458373196) (lf 16711950553) (lf 16711950553)) (node (lf 8523817079) (lf 1130500274633703462) (lf 8523817079) (lf 8523817079)) (node (lf 3473791) (lf 972886377069330458) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 4630814725) (lf 94569274638376) (lf 936836690403262496) (lf 4630814725)) (node (lf 3691405351) (lf 7896161319033439420456) (lf 3691405351) (lf 3691405351)) (node (lf 6241869909) (lf 126458199326806) (lf 6241869909) (lf 6241869909)) (node (lf 2039929) (lf 138000521052208) (lf 2039929) (lf 2039929))) (node (node (lf 118757323341960) (lf 1671244) (lf 7969930293024530235454) (lf 118757323341960)) (node (lf 12819316918) (lf 9150539918246993887276) (lf 12819316918) (lf 12819316918)) (node (lf 9445746396616225063072) (lf 9372062994310682837068) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3252619) (lf 999873890375385096) (lf 3252619) (lf 3252619))) (node (node (lf 55528894341157) (lf 6346436651858344083484) (lf 55528894341157) (lf 55528894341157)) (node (lf 100344827939109294114947140) (lf 112162400469046) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 59930565173291) (lf 9371999951612480929882) (lf 59930565173291) (lf 59930565173291)) (node (lf 3522869) (lf 747685501624123404) (lf 3522869) (lf 3522869))) (node (node (lf 24741897609229) (lf 8634031075386093895708) (lf 24741897609229) (lf 24741897609229)) (node (lf 52232775721043) (lf 131953878499386) (lf 52232775721043) (lf 52232775721043)) (node (lf 13577312605488510795824) (lf 138002668584972) (lf 13577312605488510795824) (lf 13577312605488510795824)) (node (lf 3457381) (lf 747680008495218710) (lf 3457381) (lf 3457381)))) (node (node (node (lf 647199) (lf 98967589650476) (lf 7969786164642314584102) (lf 647199)) (node (lf 1107986125593821334) (lf 9150620980841263448104) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 14832804045) (lf 136354475212896) (lf 14832804045) (lf 14832804045)) (node (lf 2056427) (lf 1130525565549002822) (lf 2056427) (lf 2056427))) (node (node (lf 33537051025429) (lf 126457528238156) (lf 114356189265994) (lf 33537051025429)) (node (lf 55531042086981) (lf 8855473077860397006892) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731139264549) (lf 9150593983432754987092) (lf 57731139264549) (lf 57731139264549)) (node (lf 3260685) (lf 7674593206973476683784) (lf 3260685) (lf 3260685))) (node (node (lf 10847144912193109418018) (lf 8855211860285916020764) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 7449731147) (lf 8633995060882726027318) (lf 7449731147) (lf 7449731147)) (node (lf 7315742821) (lf 8855491123045232099428) (lf 7315742821) (lf 7315742821)) (node (lf 3547567) (lf 96764002959372) (lf 3547567) (lf 3547567))) (node (node (lf 3288719399) (lf 9371972895929856196636) (lf 3288719399) (lf 3288719399)) (node (lf 122609976533143) (lf 8043744288718243676218) (lf 122609976533143) (lf 122609976533143)) (node (lf 1007715) (lf 16844668954) (lf 1007715) (lf 1007715)) (node (lf 3441009) (lf 936831191234461718) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1220629) (lf 1474612) (lf 96761989693482) (lf 1220629)) (node (lf 32439015923739) (lf 102266124582956) (lf 32439015923739) (lf 32439015923739)) (node (lf 69825364418639) (lf 139654620758136) (lf 69825364418639) (lf 69825364418639)) (node (lf 2105533) (lf 675614712372756488) (lf 2105533) (lf 2105533))) (node (node (lf 2214846487) (lf 128657222615126) (lf 2214846487) (lf 2214846487)) (node (lf 15436792007) (lf 117659824472116) (lf 15436792007) (lf 15436792007)) (node (lf 61029942616103) (lf 8486484176279750525014) (lf 61029942616103) (lf 61029942616103)) (node (lf 3195163) (lf 855758700957646856) (lf 3195163) (lf 3195163))) (node (node (lf 7046766631) (lf 7822257242551085383708) (lf 7046766631) (lf 7046766631)) (node (lf 132506252353741) (lf 9150548930943806783542) (lf 132506252353741) (lf 132506252353741)) (node (lf 15906676941) (lf 16845283354) (lf 15906676941) (lf 15906676941)) (node (lf 3211601) (lf 81366679240724) (lf 3211601) (lf 3211601))) (node (node (lf 11216124826914795094032) (lf 7822239234749645635624) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14564384981) (lf 8634112156672061128762) (lf 14564384981) (lf 14564384981)) (node (lf 1859795) (lf 137999447310368) (lf 1859795) (lf 1859795)) (node (lf 3219847) (lf 91266444738586) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1252047979033116695) (lf 117659958689846) (lf 118754235842602) (lf 1252047979033116695)) (node (lf 12685107373) (lf 126455380754476) (lf 12685107373) (lf 12685107373)) (node (lf 53332690018385) (lf 8634085144969901506636) (lf 53332690018385) (lf 53332690018385)) (node (lf 140204310388959) (lf 6493929528659879837704) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 15033704604) (lf 139653010145376) (lf 15033704604) (lf 15033704604)) (node (lf 58829979623499) (lf 8634058110177997701172) (lf 58829979623499) (lf 58829979623499)) (node (lf 9076870067985174806694) (lf 9150639020528540401750) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3227943) (lf 81368826675212) (lf 3227943) (lf 3227943))) (node (node (lf 96768366002340) (lf 131951865233436) (lf 96768366002340) (lf 96768366002340)) (node (lf 48933972254741) (lf 9150620988537844842550) (lf 48933972254741) (lf 48933972254741)) (node (lf 140203907735787) (lf 1130517864806744072) (lf 140203907735787) (lf 140203907735787)) (node (lf 3473755) (lf 7969876226739257507860) (lf 3473755) (lf 3473755))) (node (node (lf 1482805) (lf 112161460944936) (lf 1482805) (lf 1482805)) (node (lf 1794139) (lf 128656551526476) (lf 1794139) (lf 1794139)) (node (lf 8523800679) (lf 1130517866820010022) (lf 8523800679) (lf 8523800679)) (node (lf 94568469331996) (lf 6979928090) (lf 94568469331996) (lf 94568469331996)))))) (node (node (node (node (node (lf 286725) (lf 112160655638556) (lf 1071975465952673818) (lf 286725)) (node (lf 3557072917) (lf 125355600674856) (lf 3557072917) (lf 3557072917)) (node (lf 50033349713947) (lf 119860995244116) (lf 50033349713947) (lf 50033349713947)) (node (lf 7986667575) (lf 138001460477994) (lf 7986667575) (lf 7986667575))) (node (node (lf 10134659209) (lf 136351656640566) (lf 972874282441457712) (lf 10134659209)) (node (lf 851282596235411612) (lf 7822338316140471222316) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 12986944728738600517664) (lf 8855464088253328293964) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 17249067257) (lf 7969669054559328321544) (lf 17249067257) (lf 17249067257))) (node (node (lf 6644097059) (lf 139653278580836) (lf 6644097059) (lf 6644097059)) (node (lf 12175328519692063703115) (lf 8855473082258443518004) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 62129454243881) (lf 8486511200076538052698) (lf 62129454243881) (lf 62129454243881)) (node (lf 3260715) (lf 82468338319372) (lf 3260715) (lf 3260715))) (node (node (lf 58827831877675) (lf 8265060165114212745244) (lf 58827831877675) (lf 58827831877675)) (node (lf 102762974726246480931749908) (lf 9150666024534118629430) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 131957436268774) (lf 137998775795724) (lf 131957436268774) (lf 131957436268774)) (node (lf 3277151) (lf 972858890352525332) (lf 3277151) (lf 3277151)))) (node (node (node (lf 145138219294724) (lf 112161460944936) (lf 747687705076613156) (lf 145138219294724)) (node (lf 3691307031) (lf 8265105207707556298792) (lf 3691307031) (lf 3691307031)) (node (lf 6510321693) (lf 123159932829786) (lf 6510321693) (lf 6510321693)) (node (lf 1153058410315284696) (lf 1130511271360757822) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 50029725442067) (lf 1867876) (lf 8781650082664010203198) (lf 50029725442067)) (node (lf 4765294659) (lf 8634058105779951190060) (lf 4765294659) (lf 4765294659)) (node (lf 6913024067) (lf 8855401042256591503444) (lf 6913024067) (lf 6913024067)) (node (lf 3482023) (lf 7969714090555602108424) (lf 3482023) (lf 3482023))) (node (node (lf 125906229502117) (lf 8043537106642709839900) (lf 125906229502117) (lf 125906229502117)) (node (lf 120960239378628) (lf 125356540198966) (lf 120960239378628) (lf 120960239378628)) (node (lf 109412288176133265261609034) (lf 9150612004428334268512) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3277113) (lf 87967909806092) (lf 3277113) (lf 3277113))) (node (node (lf 90673421238059478307651596) (lf 8634040082585348653084) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 52232641470535) (lf 8265060181606887161914) (lf 52232641470535) (lf 52232641470535)) (node (lf 1153054011731837136) (lf 1130491477466808342) (lf 1153054011731837136) (lf 1153054011731837136)) (node (lf 3457383) (lf 7969786155846221561878) (lf 3457383) (lf 3457383)))) (node (node (node (lf 3288473613) (lf 116559775957036) (lf 855775195645329446) (lf 3288473613)) (node (lf 8120623145) (lf 6862999537914772619308) (lf 8120623145) (lf 8120623145)) (node (lf 53332690034775) (lf 136354743648356) (lf 53332690034775) (lf 53332690034775)) (node (lf 1007677) (lf 138003608223818) (lf 1007677) (lf 1007677))) (node (node (lf 85837127663780156267462668) (lf 117661971955796) (lf 999917871512141912) (lf 85837127663780156267462668)) (node (lf 15369609413) (lf 9150666019036560490540) (lf 15369609413) (lf 15369609413)) (node (lf 107598678076771388835266596) (lf 8634112170965712289876) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3260687) (lf 855758700152176648) (lf 3260687) (lf 3260687))) (node (node (lf 126456052383911) (lf 6863008536317934354460) (lf 126456052383911) (lf 126456052383911)) (node (lf 62127843434573) (lf 8043735279319965663286) (lf 62127843434573) (lf 62127843434573)) (node (lf 7584194605) (lf 9372063007504822370404) (lf 7584194605) (lf 7584194605)) (node (lf 3227975) (lf 1071961172301299724) (lf 3227975) (lf 3227975))) (node (node (lf 7449468971) (lf 9372026939125384740892) (lf 7449468971) (lf 7449468971)) (node (lf 9076798002144061472918) (lf 8486484160886587736122) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 111830139851395718072385586) (lf 138002668584986) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 3424627) (lf 999881587628425238) (lf 3424627) (lf 3424627)))) (node (node (node (lf 46732801122309) (lf 123157382692916) (lf 104458571202602) (lf 46732801122309)) (node (lf 137451705696443) (lf 8486340038001930223660) (lf 137451705696443) (lf 137451705696443)) (node (lf 123710025195735) (lf 8634031101774372962380) (lf 123710025195735) (lf 123710025195735)) (node (lf 9445858999802391134396) (lf 891787497707765768) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 4228112407) (lf 125358956118106) (lf 4228112407) (lf 4228112407)) (node (lf 14027382921) (lf 128654940913716) (lf 14027382921) (lf 14027382921)) (node (lf 108203214755541699262988326) (lf 8412724221582542372950) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3375389) (lf 891787497976676360) (lf 3375389) (lf 3375389))) (node (node (lf 7046766629) (lf 8855274910680699322396) (lf 7046766629) (lf 7046766629)) (node (lf 6107603027) (lf 9150566945342316298294) (lf 6107603027) (lf 6107603027)) (node (lf 62129856929895) (lf 137997836189704) (lf 62129856929895) (lf 62129856929895)) (node (lf 3424597) (lf 1071938082556821524) (lf 3424597) (lf 3424597))) (node (node (lf 16107577512) (lf 9371765736944066543656) (lf 16107577512) (lf 16107577512)) (node (lf 1777879) (lf 9150639005135377612858) (lf 1777879) (lf 1777879)) (node (lf 958565) (lf 1130500274499485732) (lf 958565) (lf 958565)) (node (lf 3473789) (lf 972874282441244698) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 548899) (lf 123155772080156) (lf 747685506053357600) (lf 548899)) (node (lf 103915996881045) (lf 136350717116456) (lf 103915996881045) (lf 103915996881045)) (node (lf 122610379350227) (lf 128657088397396) (lf 122610379350227) (lf 122610379350227)) (node (lf 16712130743) (lf 138002668585002) (lf 16712130743) (lf 16712130743))) (node (node (lf 14563860617) (lf 123157785346106) (lf 972874283515314224) (lf 14563860617)) (node (lf 69823216705591) (lf 8633995055385167888428) (lf 69823216705591) (lf 69823216705591)) (node (lf 123710025179297) (lf 8855473095452583051340) (lf 123710025179297) (lf 123710025179297)) (node (lf 17249018081) (lf 738665108095582216) (lf 17249018081) (lf 17249018081))) (node (node (lf 1351717) (lf 139653412798566) (lf 1351717) (lf 1351717)) (node (lf 51132727140427) (lf 7896044233139708969014) (lf 51132727140427) (lf 51132727140427)) (node (lf 66527500738601) (lf 8855464095949909688410) (lf 66527500738601) (lf 66527500738601)) (node (lf 3178801) (lf 91262015455244) (lf 3178801) (lf 3178801))) (node (node (lf 10994736881380318609451) (lf 8855355975473992138780) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 119311307415701) (lf 116560715481146) (lf 119311307415701) (lf 119311307415701)) (node (lf 1974385) (lf 137999849668620) (lf 1974385) (lf 1974385)) (node (lf 3408225) (lf 999881586956779542) (lf 3408225) (lf 3408225)))) (node (node (node (lf 42334217805837) (lf 123156577386536) (lf 792723701350400036) (lf 42334217805837)) (node (lf 105015642841255) (lf 9150566937645734903848) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101305051) (lf 131956025983066) (lf 15101305051) (lf 15101305051)) (node (lf 140754200461528) (lf 1130522266477199422) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 10404368998033204142098) (lf 2031736) (lf 108858631077958) (lf 10404368998033204142098)) (node (lf 5570617411) (lf 9371954890327439704108) (lf 5570617411) (lf 5570617411)) (node (lf 15504023779) (lf 8855419056655101018196) (lf 15504023779) (lf 15504023779)) (node (lf 3211529) (lf 7969732104954111623176) (lf 3211529) (lf 3211529))) (node (node (lf 125356406571173) (lf 6862963500321660567580) (lf 125356406571173) (lf 125356406571173)) (node (lf 1062970472298815684) (lf 136351656640566) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 131407546245347) (lf 9150639026026098540640) (lf 131407546245347) (lf 131407546245347)) (node (lf 3473723) (lf 972868784883023884) (lf 3473723) (lf 3473723))) (node (node (lf 130304007577765) (lf 9150566931048665137180) (lf 130304007577765) (lf 130304007577765)) (node (lf 103367511432038939215151174) (lf 9371864826031473524794) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1153054011731607728) (lf 137998776221718) (lf 1153054011731607728) (lf 1153054011731607728)) (node (lf 3441003) (lf 8191210135125922136086) (lf 3441003) (lf 3441003)))) (node (node (node (lf 5435957257) (lf 125355869110316) (lf 91266445033510) (lf 5435957257)) (node (lf 1531963) (lf 100067101294636) (lf 1531963) (lf 1531963)) (node (lf 69825498701911) (lf 136354877866086) (lf 69825498701911) (lf 69825498701911)) (node (lf 14020074998952721350716) (lf 138002668781648) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 103364831715476) (lf 126458065109076) (lf 103364831715476) (lf 103364831715476)) (node (lf 1630279) (lf 9150404814656219037748) (lf 1630279) (lf 1630279)) (node (lf 1099008066820260036) (lf 8855491114249139077204) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3162391) (lf 999873890375516168) (lf 3162391) (lf 3162391))) (node (node (lf 2751782949) (lf 8043600157037493141532) (lf 2751782949) (lf 2751782949)) (node (lf 62128917192721) (lf 8634031089679745056822) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175177963) (lf 9150666050922397696102) (lf 16175177963) (lf 16175177963)) (node (lf 3195211) (lf 114356189265932) (lf 3195211) (lf 3195211))) (node (node (lf 1450033) (lf 7527046293573482151976) (lf 1450033) (lf 1450033)) (node (lf 66526426882133) (lf 9371927876426256826426) (lf 66526426882133) (lf 66526426882133)) (node (lf 2056439) (lf 16845176858) (lf 2056439) (lf 2056439)) (node (lf 3375481) (lf 855771894291628058) (lf 3375481) (lf 3375481)))) (node (node (node (lf 14295670933) (lf 131953475846196) (lf 1071961172301299754) (lf 14295670933)) (node (lf 4094124085) (lf 9371783753541599313964) (lf 4094124085) (lf 4094124085)) (node (lf 123160269373654) (lf 8412679180088710447180) (lf 123160269373654) (lf 123160269373654)) (node (lf 69826975096895) (lf 666607513386516488) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 53328528793629) (lf 136354072559706) (lf 53328528793629) (lf 53328528793629)) (node (lf 14564335753) (lf 8633995059783214399540) (lf 14564335753) (lf 14564335753)) (node (lf 131407143297191) (lf 8486529212276024311894) (lf 131407143297191) (lf 131407143297191)) (node (lf 3211553) (lf 999873890375778312) (lf 3211553) (lf 3211553))) (node (node (lf 57727649128457) (lf 116558702215196) (lf 57727649128457) (lf 57727649128457)) (node (lf 6107586579) (lf 9150593966940080570422) (lf 6107586579) (lf 6107586579)) (node (lf 69826572574823) (lf 137997836435464) (lf 69826572574823) (lf 69826572574823)) (node (lf 3424599) (lf 720657309206052884) (lf 3424599) (lf 3424599))) (node (node (lf 3959857203) (lf 8043618178033072422952) (lf 3959857203) (lf 3959857203)) (node (lf 16711885013) (lf 9372062984415078187066) (lf 16711885013) (lf 16711885013)) (node (lf 2007269) (lf 90168208719908) (lf 2007269) (lf 2007269)) (node (lf 3383707) (lf 972881979022753818) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1409392645) (lf 131951865233436) (lf 8191210140623480274976) (lf 1409392645)) (node (lf 9002857884217955877012) (lf 8265060171711282511912) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 137453853434066) (lf 119861129461846) (lf 137453853434066) (lf 137453853434066)) (node (lf 16577781975) (lf 138004682096682) (lf 16577781975) (lf 16577781975))) (node (node (lf 14563942537) (lf 131953878499386) (lf 8781541996272953114686) (lf 14563942537)) (node (lf 69823216672799) (lf 8412670155297269645356) (lf 69823216672799) (lf 69823216672799)) (node (lf 9445746397716005191888) (lf 9150639015030982262860) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3187075) (lf 891787497707880456) (lf 3187075) (lf 3187075))) (node (node (lf 55528894308389) (lf 136355548954736) (lf 55528894308389) (lf 55528894308389)) (node (lf 59928551710733) (lf 8486340043499488362550) (lf 59928551710733) (lf 59928551710733)) (node (lf 61030211084387) (lf 9371981937213971415130) (lf 61030211084387) (lf 61030211084387)) (node (lf 3375413) (lf 114354578210828) (lf 3375413) (lf 3375413))) (node (node (lf 33538393350187) (lf 8265096193911231774748) (lf 33538393350187) (lf 33538393350187)) (node (lf 9003002017000365523092) (lf 125356808634426) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 62129454063665) (lf 138001460477964) (lf 62129454063665) (lf 62129454063665)) (node (lf 3375461) (lf 720658410730946582) (lf 3375461) (lf 3375461)))) (node (node (node (lf 9887797121271134814221) (lf 131952670539816) (lf 891803990382428198) (lf 9887797121271134814221)) (node (lf 855784546461073558) (lf 8855464068462118993960) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 15101305045) (lf 126458870415456) (lf 15101305045) (lf 15101305045)) (node (lf 1007707) (lf 1130534361105285182) (lf 1007707) (lf 1007707))) (node (node (lf 18143888236557) (lf 119860458373196) (lf 999907975907491910) (lf 18143888236557)) (node (lf 46734412128323) (lf 9150611975841031946284) (lf 46734412128323) (lf 46734412128323)) (node (lf 1876069) (lf 8486511196778003169364) (lf 1876069) (lf 1876069)) (node (lf 3178765) (lf 7010510420318724866056) (lf 3178765) (lf 3178765))) (node (node (lf 10846928735012546469922) (lf 8412490002516081475612) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 7449747535) (lf 8043699250522946633782) (lf 7449747535) (lf 7449747535)) (node (lf 137454927306978) (lf 8855473108646722584676) (lf 137454927306978) (lf 137454927306978)) (node (lf 3277119) (lf 118753161723916) (lf 3277119) (lf 3277119))) (node (node (lf 129754989985965) (lf 8855446047466539712540) (lf 129754989985965) (lf 129754989985965)) (node (lf 122610110881943) (lf 8634031091878768312378) (lf 122610110881943) (lf 122610110881943)) (node (lf 974947) (lf 137999446966298) (lf 974947) (lf 974947)) (node (lf 3309935) (lf 7674728322658879438870) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1543675923) (lf 136350985551916) (lf 999890383721447462) (lf 1543675923)) (node (lf 34638576115755) (lf 8633895976193365557292) (lf 34638576115755) (lf 34638576115755)) (node (lf 69825364451415) (lf 139653681234026) (lf 69825364451415) (lf 69825364451415)) (node (lf 2056381) (lf 1130534363252768862) (lf 2056381) (lf 2056381))) (node (node (lf 120958896808084) (lf 123159664394326) (lf 120958896808084) (lf 120958896808084)) (node (lf 1468229559387799623) (lf 9150422829054728552500) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 1099008066820014244) (lf 9372026969911710318676) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3293463) (lf 7969786148149640167432) (lf 3293463) (lf 3293463))) (node (node (lf 26940786663433) (lf 9150404801462079504412) (lf 26940786663433) (lf 26940786663433)) (node (lf 12396716473473078771728) (lf 8412679167994082541622) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16175177957) (lf 9372026982006338224234) (lf 16175177957) (lf 16175177957)) (node (lf 3457357) (lf 7969669061156398088212) (lf 3457357) (lf 3457357))) (node (node (lf 62125695672337) (lf 7822230227550390878248) (lf 62125695672337) (lf 62125695672337)) (node (lf 123709622509781) (lf 8634103149472806371386) (lf 123709622509781) (lf 123709622509781)) (node (lf 2056419) (lf 1130500274231050272) (lf 2056419) (lf 2056419)) (node (lf 3473785) (lf 972867685371379738) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1252030385236402194) (lf 1490998) (lf 118753161986090) (lf 1252030385236402194)) (node (lf 4094074909) (lf 119858310889516) (lf 4094074909) (lf 4094074909)) (node (lf 139652943790294) (lf 9150566957436944203852) (lf 139652943790294) (lf 139652943790294)) (node (lf 14093884496544902398014) (lf 675614712641273864) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10625756950164884652048) (lf 128657893703776) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 118760544960648) (lf 8043744285419708792884) (lf 118760544960648) (lf 118760544960648)) (node (lf 1071983720075411622) (lf 9150621006130030886998) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3424547) (lf 747678904554258444) (lf 3424547) (lf 3424547))) (node (node (lf 97318121824393) (lf 125354795368476) (lf 97318121824393) (lf 97318121824393)) (node (lf 119861130461395) (lf 9150611981338590085174) (lf 119861130461395) (lf 119861130461395)) (node (lf 110621361578709332299202606) (lf 891787501265010696) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 3359067) (lf 747678908983590932) (lf 3359067) (lf 3359067))) (node (node (lf 12282405043) (lf 8855274917277769089064) (lf 12282405043) (lf 12282405043)) (node (lf 1843417) (lf 123158993305676) (lf 1843417) (lf 1843417)) (node (lf 8121147495) (lf 1130507971215212582) (lf 8121147495) (lf 8121147495)) (node (lf 3506559) (lf 108858631045146) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1122313) (lf 98967321215016) (lf 972865487422292000) (lf 1122313)) (node (lf 3691405335) (lf 8043735271623384268840) (lf 3691405335) (lf 3691405335)) (node (lf 6241869901) (lf 128657222615126) (lf 6241869901) (lf 6241869901)) (node (lf 8121147497) (lf 1130517867491098672) (lf 8121147497) (lf 8121147497))) (node (node (lf 118757994446984) (lf 1736788) (lf 936853183077679166) (lf 118757994446984)) (node (lf 139650796044470) (lf 9371900847131911159852) (lf 139650796044470) (lf 139650796044470)) (node (lf 1859683) (lf 8043744303011894837332) (lf 1859683) (lf 1859683)) (node (lf 3260675) (lf 1071931485487054856) (lf 3260675) (lf 3260675))) (node (node (lf 88255274378863047984037892) (lf 6862945485923151052828) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 100344827939109294114947084) (lf 116560447045686) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 59930564976683) (lf 9150666044325327929434) (lf 59930564976683) (lf 59930564976683)) (node (lf 3424567) (lf 87963749056524) (lf 3424567) (lf 3424567))) (node (node (lf 33538124898317) (lf 8855392004271011168284) (lf 33538124898317) (lf 33538124898317)) (node (lf 48934106587207) (lf 136351925076026) (lf 48934106587207) (lf 48934106587207)) (node (lf 13577312604388730732592) (lf 138003608223756) (lf 13577312604388730732592) (lf 13577312604388730732592)) (node (lf 3506533) (lf 8781397859094644441110) (lf 3506533) (lf 3506533)))) (node (node (node (lf 647215) (lf 100067101294636) (lf 792724800862027814) (lf 647215)) (node (lf 1107989974220062870) (lf 8855491090059883266088) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 14832803997) (lf 139653010145376) (lf 14832803997) (lf 14832803997)) (node (lf 2056411) (lf 138001997692998) (lf 2056411) (lf 2056411))) (node (node (lf 18143888187405) (lf 128656551526476) (lf 118754235842634) (lf 18143888187405)) (node (lf 46734412128261) (lf 9150620983040286703660) (lf 46734412128261) (lf 46734412128261)) (node (lf 55531981545509) (lf 9371954912317672259668) (lf 55531981545509) (lf 55531981545509)) (node (lf 3326221) (lf 7969741112153366380552) (lf 3326221) (lf 3326221))) (node (node (lf 127005875314855) (lf 9150359765465805717532) (lf 127005875314855) (lf 127005875314855)) (node (lf 6375989319) (lf 8855355989767643299894) (lf 6375989319) (lf 6375989319)) (node (lf 7315742797) (lf 9150639028225121796196) (lf 7315742797) (lf 7315742797)) (node (lf 3178821) (lf 104458571202572) (lf 3178821) (lf 3178821))) (node (node (lf 4228259887) (lf 8855473069064303984668) (lf 4228259887) (lf 4228259887)) (node (lf 9076798002144061571270) (lf 8265105217603160948794) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1007699) (lf 138000520839194) (lf 1007699) (lf 1007699)) (node (lf 3457393) (lf 82470352011286) (lf 3457393) (lf 3457393)))) (node (node (node (lf 46731190509587) (lf 112162266251316) (lf 936845484885409834) (lf 46731190509587)) (node (lf 94905178124558541550665770) (lf 7527109346167288709164) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 69825364418591) (lf 8043735291414593568844) (lf 69825364418591) (lf 69825364418591)) (node (lf 2007261) (lf 74768535617544) (lf 2007261) (lf 2007261))) (node (node (lf 4228128799) (lf 131955757547606) (lf 4228128799) (lf 4228128799)) (node (lf 14027382981) (lf 119858847760436) (lf 14027382981) (lf 14027382981)) (node (lf 57731273252903) (lf 8634058128869695373398) (lf 57731273252903) (lf 57731273252903)) (node (lf 3244315) (lf 7969849198544423469064) (lf 3244315) (lf 3244315))) (node (node (lf 57727112241161) (lf 8043618171436002656284) (lf 57727112241161) (lf 57727112241161)) (node (lf 16175079633) (lf 9371909859828724056118) (lf 16175079633) (lf 16175079633)) (node (lf 15906676909) (lf 16845283370) (lf 15906676909) (lf 15906676909)) (node (lf 3244369) (lf 855765297221812244) (lf 3244369) (lf 3244369))) (node (node (lf 132503030833321) (lf 7896026211044618059816) (lf 132503030833321) (lf 132503030833321)) (node (lf 15101272279) (lf 8855473085556978401338) (lf 15101272279) (lf 15101272279)) (node (lf 1859763) (lf 1130517866417356832) (lf 1859763) (lf 1859763)) (node (lf 3375485) (lf 96760244813850) (lf 3375485) (lf 3375485)))) (node (node (node (lf 10256777044239291965458) (lf 119858981978166) (lf 122052770775082) (lf 10256777044239291965458)) (node (lf 12685107357) (lf 128654404042796) (lf 12685107357) (lf 12685107357)) (node (lf 53332690018337) (lf 8855446073854818779212) (lf 53332690018337) (lf 53332690018337)) (node (lf 140203773386943) (lf 7231799291609604079624) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 2617548835) (lf 126459138850916) (lf 2617548835) (lf 2617548835)) (node (lf 58829979639883) (lf 9371927873127721943092) (lf 58829979639883) (lf 58829979639883)) (node (lf 62129454243941) (lf 9150666042126304673878) (lf 62129454243941) (lf 62129454243941)) (node (lf 3260711) (lf 972858889278226444) (lf 3260711) (lf 3260711))) (node (node (lf 92919873962120) (lf 136349911810076) (lf 92919873962120) (lf 92919873962120)) (node (lf 51132995510293) (lf 9371981917422762115126) (lf 51132995510293) (lf 51132995510293)) (node (lf 140203907735783) (lf 972852294557827080) (lf 140203907735783) (lf 140203907735783)) (node (lf 3490139) (lf 891794097059708948) (lf 3490139) (lf 3490139))) (node (node (lf 3557187621) (lf 116559507521576) (lf 3557187621) (lf 3557187621)) (node (lf 52233044189259) (lf 131955086458956) (lf 52233044189259) (lf 52233044189259)) (node (lf 8523800663) (lf 1130525563401519142) (lf 8523800663) (lf 8523800663)) (node (lf 98966515908636) (lf 972891874627551258) (lf 98966515908636) (lf 98966515908636)))))) (node (node (node (node (node (lf 548869) (lf 116558702215196) (lf 122052770775066) (lf 548869)) (node (lf 33538661720085) (lf 126455112319016) (lf 33538661720085) (lf 33538661720085)) (node (lf 104576584825608357357961290) (lf 123159530176596) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 17114800375) (lf 138001863180330) (lf 17114800375) (lf 17114800375))) (node (node (lf 14563860629) (lf 1523770) (lf 96764003172400) (lf 14563860629)) (node (lf 1564735) (lf 8043699245025388494892) (lf 1564735) (lf 1564735)) (node (lf 12986944727638820388896) (lf 9150611993433217990732) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 17249067249) (lf 8191029983444245594120) (lf 17249067249) (lf 17249067249))) (node (node (lf 3422904355) (lf 128658296356966) (lf 3422904355) (lf 3422904355)) (node (lf 12175328519692063694914) (lf 9150639001836842729524) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 66527500754985) (lf 8634085152666482901082) (lf 66527500754985) (lf 66527500754985)) (node (lf 3309867) (lf 936831191234035724) (lf 3309867) (lf 3309867))) (node (node (lf 58827831894059) (lf 8412634117704157593628) (lf 58827831894059) (lf 58827831894059)) (node (lf 102762974726248130400518164) (lf 9372026953419035902006) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 139654084813034) (lf 16844537868) (lf 139654084813034) (lf 139654084813034)) (node (lf 3293535) (lf 720658405899059222) (lf 3293535) (lf 3293535)))) (node (node (node (lf 145138219352073) (lf 116559507521576) (lf 972867685371428900) (lf 145138219352073)) (node (lf 7986405415) (lf 9150548923247225389096) (lf 7986405415) (lf 7986405415)) (node (lf 6241820749) (lf 125358956118106) (lf 6241820749) (lf 6241820749)) (node (lf 140754200477940) (lf 1130512370872401982) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 50031738724379) (lf 1884262) (lf 1071961172301643838) (lf 50031738724379)) (node (lf 5033730115) (lf 8855419034664868462636) (lf 5033730115) (lf 5033730115)) (node (lf 6913024035) (lf 9150548947436481200212) (lf 6913024035) (lf 6913024035)) (node (lf 3514795) (lf 6125057697579801018376) (lf 3514795) (lf 3514795))) (node (node (lf 98967590600869) (lf 8264898035527627112476) (lf 98967590600869) (lf 98967590600869)) (node (lf 129756332400836) (lf 126456051843126) (lf 129756332400836) (lf 129756332400836)) (node (lf 109412288176133265261609002) (lf 9371972933313251541088) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3359035) (lf 972867685371379724) (lf 3359035) (lf 3359035))) (node (node (lf 90673421238057828838834188) (lf 9150548916650155622428) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 65427317907527) (lf 8486421110491804434490) (lf 65427317907527) (lf 65427317907527)) (node (lf 1153054011731837104) (lf 1130494776001740822) (lf 1153054011731837104) (lf 1153054011731837104)) (node (lf 3228009) (lf 792716004769005590) (lf 3228009) (lf 3228009)))) (node (node (node (lf 5435957261) (lf 117659287601196) (lf 8781505954281794551846) (lf 5435957261)) (node (lf 8120606761) (lf 98967589650476) (lf 8120606761) (lf 8120606761)) (node (lf 69825498701915) (lf 139653278580836) (lf 69825498701915) (lf 69825498701915)) (node (lf 893021) (lf 16845176906) (lf 893021) (lf 893021))) (node (node (lf 85837127663781805736230924) (lf 119860995244116) (lf 8781650096957661364312) (lf 85837127663781805736230924)) (node (lf 15369674949) (lf 9372062976718496792620) (lf 15369674949) (lf 15369674949)) (node (lf 107598678076773038304034852) (lf 8855473099850629562452) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3293455) (lf 891787497708011528) (lf 3293455) (lf 3293455))) (node (node (lf 15436529831) (lf 100066027552796) (lf 15436529831) (lf 15436529831)) (node (lf 62128917192783) (lf 8265096208204882935862) (lf 62128917192783) (lf 62128917192783)) (node (lf 7315693645) (lf 8855491124144743727206) (lf 7315693645) (lf 7315693645)) (node (lf 3260743) (lf 108858631045132) (lf 3260743) (lf 3260743))) (node (node (lf 4228243495) (lf 9372062967922403770396) (lf 4228243495) (lf 4228243495)) (node (lf 9076798001593970114710) (lf 8634058113476532584506) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056437) (lf 118755108257818) (lf 2056437) (lf 2056437)) (node (lf 3473779) (lf 1071939182069088278) (lf 3473779) (lf 3473779)))) (node (node (node (lf 10182836931262867980292) (lf 125356405981236) (lf 972881979022753834) (lf 10182836931262867980292)) (node (lf 137451571470514) (lf 8633913990591875072044) (lf 137451571470514) (lf 137451571470514)) (node (lf 140202833862875) (lf 8855392030659290234956) (lf 140202833862875) (lf 140202833862875)) (node (lf 2089087) (lf 74771756843016) (lf 2089087) (lf 2089087))) (node (node (lf 6375596055) (lf 126458467762266) (lf 6375596055) (lf 6375596055)) (node (lf 14564335813) (lf 131953475846196) (lf 14564335813) (lf 14564335813)) (node (lf 131407143526567) (lf 8486511197877514797142) (lf 131407143526567) (lf 131407143526567)) (node (lf 3490077) (lf 8191246156226359771144) (lf 3490077) (lf 3490077))) (node (node (lf 57727112224777) (lf 9150422815860589019164) (lf 57727112224777) (lf 57727112224777)) (node (lf 5704933395) (lf 9371927874227233570870) (lf 5704933395) (lf 5704933395)) (node (lf 69826572574827) (lf 137997836304392) (lf 69826572574827) (lf 69826572574827)) (node (lf 3490133) (lf 6125039689778361270292) (lf 3490133) (lf 3490133))) (node (node (lf 131953275011240) (lf 102265856147496) (lf 131953275011240) (lf 131953275011240)) (node (lf 16711885015) (lf 9371999934020294885434) (lf 16711885015) (lf 16711885015)) (node (lf 958549) (lf 1130507971080994852) (lf 958549) (lf 958549)) (node (lf 3506557) (lf 96764002959386) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1161964990027153412) (lf 125354795368476) (lf 792721502327144480) (lf 1161964990027153412)) (node (lf 1098981675319574692) (lf 139649252048936) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1126021967399051474) (lf 131955623329876) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 17114783975) (lf 138003205521450) (lf 17114783975) (lf 17114783975))) (node (node (lf 10805747849) (lf 125356808634426) (lf 7969885257028256448574) (lf 10805747849)) (node (lf 69823216705583) (lf 8855355984270085161004) (lf 69823216705583) (lf 69823216705583)) (node (lf 123710025113761) (lf 9150621000632472748108) (lf 123710025113761) (lf 123710025113761)) (node (lf 17248952545) (lf 747672307484540936) (lf 17248952545) (lf 17248952545))) (node (node (lf 29140078338083) (lf 131957099724906) (lf 29140078338083) (lf 29140078338083)) (node (lf 59928820162635) (lf 8043618185729653817398) (lf 59928820162635) (lf 59928820162635)) (node (lf 66528037642281) (lf 8634112174264247173210) (lf 66528037642281) (lf 66528037642281)) (node (lf 3244337) (lf 2818785292) (lf 3244337) (lf 3244337))) (node (node (lf 10994736881380318601250) (lf 9150503880653881835548) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 9003002018649834406084) (lf 117660227125306) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 62129856913489) (lf 16844668940) (lf 62129856913489) (lf 62129856913489)) (node (lf 3440993) (lf 82470351618070) (lf 3440993) (lf 3440993)))) (node (node (node (lf 9887652997286160605188) (lf 125355600674856) (lf 7969849213937586257956) (lf 9887652997286160605188)) (node (lf 100617327796375) (lf 9150593959243499175976) (lf 100617327796375) (lf 100617327796375)) (node (lf 14832853205) (lf 136354072559706) (lf 14832853205) (lf 14832853205)) (node (lf 2056315) (lf 1130525565012131902) (lf 2056315) (lf 2056315))) (node (node (lf 10404369013426501148690) (lf 2080894) (lf 1071965570347909190) (lf 10404369013426501148690)) (node (lf 5570650179) (lf 8486529189186280128556) (lf 5570650179) (lf 5570650179)) (node (lf 15772459235) (lf 9150566961834990714964) (lf 15772459235) (lf 15772459235)) (node (lf 3227913) (lf 738665112659066888) (lf 3227913) (lf 3227913))) (node (node (lf 1368103) (lf 94568469331996) (lf 1368103) (lf 1368103)) (node (lf 5436465227) (lf 139650191573046) (lf 5436465227) (lf 5436465227)) (node (lf 1126030764565946594) (lf 9371999954911015813216) (lf 1126030764565946594) (lf 1126030764565946594)) (node (lf 3506491) (lf 96760244813836) (lf 3506491) (lf 3506491))) (node (node (lf 103365905588388) (lf 8412724189696705167388) (lf 103365905588388) (lf 103365905588388)) (node (lf 103367511432038939215151126) (lf 7896161328929044070458) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1153054011597390000) (lf 1130517865746268182) (lf 1153054011597390000) (lf 1153054011597390000)) (node (lf 3457387) (lf 855766399552307222) (lf 3457387) (lf 3457387)))) (node (node (node (lf 3288604689) (lf 126455380754476) (lf 1071947978161864742) (lf 3288604689)) (node (lf 34638710399019) (lf 7527091331768779194412) (lf 34638710399019) (lf 34638710399019)) (node (lf 53332690001951) (lf 139653412798566) (lf 53332690001951) (lf 53332690001951)) (node (lf 2105595) (lf 1130534362313244752) (lf 2105595) (lf 2105595))) (node (node (lf 120957017759892) (lf 128657088397396) (lf 120957017759892) (lf 120957017759892)) (node (lf 56630687883331) (lf 102266661453876) (lf 56630687883331) (lf 56630687883331)) (node (lf 1099008066820260004) (lf 9150639019429028773972) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3211543) (lf 1071931485487185928) (lf 3211543) (lf 3211543))) (node (node (lf 22542605918217) (lf 8264961085922410414108) (lf 22542605918217) (lf 22542605918217)) (node (lf 12396644407632502292496) (lf 9150539923744552026166) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 15906726117) (lf 9372026979807314968678) (lf 15906726117) (lf 15906726117)) (node (lf 3244363) (lf 118754235842572) (lf 3244363) (lf 3244363))) (node (node (lf 62125695688749) (lf 8633850937998068514856) (lf 62125695688749) (lf 62125695688749)) (node (lf 66526963769431) (lf 9150593969139103825978) (lf 66526963769431) (lf 66526963769431)) (node (lf 2023651) (lf 138004682096666) (lf 2023651) (lf 2023651)) (node (lf 3408249) (lf 87965896540186) (lf 3408249) (lf 3408249)))) (node (node (node (lf 117110136348821) (lf 136351522422836) (lf 107759119401002) (lf 117110136348821)) (node (lf 4094124077) (lf 112161729380396) (lf 4094124077) (lf 4094124077)) (node (lf 1144037465621479638) (lf 9150548943038434689100) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 69826438225983) (lf 5903624711100845686792) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 53328528777233) (lf 139652607492186) (lf 53328528777233) (lf 53328528777233)) (node (lf 118761216065732) (lf 7896161325630509187124) (lf 118761216065732) (lf 118761216065732)) (node (lf 135805189808295) (lf 8855464093750886432854) (lf 135805189808295) (lf 135805189808295)) (node (lf 3244321) (lf 8191327221019652587528) (lf 3244321) (lf 3244321))) (node (node (lf 7046766601) (lf 117658213859356) (lf 7046766601) (lf 7046766601)) (node (lf 14430150867) (lf 8486529194683838267446) (lf 14430150867) (lf 14430150867)) (node (lf 69826572574767) (lf 1130500272620437512) (lf 69826572574767) (lf 69826572574767)) (node (lf 3490135) (lf 7969714097152671875092) (lf 3490135) (lf 3490135))) (node (node (lf 3557187603) (lf 8264979106917989695528) (lf 3557187603) (lf 3557187603)) (node (lf 1777877) (lf 116561923440716) (lf 1777877) (lf 1777877)) (node (lf 2007253) (lf 137999849701414) (lf 2007253) (lf 2007253)) (node (lf 3408255) (lf 999903577189629978) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 2483134469) (lf 136349911810076) (lf 891800694129475616) (lf 2483134469)) (node (lf 1098981675319459988) (lf 8855355982071061905448) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1810525) (lf 123159664394326) (lf 1810525) (lf 1810525)) (node (lf 16577781943) (lf 1130507971886301232) (lf 16577781943) (lf 16577781943))) (node (node (lf 87970997764232) (lf 136351925076026) (lf 972881979022852158) (lf 87970997764232)) (node (lf 11732412989545260630046) (lf 8634031084182186917932) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 9445746397716005191840) (lf 9150666036628746534988) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3195139) (lf 74771756957704) (lf 3195139) (lf 3195139))) (node (node (lf 55528088969221) (lf 139654083887216) (lf 55528088969221) (lf 55528088969221)) (node (lf 59928820162629) (lf 8855274924974350483510) (lf 59928820162629) (lf 59928820162629)) (node (lf 61030211084363) (lf 8855491117547673960538) (lf 61030211084363) (lf 61030211084363)) (node (lf 3424565) (lf 118753161592844) (lf 3424565) (lf 3424565))) (node (node (lf 26941055131661) (lf 8412670146501176623132) (lf 26941055131661) (lf 26941055131661)) (node (lf 9003002018649834291348) (lf 126456320278586) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 13577312605488510992464) (lf 138001997414412) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3391845) (lf 7969741119849947774998) (lf 3391845) (lf 3391845)))) (node (node (node (lf 385041) (lf 136350717116456) (lf 91264431505446) (lf 385041)) (node (lf 1107989974220161190) (lf 9150611973642008690728) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 15101305037) (lf 128657893703776) (lf 15101305037) (lf 15101305037)) (node (lf 1007675) (lf 138001997447238) (lf 1007675) (lf 1007675))) (node (node (lf 33537319477275) (lf 123158993305676) (lf 8781650087062056714310) (lf 33537319477275)) (node (lf 55530505150531) (lf 9371972904725949218860) (lf 55530505150531) (lf 55530505150531)) (node (lf 59930430972003) (lf 8634085149367948017748) (lf 59930430972003) (lf 59930430972003)) (node (lf 3195149) (lf 7305658325498614562824) (lf 3195149) (lf 3195149))) (node (node (lf 10847144907794660253730) (lf 8486276978811053899804) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 5302214727) (lf 8412634131997808754742) (lf 5302214727) (lf 5302214727)) (node (lf 1941613) (lf 9150621013826612281444) (lf 1941613) (lf 1941613)) (node (lf 3309887) (lf 6979665932) (lf 3309887) (lf 3309887))) (node (node (lf 129754989961380) (lf 9150593952646429409308) (lf 129754989961380) (lf 129754989961380)) (node (lf 122609976631495) (lf 9150539925943575281722) (lf 122609976631495) (lf 122609976631495)) (node (lf 974931) (lf 137999715434522) (lf 974931) (lf 974931)) (node (lf 3375473) (lf 882787997316579350) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1812111379) (lf 100067638165556) (lf 8781650069469870669862) (lf 1812111379)) (node (lf 34638576115739) (lf 9150404810258172526636) (lf 34638576115739) (lf 34638576115739)) (node (lf 69825364451407) (lf 136355548954736) (lf 69825364451407) (lf 69825364451407)) (node (lf 2105581) (lf 138004682096744) (lf 2105581) (lf 2105581))) (node (node (lf 990895282853224596) (lf 125358687682646) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 12027736550504854511682) (lf 112162266251316) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1892455) (lf 9372062998708729348180) (lf 1892455) (lf 1892455)) (node (lf 3326231) (lf 792708308187611144) (lf 3326231) (lf 3326231))) (node (node (lf 57727649128487) (lf 102265050841116) (lf 57727649128487) (lf 57727649128487)) (node (lf 15101206733) (lf 8486466144289054965814) (lf 15101206733) (lf 15101206733)) (node (lf 16175177933) (lf 9372063010803357253738) (lf 16175177933) (lf 16175177933)) (node (lf 3490125) (lf 675621314945531924) (lf 3490125) (lf 3490125))) (node (node (lf 11215841098488869093392) (lf 6863008542915004121128) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14564384981) (lf 9150611983537613340730) (lf 14564384981) (lf 14564384981)) (node (lf 2056403) (lf 1130507970812559392) (lf 2056403) (lf 2056403)) (node (lf 3506553) (lf 855775192826560538) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1252047977422446610) (lf 112162400469046) (lf 114356189265962) (lf 1252047977422446610)) (node (lf 4094009373) (lf 123156845821996) (lf 4094009373) (lf 4094009373)) (node (lf 1843297) (lf 9371927886321861476428) (lf 1843297) (lf 1843297)) (node (lf 14093884496544365527102) (lf 6124994647185017716744) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1297089471455674384) (lf 131956428636256) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 118761216065672) (lf 9150548929844295155764) (lf 118761216065672) (lf 118761216065672)) (node (lf 1108012517094375590) (lf 9371981935014948159574) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3227941) (lf 81366679191564) (lf 3227941) (lf 3227941))) (node (node (lf 97318121808009) (lf 126454307012636) (lf 97318121808009) (lf 97318121808009)) (node (lf 1744981) (lf 8634112154473037873206) (lf 1744981) (lf 1744981)) (node (lf 110621361574202983892762670) (lf 1130512367248523272) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 3391835) (lf 792714903244111892) (lf 3391835) (lf 3391835))) (node (node (lf 12550840499) (lf 9150422822457658785832) (lf 12550840499) (lf 12550840499)) (node (lf 16711950553) (lf 125358016593996) (lf 16711950553) (lf 16711950553)) (node (lf 8121147479) (lf 1130512369261789222) (lf 8121147479) (lf 8121147479)) (node (lf 3539327) (lf 114354578604058) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 1188972292932182020) (lf 100066832859176) (lf 1071944679627227168) (lf 1188972292932182020)) (node (lf 4228309031) (lf 8265096200508301541416) (lf 4228309031) (lf 4228309031)) (node (lf 6241869853) (lf 131955757547606) (lf 6241869853) (lf 6241869853)) (node (lf 8121147481) (lf 1130525564072607792) (lf 8121147481) (lf 8121147481))) (node (node (lf 118757994430600) (lf 1753174) (lf 8191327250706466537534) (lf 118757994430600)) (node (lf 17047216314) (lf 8043744281021662281772) (lf 17047216314) (lf 17047216314)) (node (lf 6913040483) (lf 8265105231896812109908) (lf 6913040483) (lf 6913040483)) (node (lf 3318163) (lf 6125039683181291503624) (lf 3318163) (lf 3318163))) (node (node (lf 99517413531813) (lf 92369446043676) (lf 99517413531813) (lf 99517413531813)) (node (lf 100344827939107644646129676) (lf 117659958689846) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 61030076801099) (lf 9372026973210245202010) (lf 61030076801099) (lf 61030076801099)) (node (lf 3178809) (lf 855771894291628044) (lf 3178809) (lf 3178809))) (node (node (lf 33538393350181) (lf 9150539909450900865052) (lf 33538393350181) (lf 33538393350181)) (node (lf 52232775721031) (lf 139650460008506) (lf 52232775721031) (lf 52232775721031)) (node (lf 141303419363537) (lf 8255242252) (lf 141303419363537) (lf 141303419363537)) (node (lf 3359079) (lf 82468338483222) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1216014783430770704) (lf 102266124582956) (lf 7305766428382346068006) (lf 1216014783430770704)) (node (lf 9076653868811560468630) (lf 9150638995239772962856) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832738461) (lf 126459138850916) (lf 14832738461) (lf 14832738461)) (node (lf 2056379) (lf 1130534361642156102) (lf 2056379) (lf 2056379))) (node (node (lf 33537319477269) (lf 131955086458956) (lf 1071978764487606346) (lf 33537319477269)) (node (lf 11953868503918561476612) (lf 9371981911925203976236) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 59930430971973) (lf 8634103163766457532500) (lf 59930430971973) (lf 59930430971973)) (node (lf 3162383) (lf 8191102041038283653128) (lf 3162383) (lf 3162383))) (node (node (lf 12215189671) (lf 6862999529118679597084) (lf 12215189671) (lf 12215189671)) (node (lf 7449731143) (lf 9150503894947532996662) (lf 7449731143) (lf 7449731143)) (node (lf 7315742765) (lf 9371999957110039068772) (lf 7315742765) (lf 7315742765)) (node (lf 3195205) (lf 972881979022753804) (lf 3195205) (lf 3195205))) (node (node (lf 7449485359) (lf 9150620974244193681436) (lf 7449485359) (lf 7449485359)) (node (lf 8191327264458147414166) (lf 9150548933142830039098) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 811091) (lf 138001460477978) (lf 811091) (lf 811091)) (node (lf 3482023) (lf 936831192845123606) (lf 3482023) (lf 3482023)))) (node (node (node (lf 46732801122323) (lf 116560312827956) (lf 972874282441244714) (lf 46732801122323)) (node (lf 94905178124558541550665754) (lf 7822257251347178405932) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 105784551419033653416149022) (lf 8265096220299510841420) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 1941725) (lf 720650709317550088) (lf 1941725) (lf 1941725))) (node (node (lf 2080595991) (lf 136353804124246) (lf 2080595991) (lf 2080595991)) (node (lf 14564253893) (lf 123157382692916) (lf 14564253893) (lf 14564253893)) (node (lf 61029808136231) (lf 8855419057754612645974) (lf 61029808136231) (lf 61029808136231)) (node (lf 3277083) (lf 8781505937789120135176) (lf 3277083) (lf 3277083))) (node (node (lf 3288670245) (lf 8412553052910864777244) (lf 3288670245) (lf 3288670245)) (node (lf 131956429430988) (lf 8265123229802647207990) (lf 131956429430988) (lf 131956429430988)) (node (lf 15906480301) (lf 138001460928574) (lf 15906480301) (lf 15906480301)) (node (lf 3342673) (lf 81368826724372) (lf 3342673) (lf 3342673))) (node (node (lf 11879678120) (lf 8264961092519480180776) (lf 11879678120) (lf 11879678120)) (node (lf 136904298930391) (lf 9150620990736868098106) (lf 136904298930391) (lf 136904298930391)) (node (lf 1728691) (lf 1130525562998865952) (lf 1728691) (lf 1728691)) (node (lf 3391869) (lf 104457765732378) (lf 3391869) (lf 3391869)))) (node (node (node (lf 14429905047) (lf 125356540198966) (lf 7969849220534656024624) (lf 14429905047)) (node (lf 12685058221) (lf 131952938975276) (lf 12685058221) (lf 12685058221)) (node (lf 53332689952801) (lf 9150593979034708475980) (lf 53332689952801) (lf 53332689952801)) (node (lf 9445881521099734106334) (lf 7305586267904576503816) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 2885984291) (lf 128658162139236) (lf 2885984291) (lf 2885984291)) (node (lf 58829979607107) (lf 8634103146174271488052) (lf 58829979607107) (lf 58829979607107)) (node (lf 66527500755045) (lf 9372026971011221946454) (lf 66527500755045) (lf 66527500755045)) (node (lf 3309863) (lf 1071938082556772364) (lf 3309863) (lf 3309863))) (node (node (lf 96768366002312) (lf 139648446742556) (lf 96768366002312) (lf 96768366002312)) (node (lf 102762974726248130400632900) (lf 8855491097756464660534) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 140203773485287) (lf 1130525561388253192) (lf 140203773485287) (lf 140203773485287)) (node (lf 3539291) (lf 81370840383508) (lf 3539291) (lf 3539291))) (node (node (lf 3557187605) (lf 117659019165736) (lf 3557187605) (lf 3557187605)) (node (lf 51133398212635) (lf 136353133035596) (lf 51133398212635) (lf 51133398212635)) (node (lf 8523800631) (lf 137999850209318) (lf 8523800631) (lf 8523800631)) (node (lf 100066027552796) (lf 114356189265946) (lf 100066027552796) (lf 100066027552796)))))) (node (node (node (node (node (lf 286739) (lf 117658213859356) (lf 130849266532378) (lf 286739)) (node (lf 93091568025196665124454420) (lf 128654135607336) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 104576584825608357357961242) (lf 125358553464916) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16712130791) (lf 138001997414442) (lf 16712130791) (lf 16712130791))) (node (node (lf 10805764233) (lf 112162668904506) (lf 936845486496284720) (lf 10805764233)) (node (lf 34638576148527) (lf 8265060173910305767468) (lf 34638576148527) (lf 34638576148527)) (node (lf 123710025212113) (lf 9371972922318135263308) (lf 123710025212113) (lf 123710025212113)) (node (lf 17249067233) (lf 8781325793804024987656) (lf 17249067233) (lf 17249067233))) (node (node (lf 6644129827) (lf 131956831289446) (lf 6644129827) (lf 6644129827)) (node (lf 1679437) (lf 102266795671606) (lf 1679437) (lf 1679437)) (node (lf 66528037642341) (lf 9150593986731289870426) (lf 66528037642341) (lf 66528037642341)) (node (lf 3375405) (lf 972859988789870604) (lf 3375405) (lf 3375405))) (node (node (lf 10994520702001000833058) (lf 8486421093999130017820) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 119311307530389) (lf 9372062982216054931510) (lf 119311307530389) (lf 119311307530389)) (node (lf 139654084813030) (lf 137999446966284) (lf 139654084813030) (lf 139654084813030)) (node (lf 3318163) (lf 855766396733440022) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1384585) (lf 117659019165736) (lf 90166933143588) (lf 1384585)) (node (lf 34638307581975) (lf 9371909852132142661672) (lf 34638307581975) (lf 34638307581975)) (node (lf 6241820701) (lf 126458467762266) (lf 6241820701) (lf 6241820701)) (node (lf 1153058410315284696) (lf 138001460576318) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 50031738740763) (lf 1917034) (lf 107759119450180) (lf 50031738740763)) (node (lf 5570601027) (lf 8634085127377715462188) (lf 5570601027) (lf 5570601027)) (node (lf 7181459523) (lf 8265123246295321624660) (lf 7181459523) (lf 7181459523)) (node (lf 3383707) (lf 738665108498317320) (lf 3383707) (lf 3383707))) (node (node (lf 125355869667493) (lf 9150341751067296202780) (lf 125355869667493) (lf 125355869667493)) (node (lf 129757137731789) (lf 128655075131446) (lf 129757137731789) (lf 129757137731789)) (node (lf 109412288176133265261412394) (lf 9150621011627589025888) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3391803) (lf 90166933094412) (lf 3391803) (lf 3391803))) (node (node (lf 90673421238059478307602444) (lf 8265123215508996046876) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 52232641372183) (lf 8633995063081749282874) (lf 52232641372183) (lf 52232641372183)) (node (lf 1085498367919390896) (lf 137998775959574) (lf 1085498367919390896) (lf 1085498367919390896)) (node (lf 3359083) (lf 7305766419586253045782) (lf 3359083) (lf 3359083)))) (node (node (node (lf 2214731785) (lf 119858310889516) (lf 891803990651093030) (lf 2214731785)) (node (lf 171527438237736) (lf 7527082324569524437036) (lf 171527438237736) (lf 171527438237736)) (node (lf 53332690034719) (lf 128658296356966) (lf 53332690034719) (lf 53332690034719)) (node (lf 892989) (lf 138004682096714) (lf 892989) (lf 892989))) (node (node (lf 103914654638229) (lf 123159530176596) (lf 1071975465952804952) (lf 103914654638229)) (node (lf 125908377247941) (lf 100067638165556) (lf 125908377247941) (lf 125908377247941)) (node (lf 125909316706469) (lf 9150621005030519259220) (lf 125909316706469) (lf 125909316706469)) (node (lf 3326223) (lf 74771757088776) (lf 3326223) (lf 3326223))) (node (node (lf 1384489) (lf 7527091322972686172188) (lf 1384489) (lf 1384489)) (node (lf 62128917192781) (lf 8412670160794827784246) (lf 62128917192781) (lf 62128917192781)) (node (lf 7315693613) (lf 9150639029324633423974) (lf 7315693613) (lf 7315693613)) (node (lf 3293511) (lf 118753161986060) (lf 3293511) (lf 3293511))) (node (node (lf 7449468967) (lf 6862963506918730334248) (lf 7449468967) (lf 7449468967)) (node (lf 1777753) (lf 8855419042361449857082) (lf 1777753) (lf 1777753)) (node (lf 2007251) (lf 118755510911002) (lf 2007251) (lf 2007251)) (node (lf 3506547) (lf 747685501624123418) (lf 3506547) (lf 3506547)))) (node (node (node (lf 12147990677) (lf 126455917625396) (lf 999903577189629994) (lf 12147990677)) (node (lf 137451705688242) (lf 8855274919476792344620) (lf 137451705688242) (lf 137451705688242)) (node (lf 140202833862871) (lf 9150539935839179931724) (lf 140202833862871) (lf 140202833862871)) (node (lf 69826975227999) (lf 972852292208394248) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 6375858207) (lf 128657491050586) (lf 6375858207) (lf 6375858207)) (node (lf 14027366537) (lf 136351522422836) (lf 14027366537) (lf 14027366537)) (node (lf 127008828350631) (lf 8855446079352376918102) (lf 127008828350631) (lf 127008828350631)) (node (lf 3522845) (lf 8781541966586139164680) (lf 3522845) (lf 3522845))) (node (node (lf 3288670217) (lf 9371783744745506291740) (lf 3288670217) (lf 3288670217)) (node (lf 6107619411) (lf 8486511180285328752694) (lf 6107619411) (lf 6107619411)) (node (lf 62129856929871) (lf 1130491476527284232) (lf 62129856929871) (lf 62129856929871)) (node (lf 3539285) (lf 720657307058569236) (lf 3539285) (lf 3539285))) (node (node (lf 1466419) (lf 7822257249148155150376) (lf 1466419) (lf 1466419)) (node (lf 15101272277) (lf 9150666026733141884986) (lf 15101272277) (lf 15101272277)) (node (lf 958517) (lf 137999715745828) (lf 958517) (lf 958517)) (node (lf 3539325) (lf 891817184522125338) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 872488965) (lf 126454307012636) (lf 855771895097180192) (lf 872488965)) (node (lf 1098981675319574676) (lf 7822338313941447966760) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 137453853442267) (lf 136353669906516) (lf 137453853442267) (lf 137453853442267)) (node (lf 17114783959) (lf 138003608223786) (lf 17114783959) (lf 17114783959))) (node (node (lf 14563942549) (lf 126456320278586) (lf 8191246185913173721150) (lf 14563942549)) (node (lf 69823216705567) (lf 9150503889449974857772) (lf 69823216705567) (lf 69823216705567)) (node (lf 123709890896033) (lf 9371981929517390020684) (lf 123709890896033) (lf 123709890896033)) (node (lf 1157564758855909600) (lf 74769609474056) (lf 1157564758855909600) (lf 1157564758855909600))) (node (node (lf 55528357404707) (lf 136355146301546) (lf 55528357404707) (lf 55528357404707)) (node (lf 44535388921869) (lf 8264979114614571089974) (lf 44535388921869) (lf 44535388921869)) (node (lf 13282196222757368004648) (lf 8855473103149164445786) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3260721) (lf 104457765601292) (lf 3260721) (lf 3260721))) (node (node (lf 1417261) (lf 9371864809538799108124) (lf 1417261) (lf 1417261)) (node (lf 9003002018649834406036) (lf 119859250413626) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 62129856913457) (lf 138000520839180) (lf 62129856913457) (lf 62129856913457)) (node (lf 3490145) (lf 7010483406417541988374) (lf 3490145) (lf 3490145)))) (node (node (node (lf 9887797112474236461060) (lf 126455112319016) (lf 8781505953182282924068) (lf 9887797112474236461060)) (node (lf 105015642742935) (lf 9371954888128416448552) (lf 105015642742935) (lf 105015642742935)) (node (lf 14832853197) (lf 139652607492186) (lf 14832853197) (lf 14832853197)) (node (lf 1040507) (lf 138001460822078) (lf 1040507) (lf 1040507))) (node (node (lf 1286173) (lf 116561923440716) (lf 936857581124190278) (lf 1286173)) (node (lf 6644392003) (lf 8634103141776224976940) (lf 6644392003) (lf 6644392003)) (node (lf 15772475619) (lf 9371927890719907987540) (lf 15772475619) (lf 15772475619)) (node (lf 3260681) (lf 747672307753074696) (lf 3260681) (lf 3260681))) (node (node (lf 56627600613411) (lf 7527046286976412385308) (lf 56627600613411) (lf 56627600613411)) (node (lf 5436465223) (lf 7822338321638029361206) (lf 5436465223) (lf 5436465223)) (node (lf 137454927315179) (lf 9150666047623862812768) (lf 137454927315179) (lf 137454927315179)) (node (lf 3522875) (lf 104457765732364) (lf 3522875) (lf 3522875))) (node (node (lf 1062952877965025444) (lf 8486511165991677591580) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 103367511405016791359471638) (lf 8043735281518988918842) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 974965) (lf 1130525562327777302) (lf 974965) (lf 974965)) (node (lf 3244399) (lf 8781505945485701529622) (lf 3244399) (lf 3244399)))) (node (node (node (lf 5436088337) (lf 128654404042796) (lf 7969930279830390702118) (lf 5436088337)) (node (lf 34638710399003) (lf 7822239236948668891180) (lf 34638710399003) (lf 34638710399003)) (node (lf 69825498701903) (lf 131957099724906) (lf 69825498701903) (lf 69825498701903)) (node (lf 2056429) (lf 118755511042136) (lf 2056429) (lf 2056429))) (node (node (lf 990895282853224596) (lf 131955623329876) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 1468220762757849154) (lf 8043618184630142189620) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 1099004218327990436) (lf 9371999948313946046548) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3227927) (lf 7010555456314998652936) (lf 3227927) (lf 3227927))) (node (node (lf 57727112241189) (lf 8412535038512355262492) (lf 57727112241189) (lf 57727112241189)) (node (lf 12396716465226540220432) (lf 9371900852629469298742) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 15906726093) (lf 9372063008604333998182) (lf 15906726093) (lf 15906726093)) (node (lf 3342667) (lf 130849266532364) (lf 3342667) (lf 3342667))) (node (node (lf 62125695688745) (lf 8855211866882985787432) (lf 62125695688745) (lf 62125695688745)) (node (lf 66526963769429) (lf 9371954898024021098554) (lf 66526963769429) (lf 66526963769429)) (node (lf 2023635) (lf 1130494776672829472) (lf 2023635) (lf 2023635)) (node (lf 3424633) (lf 972865486348091418) (lf 3424633) (lf 3424633)))) (node (node (node (lf 116560313417877) (lf 139650057355316) (lf 108858631045162) (lf 116560313417877)) (node (lf 4094124061) (lf 116559775957036) (lf 4094124061) (lf 4094124061)) (node (lf 139653010940122) (lf 8265123241897275113548) (lf 139653010940122) (lf 139653010940122)) (node (lf 14093884496544902529118) (lf 6124985639985762959368) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1297054836638056464) (lf 125359358771296) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 972891882010476680) (lf 8043735278220454035508) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 1108016365720846534) (lf 9150611998930776129622) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3277089) (lf 972852293282758664) (lf 3277089) (lf 3277089))) (node (node (lf 97318121824421) (lf 119857237147676) (lf 97318121824421) (lf 97318121824421)) (node (lf 14698586323) (lf 8634103147273783115830) (lf 14698586323) (lf 14698586323)) (node (lf 69826438324327) (lf 1130507969201946632) (lf 69826438324327) (lf 69826438324327)) (node (lf 3178841) (lf 720657311219318804) (lf 3178841) (lf 3178841))) (node (node (lf 3959873587) (lf 8412553059507934543912) (lf 3959873587) (lf 3959873587)) (node (lf 16711885013) (lf 117661435084876) (lf 16711885013) (lf 16711885013)) (node (lf 2007221) (lf 792724801734443046) (lf 2007221) (lf 2007221)) (node (lf 3441023) (lf 1071961172301299738) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 4630618117) (lf 139648446742556) (lf 87967910150176) (lf 4630618117)) (node (lf 1499191) (lf 9150503887250951602216) (lf 1499191) (lf 1499191)) (node (lf 6510321755) (lf 125358687682646) (lf 6510321755) (lf 6510321755)) (node (lf 16577650871) (lf 1130512369932877872) (lf 16577650871) (lf 16577650871))) (node (node (lf 118757994446996) (lf 139650460008506) (lf 104460584566846) (lf 118757994446996)) (node (lf 140200551866551) (lf 8855392013067104190508) (lf 140200551866551) (lf 140200551866551)) (node (lf 9445746397716005126304) (lf 9372026965513663807564) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3227907) (lf 972852292208508936) (lf 3227907) (lf 3227907))) (node (node (lf 29140078338053) (lf 139654620758136) (lf 29140078338053) (lf 29140078338053)) (node (lf 44535388872717) (lf 9150422830154240180278) (lf 44535388872717) (lf 44535388872717)) (node (lf 61030211084331) (lf 9150639022727563657306) (lf 61030211084331) (lf 61030211084331)) (node (lf 3506485) (lf 6979534860) (lf 3506485) (lf 3506485))) (node (node (lf 33538124898341) (lf 8486457122796149047324) (lf 33538124898341) (lf 33538124898341)) (node (lf 1761367) (lf 128655343566906) (lf 1761367) (lf 1761367)) (node (lf 13577312605488510992432) (lf 16844931084) (lf 13577312605488510992432) (lf 13577312605488510992432)) (node (lf 3424613) (lf 8191102048734865047574) (lf 3424613) (lf 3424613)))) (node (node (node (lf 647185) (lf 139649252048936) (lf 1071947978161602598) (lf 647185)) (node (lf 1107989974220161174) (lf 8855473075661373751336) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 15101304989) (lf 131956428636256) (lf 15101304989) (lf 15101304989)) (node (lf 2089211) (lf 1130517868967493702) (lf 2089211) (lf 2089211))) (node (node (lf 15944730714125) (lf 125358016593996) (lf 1071965570348154950) (lf 15944730714125)) (node (lf 55531042021443) (lf 8634112148975479734316) (lf 55531042021443) (lf 55531042021443)) (node (lf 57731139264581) (lf 8855446078252865290324) (lf 57731139264581) (lf 57731139264581)) (node (lf 3244301) (lf 747672309900558344) (lf 3244301) (lf 3244301))) (node (node (lf 10847144912193109426215) (lf 8633850931400998748188) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 6375989323) (lf 8486421108292781178934) (lf 6375989323) (lf 6375989323)) (node (lf 7584194667) (lf 9371981942711529554020) (lf 7584194667) (lf 7584194667)) (node (lf 3350935) (lf 972874282441244684) (lf 3350935) (lf 3350935))) (node (node (lf 3288719403) (lf 9150611967044938924060) (lf 3288719403) (lf 3288719403)) (node (lf 122609976631447) (lf 9371900854828492554298) (lf 122609976631447) (lf 122609976631447)) (node (lf 974899) (lf 137999849668634) (lf 974899) (lf 974899)) (node (lf 3408241) (lf 891795196571336726) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1812127763) (lf 102266661453876) (lf 882802288551657514) (lf 1812127763)) (node (lf 34638576050203) (lf 9371765739143089799212) (lf 34638576050203) (lf 34638576050203)) (node (lf 69825364451359) (lf 139654083887216) (lf 69825364451359) (lf 69825364451359)) (node (lf 2105565) (lf 666607512983797768) (lf 2105565) (lf 2105565))) (node (node (lf 2214846491) (lf 126458199326806) (lf 2214846491) (lf 2214846491)) (node (lf 15503909063) (lf 116560312827956) (lf 15503909063) (lf 15503909063)) (node (lf 61029942616135) (lf 8412697199984778100822) (lf 61029942616135) (lf 61029942616135)) (node (lf 3162395) (lf 7305766411889671651336) (lf 3162395) (lf 3162395))) (node (node (lf 2751782921) (lf 7527109337371195686940) (lf 2751782921) (lf 2751782921)) (node (lf 16174948557) (lf 8855401025763917086774) (lf 16174948557) (lf 16174948557)) (node (lf 16175177901) (lf 9372063014101892137072) (lf 16175177901) (lf 16175177901)) (node (lf 3178833) (lf 747678904554307604) (lf 3178833) (lf 3178833))) (node (node (lf 91882494582086001678942224) (lf 100066832859176) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 136903762043093) (lf 9371972912422530613306) (lf 136903762043093) (lf 136903762043093)) (node (lf 2056371) (lf 1130512368859136032) (lf 2056371) (lf 2056371)) (node (lf 3187075) (lf 972868784883023898) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1252047979033059346) (lf 116560447045686) (lf 999917870841004074) (lf 1252047979033059346)) (node (lf 12685107381) (lf 125355869110316) (lf 12685107381) (lf 12685107381)) (node (lf 53332690051161) (lf 8486511192379956658252) (lf 53332690051161) (lf 53332690051161)) (node (lf 141304358887647) (lf 675614713715015688) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 15100813469) (lf 136354475212896) (lf 15100813469) (lf 15100813469)) (node (lf 118761216049288) (lf 9371909858729212428340) (lf 118761216049288) (lf 118761216049288)) (node (lf 1108016365720617126) (lf 8855491115348650704982) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3162407) (lf 855765297221763084) (lf 3162407) (lf 3162407))) (node (node (lf 792726454291169416) (lf 128653330300956) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 48933972369477) (lf 8855473083357955145782) (lf 48933972369477) (lf 48933972369477)) (node (lf 132507192090855) (lf 137997836697608) (lf 132507192090855) (lf 132507192090855)) (node (lf 3440987) (lf 855765298027413524) (lf 3440987) (lf 3440987))) (node (node (lf 12550856883) (lf 9371783751342576058408) (lf 12550856883) (lf 12550856883)) (node (lf 2040025) (lf 126457528238156) (lf 2040025) (lf 2040025)) (node (lf 8121147447) (lf 137999849963558) (lf 8121147447) (lf 8121147447)) (node (lf 92369446043676) (lf 118753161986074) (lf 92369446043676) (lf 92369446043676))))) (node (node (node (node (lf 145136608681988) (lf 102265856147496) (lf 6494001601647080685604) (lf 145136608681988)) (node (lf 4228309015) (lf 9150539916047970631720) (lf 4228309015) (lf 4228309015)) (node (lf 6510321749) (lf 136353804124246) (lf 6510321749) (lf 6510321749)) (node (lf 8121032793) (lf 138000521297968) (lf 8121032793) (lf 8121032793))) (node (node (lf 32437673631771) (lf 1785946) (lf 972881980096708670) (lf 32437673631771)) (node (lf 17047216310) (lf 9150548925446248644652) (lf 17047216310) (lf 17047216310)) (node (lf 7181475939) (lf 8412679184486756958292) (lf 7181475939) (lf 7181475939)) (node (lf 3350935) (lf 720650709988802568) (lf 3350935) (lf 3350935))) (node (node (lf 125905692598437) (lf 7527028272577902870556) (lf 125905692598437) (lf 125905692598437)) (node (lf 100344827939109294114897932) (lf 119858981978166) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 61030076604459) (lf 9372063002007264231514) (lf 61030076604459) (lf 61030076604459)) (node (lf 3211577) (lf 87965896540172) (lf 3211577) (lf 3211577))) (node (node (lf 26941055082509) (lf 9371900838335818137628) (lf 26941055082509) (lf 26941055082509)) (node (lf 52232775720983) (lf 7822338323837052616762) (lf 52232775720983) (lf 52232775720983)) (node (lf 132507191877809) (lf 137998641610772) (lf 132507191877809) (lf 132507191877809)) (node (lf 3408231) (lf 972859988790034454) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1140957193) (lf 1409068) (lf 7969849215037097885734) (lf 1140957193)) (node (lf 3691421737) (lf 9150666016837537234984) (lf 3691421737) (lf 3691421737)) (node (lf 8265136760400524181660) (lf 128658162139236) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 1007725) (lf 138002668585034) (lf 1007725) (lf 1007725))) (node (node (lf 33537319477261) (lf 136353133035596) (lf 130849266532426) (lf 33537319477261)) (node (lf 11953940561512599404548) (lf 8855491092258906521644) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 107598678076773038304280644) (lf 8855464092651374805076) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3211535) (lf 747672311913824264) (lf 3211535) (lf 3211535))) (node (node (lf 15436415143) (lf 98966515908636) (lf 15436415143) (lf 15436415143)) (node (lf 7449862223) (lf 9371864823832450269238) (lf 7449862223) (lf 7449862223)) (node (lf 7584194661) (lf 9150666049822886068324) (lf 7584194661) (lf 7584194661)) (node (lf 3162439) (lf 999903577189629964) (lf 3162439) (lf 3162439))) (node (node (lf 3154468903) (lf 9371981903129110954012) (lf 3154468903) (lf 3154468903)) (node (lf 9076798002144061571222) (lf 8265123232001670463546) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 811059) (lf 138001997414426) (lf 811059) (lf 811059)) (node (lf 3359091) (lf 8191327228716233981974) (lf 3359091) (lf 3359091)))) (node (node (node (lf 46731190509573) (lf 117659824472116) (lf 96764002959402) (lf 46731190509573)) (node (lf 94905178115550791936065562) (lf 8043618180232095678508) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 105785658228184424664121374) (lf 8412670172889455689804) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 1941693) (lf 747672307484426248) (lf 1941693) (lf 1941693))) (node (node (lf 4228112411) (lf 139652339056726) (lf 4228112411) (lf 4228112411)) (node (lf 13356277897) (lf 125356405981236) (lf 13356277897) (lf 13356277897)) (node (lf 108203214782563847118798918) (lf 9150566962934502342742) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3293467) (lf 7305793433487435923464) (lf 3293467) (lf 3293467))) (node (node (lf 26940786647049) (lf 8486340029205837201436) (lf 26940786647049) (lf 26940786647049)) (node (lf 1728595) (lf 8486484158687564480566) (lf 1728595) (lf 1728595)) (node (lf 8855504637150434525356) (lf 16845283402) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3375445) (lf 972858889278275604) (lf 3375445) (lf 3375445))) (node (node (lf 131953275011240) (lf 8486322021404397453352) (lf 131953275011240) (lf 131953275011240)) (node (lf 15101272279) (lf 9371981919621785370682) (lf 15101272279) (lf 15101272279)) (node (lf 9224480056518695862450) (lf 1130534359092019232) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 3416479) (lf 118753161723930) (lf 3416479) (lf 3416479)))) (node (node (node (lf 14362787991) (lf 126456051843126) (lf 855780693203468336) (lf 14362787991)) (node (lf 12685058205) (lf 136350985551916) (lf 12685058205) (lf 12685058205)) (node (lf 53332287299617) (lf 8486529206778466173004) (lf 53332287299617) (lf 53332287299617)) (node (lf 9445881521099734106302) (lf 675614715862499336) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 2886000675) (lf 131956697071716) (lf 2886000675) (lf 2886000675)) (node (lf 12175256455500821782594) (lf 9150611980239078457396) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 57731273498665) (lf 9372062999808240975958) (lf 57731273498665) (lf 57731273498665)) (node (lf 3195179) (lf 82465117093900) (lf 3195179) (lf 3195179))) (node (node (lf 96768365985928) (lf 7822338307344378200092) (lf 96768365985928) (lf 96768365985928)) (node (lf 102762974726248130400632852) (lf 9150639002936354357302) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1144046262788374758) (lf 137997836943368) (lf 1144046262788374758) (lf 1144046262788374758)) (node (lf 3211615) (lf 936830093333495828) (lf 3211615) (lf 3211615))) (node (node (lf 4094074917) (lf 119858042454056) (lf 4094074917) (lf 4094074917)) (node (lf 52232909905995) (lf 139651667968076) (lf 52232909905995) (lf 52232909905995)) (node (lf 7986798679) (lf 1130534359494672422) (lf 7986798679) (lf 7986798679)) (node (lf 102265050841116) (lf 999917870841004058) (lf 102265050841116) (lf 102265050841116)))))))
set_option maxRecDepth 524288 in
private def p34401 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x37328f9c743059d47c612b8e128dbf037c36f47498e6e1d2236fc29501521cd43c386dea32b465401e51ef8d7e00f28b4c257007a45a405443c3807a0d341e186bca3db380412b8e14a36746cc07751eb807e00b400f91e98d5a1ada8f2c05700e5478e12b8186a3bf105c1b38443080d47668ec803c8e4f1f7c39351cda2fa1bb26cfc591189d16068ef8d9f239a175c2e585810106478a2c0c5811ac947862eb85cb04691aee3ae87370d7516066e5816d0b01477e02c91cd0b02194c328863923be09148f091e5019e31444bb83ef23cf018460551e58bae172c04491e3a2c608da8f0c5c50b96193431c862718a1477e02c85d70ca61714107863915c547761f983e308d9476e32587cd0fbe1f728ecc7b10d85475e3a191d185520b3a8e6d1d1239947562cf85848d4b1a943b251cd8c6e18f414d8dbc8eeb1f7c3ba47cf8fa21f3a57ec6c500791db63b687910fe51d863ef87608b0318e45038afd0b0247328e9c59117c1474631c863d23922e5a8e6c6530c9e18e40d9884e8b032bf48b191cf1b7a47348e481db0bae172c2c0917b827608d22c0c6370c7216048bd8dcca39b18e453d51c98c6e18e48e491cc95fb2bf48e7c6390c7a2e5a8e5c4d5238b07642c5857e8ce717ec2258672960b389c19c8e3295fb47146dc828523962bf2580c01100412bf657e85d70b9618e45808dbb032a3612580c16f046a2c9a57ec6530b8a175c2e985cb0c9a193c31c8db5041a473411a813b0c4a372c26691cf15fa2c0427e8b04a39f18e408c8c3ea39b18e459351cb8c6e18e48e4c28b18a5471e0c88db4a38b458c6de51c383de0a2c12e51c19b72147c6e050f5a1ea35928dfc63b0c6e1934327863921de46a28dec1691ca146ee31e829ca373174c2e586370c7213d42c451b7836e06e46f651a98b5a16126f0d1a91b42035c6d14d899bc236246c651b58f921be26f0c19f032a37828d9c6ed0d5b1f2435651b18a3e37da8d7c3391bed46b601e917900f546ae028803c8e4b1fac3924d4589ae35128bdc6390c6e311c8bd856b18a546a606c80dd1b6536260c88d88a34f37dc26e8e34a2a71f6435a41d7a2a6075a8d2c4dd09b238ea6fecdf509ae37f2871c5c30c96438c3df51a38fd219ca8d0c5e122861fa632590e30fd1467e6738792a33b38dc8c18e48a33736548c18d9aa2c3170c8b08792a3331f6437f5177a2ee1be28cbc5651a25465635e87d70d6545ce31e86390c6e2f7c2b28bd88d8f0ce419e8e348d3f1d2401e869f0d8d1a66360803c8d2700f435e86c10d261a64354874322e600828c9c03d05a21b048c8c7c90e85463e708861f1c19463637e87870e8d462e1548e3ea31303fc09a518785520b428c2c2a9074e0b528c1c63b0c6e0ee42395181803a0004039517f8b1e45ea388c711007945f63e486cea2f718e431b8c57189e15bc62451798d9e45de3e486c08e231b0c88980728d3b1a74388517581ba03846d75173800a0b428b8c7d70d95454601e91510d511b763d886dca2df037403946f78fae1bda8b6c7d90db145ae3eb873ea2d31b648b3c7d90d7d45960db804d01de00f48a886e88d9301cc00e86cb0fae1aa2032c0ef00ca1bac3ec86c8a2c718f431b829ca2c31fac3df515f81661fe28aec69d0df9456e3f687a98fbe1ea28acc6fd007a1a74362515781fe04ca8aac1d522a700f438591518fae1af286ac3371c8d1eee2cb86a38d461eea3dac5f10ce21a9e86a86208d431fa43f786a70d421ed43d0859702a213828a7c6850af619fa8a6c5ed058210e41c6514b8bd20fac31146a58d4a1f528a4c02702f9451e03e8238a28b029406051438be244c28a0c27f00ce44fe2f781f3041d44d689a8482a27b17a434486228f1b120c2f283610f1a1d8c1bf513b8bfa19ca89cc27b00ce17a40fa820ea26f120489ac7610fbe1e2a899c5ed06da0f6421d8069071d44c63178672a25f17b40fa806b041d1f0e3e185c28ec71f443b1512d8bd2181c312512b8ef61e4439647738fd61dca894c5e90c45449e20391258b861ddc3e887c28ed31fac3b447158fa21c521b5c36306d60af4006873b0fae1a42891c54f085e0c82890c62f0cde16543f487eb0f69447e3108481223b1f3c3e8878ca23717ac265865d07194466341862498ff31fc88c84fb0a0e323288ccc9509fa322a63fcc851906140463f462b8d1618aa132c63d04f2099288bc63d04c944563a291138f621b42888c27703ea0832887c53f221b178c262910b8c961e5c3e887e0a21310d419351078b9a17641df5105800a0b3c248834ea207181c3145101865a0d4287fc3f90c6e43bc87a50fd886a0caa87dca7f04f22e6a87cc5e90c5543de2f486050c4d124639f83c38fae1d5a1dec3c30b9e0ef2247c491091e198a87acd77080235f2879c5ef0242134a878c2db077943be246846ea1db10f41408662a1d710f433150e9883618cc17c853b21cf1014872c64b0ee6438e3f587da8a4f18cc29d82f90a4d43863e687958fbe1e5286fc64b0e121ef43f150dd886a198a86dc5dd0b9e04ec11c50d98c66106c17c8408a1af105c20350d58f96339e3f587e89947328c65b83cb19cd328e1e683cf1945434e4bc826f17314346851908f09ba4102867c4170c66110c1b38404a19b15042108318a197432c1218b1d079a2c82865c9fd079a2802310c5e10c41) (ReplayFast.packedGroup 6 0x2e93681c101be041c31d8637007a1b043e486cf00160aac91a8e35230649c46d542ab801649b40e080df007a1b043e486cf0d7a1f5c3ab870b050a041c31d863708e60e5c8738e3b1bea0aac7258e35230636aa71dc63b0c6e11bc23a863923f616142c491011c2e38ec0b591f4a1cf18ec31b8473072e439c8cec05700e944060e586370c7248dc2c2858b06a50aae31d81070c6e11bc23a8473072e49b40e080df007a1b043e486cf0d7e1f6437f86bd0fae1d5c12b84410c7237d407f818d05f2392c87382ab1c3e15fc2c5910106b636b68ce8dac9c3f135409a815302b6387a873ce3d230636c2725c0df248d0aae01e86bd0fae1d5c14285d70b9618f415585171c7a460c11e8db11abf089c43845178c6e18e42c285890b3e13549288e4a855718ec31b846f08ea0d32005d26d0382037c01e86c10f921d0c35f87d904ae041c220863b0c5a18dc93b92351abe11cc1cb82cf0dfe1b64004800b055602a40c68187083a09d428b90e6a4ef49b40e080df007a1af43eb875704ae041c31d86370c7249dc72385851b2e11bc2c58e3f08ea0d4a93bd26d0382037c01e86c10f921d0c35f87d90dfe1b6408382fd24dd49ce31d8637059e47fc1a6526d820e4994912926d0392037c083863b0c6e00f436087c90e861b3c704927324eb381c8c192711b4d49ce154926f8c7618dc9374df58c7618dc6fa91831b4a49c62398057072e01d2937c473072e0b3a8d6c1c901be00f436087c90e8618ec31b8e091bda49bc7039183235a369a937c63b0c6e0aa426e82d5072e11ca936c10724ca384a8d6c47300ae089c1cb91aca4cb037c31d86370c7211bc23a926523f6161470392690b16498439f87430fae1f243ab86c106a600f40dd9230a4cb037c92f926724ca49a48c18ded1c02369c0a9926b844e1b22934ce07066a3822933c1bb038a37c2932c0df007a1b043e4874324c2381c931c63b0c6e11cc1cb80df230637b49238da6a4c318ec31b8473072e4744704525f8c7618dc239839701be174c2e58639039616142c484f5230638246f692311b4e0714196924780ae089c8d64107a48e041c01f8d9aa4bb37ec72985d30b9618e431e8e3924a713e4722c4dd17b1041e9238e4324a639149238e530672037c0e4803d0d7e1f6436c86ff0e96383c28f8257020e063400380a8a4b718dc31e829d1be538ce8b18e32a4b3003c01852579c8e174c2e586370c7a13e48d38bdea48f10047228e092486391c31b863d04ae48ee3368896979f38fc32886370c9a18f424b8dd908fa2f3a8bac21d1bed39169238e451c8648ec00d86370c7218f42c2859f1c3a39440b58e0f24ae037c8ba8e2d054208bc0be881ea4af06dc0b580490c6e18e42c484d524aa38e48fd8dfb01fe462409a86f905f61f24380818ca4ab012419a8692a48f391472486370c7a383c92a80df248d49567228e432492494e8b18e2ca4a3056c09a524f865a461a924c6370c72162426a832d0096070401e86bf0d821f643e486d90dfe1d0c37c82fd05a238e48fd8dfb24923942926c049007e363a920c0490676136c3494e458c6e3914920488b88fa222a6cbc6390c6e16142cf8e190ca6193c31e8d969c8b100491d86530c6e193c31c863d1c8a16142cf8e091c32365e6cb81b3032a20f2925cd97036648e60ca92149c8b48e40e0840101c218dc31c8e3f00960cc401e86bd0d821f5c3e487570e861be42c285890b16135491f8e3523f637dc722924982b6462291fc33100960d4c22182d2a47748ec31b863d247e491e14e8e2ca48b162c0ec52418802490291dd23b0802490e31b92418c7a0a74713523f84ae383a91ec5d30b9618dc31c863d0542162411784f4a477095c90f52398802382291bc6370c7216148fd8e170b3e38da91ac2570c7218f4919c51f172d48c6700859f1c1548be12b80aca45b36a46d582fd24310b8636187b10f06380c7038dd11c1e384c336845f08fa11ec17051f98cda47e26b0ce13060319b46174107883a095c31686370c7218f428f840108060bf45f2818b031a0c046b0866904ea041a6d7cdaf080236aa915ce530802391a914cdb1067236aa913ce0723f648928fbd1f70382070c71291fb1c6547de7018e0723f647da912ce090672384a90ed1f7243947968bb91e4a44718dc31c858523f6167c71c83311c6d488671684011c4d487e70484011c1d487670181c31c65486e2e985cb238313bc09f4107820e04142a490e29b9b16048e08dcca433147c18251f7838247da8fdc6370c7247ea17ec1c104ae002400580ad05fa0632349c16b0d251b1e3638e3d066a391a90bc6bd0079485612b8a58a42747f40dd8e02a42336e407f8134a41f0cdc6e0520d866e389a905d20b038e07246f9520b9bfe071471952098cda100461742e19c1a0b8470551598a3e2f1209ad1590269481e28f8e028f831f7c3e085c2a40b18ec31b863d163e30bc901c28b171d4806356870ca3ff0e5c23a846ca3fb07040db8e14a3f713ac2c451f98a3e390a8fbc1c91c2547d6326864f0b1616942758e071c2e38940e0804903b1460610f8e26a2ef087c70146fd89aa0b42369c47d06a51b2636987870dfa04cc00380030d911b4e35886d32301435619f90d4826f45dc09b47338f621cca8b3c15b1c5d1c16006803d22ce1a52362c6c5030e1e1c38251f1a3e2)) (q (ReplayFast.packedGroup 6 0x2f148fc8bca9b9f383c005863b0c6e0c0228bc00b0c7618f41668e12869b19b470741bd8c6e18e42c2859f1bf2382c0e280ff0a2d0016002834d06660cb40de8e46869b0d346f98005001618ec31b847308de06f41cb8475241638cc6e7863b0ba6172c31b86390596041c26e84f90e7e344c68687d70aca490a5dcc7d90e950d36002800b069a0ccc19683b11c8d0d3606f8005001618ec31b8473072e0ec4905803d0d7e1b043ec87c90db21bfc3a587430d9e041c1a690e71bea460c725922d23590d3631d863708e60e5c00583b101be00f436087c90e86041c35e87d70eae11bc23a834d1c6a0c3c6ca43b18c7618f492f82cd84ae2222002c00b07620b347168df301c2389c5dc920b1c6600f435e86bf0fae1f64354874b000a459a5dcc6370c72162426a8e03037e47d21d8c331065a390a166c2cd001618ec31b8bb9241648f41d88dfb060237fa1d8c0df007a1afc3ec86d90d7a1f5c35480df001645e49368257015a00041d8526d8d861ec43c186bf0fb21d2c06f800b1c26383c336845f08f2382470682ff05ba0c24702523d8c7618dc31e8e391c7a19b45e582571c0d2ee606f800b0c7618dc31c863d237216142c4858b09aa48f46fd8ded0382095c01e8bcb0d7a0b5c3eb8bb90eae112c1a9523d81be07148fac157236f00f435e87d70d5200840018134a2cf48647014005800a459c01051a78cda11828bcc6bd0fae1aa400283b182ae0082166c00b0c76174c2e586370c720b2c19791b9241613e41668e2d1be638cc07084dd007a344c68686bd0d8215943eb87c90eae1d0c1a9844b020d0b3616591b924160cbc06f803d0d821f243a181070d821f243a186bf0fb21d2c2e582cb0ba613e4197800b059a0b441d891a709ba48646f643b18d821f243a1832f0016172c16585d309f20b34168833d9bfe136c72a42cd8c7618dc15482cd1c86391c3368d12820f0b2c16782d30552469c723402f81be002c00482a9015a095c704400b820e47d431b863d053a0cf48db802f0016389470a91fb24262c148bc433da36e0cf4017863b020e18dc23784730016006c31e80a1247a0a8411783b10912026a1d8c6510c9a38dc1d88498a47b072c01791b7067a48dc0058b0524dd46de8b191b70ac2002c582923ca36f002c7199163020e002c31d863708e611bc19e926d005e11d41cb8df31c4a38548b99183236e035c7138da91c0645e417d805701fe01d436586d10fae1ec4374870301e202940c6526d8ca218dc3268639237202841d885850b3e126219ed1630016041c31d863708e611bc017833d24da38cc199926fa3ee45e2936c5cb0c6e18f42ea91fb1c4a0a8411783db07810cf6005833d1c660ccc8b1923ca4871d5c1a9523da41645e601781070c7618dc23983970016373e71291831b52015c06e8d5f807a45e403a433d820e06f631d863708e618e48dc82d70b1100be083863b0c6e11cc1cb800b1b9e357c017923d1c66458c19e8e1522e606f406b803d0d7a1b043eb87c90d521d0c00f8005059d48f6165863b020e18dc23784730016172c326864f0c7217542c28589248613542d691bf091237841e0923d1c2a47f471792551c4d45ce31d863722e5496e16591b8a2e738a48778dd49b9f0b2c31d81070c6e11bc239800b0b9618f42ea802f1abe02846e78e330d8e490c0e18de1007a496c71391731c7d378631b863d01ae37846ea822f0541496e15483970d8247ce3e491f2a48718ec31b846f08e6172c31e85d51c16380c8b9c489054208bc1e04dcf8ca218dc32686390b0a167c1ed84989abf002c921800b020e18ec31b8473072e11bc23a84911c660cbc31c863d05520b3c39f87430fae1f243ab86c1069a0c3c17c8d5f007a029c4484d5f83863632248c32f0c6e18e42c285890b16071e26a8490805f0b2c0058107237238cc19e9173038e494c3a187c90d8200f406b802f1bb2028631d863721de458c714402f80160b2c8dc8e33067a45cc0e3810724a61d0c3e486c1007a028405380d70e7e1f5c35986530ca218ec31b86390c7a373c8e7800f005e0be46af896121de0342929c33d059618ec31b8473072e494c154926c838f070c0e38deca4a70cf4937517380160b2c8dc8e3324b649cc083863b0c6e11cc1cb846f08ea002c16591b91c66496c938833d0b96174c27c925322e549ce16591a6a2e70cf48b9849185a612441a95271867a0b2c36087c90e8649b68d382d2a4b7002c16591b91c660cf42e585d309f218ec083863708de11d4239839705520b3c39f87430fae1f243ab86c106a60d3417c925124a7029c01e81c724b549462c586370c7218f45f2856b248d290651b8a3b0ade2902923c63d22e62f6a35ac00f05520c3c01786b70d6a1f243ec87430eb249ca005c107001647d6023803f009618ec31b8d9921de361a6e7c2cb0c76174c2e586370c7218f48dc84f923ea43bc6ec8ddf1b9e147c72251f59c7e393428f8d5ea39f18ec31b8d9921de37426afc2cb0ba6172c31c863d24a637e2005d26d04ae037c083863b0c6e002c239846f072e11d415591cf1c6a460c6d5805700ea1b2c3eb86e91abe47ec72383331c7e43bc07a8dd89abf36ac14285d70b9618f46fb823d1abd473e936800b04ae0bec8e751018d9643bc3eb8ddf0dd203d26cbc3590b590aae12b82cb066a0cbc3638d971c7d) (ReplayFast.packedGroup 6 0x2840029213007a1af43eb870b0016384c909863b0c6e18e40b38c29185e15940ec4001813e071c05080050002484c31b8639005e117c2c491fb09aa38943498e2e805f18dc31c858923f6135470386931c21000604f81c70142002c199920b007a1af435f87d70fb21aa436c874b005e0c040008e291c4a38cc7139219054a0b6c7114001801618ec31c863d04ae2f1400091b11bfd000604f81c70016095c056800102a60072180c02f013e071c199920b007a1af43eb86a901420c045e38e2886030ccc005863b0c6e384c8d683011b9d00be04f81c70666482c01e86c10f921be4050802f0d6a095c6f98e3302a613748c446b58016041e31d863d111100be6f6809f0666071c905803d0d7a1f5c38580a102a649142e585d3059613e4005863b0c6e18e408384dd1bea00ba083c03d0d821f2436787430142041c72992411ca90cce04f81c70142001492d833323fa00f435e87d70d521ad422f8bc79c4a37cc0a98b0185b62c047114571807a1af43eb870b0c6e18e40a985708d6b027c0e38005066647f401e86bd0fae1c2c05086370c7237e40a980ff0ae3387c8e243339c06027c0e386b50141071e06f80d722e63652050d163000a385406f8d5d1c01027e002864d0c9e0d0404f85ad06660cb472386370c72161204fd16306820014326864f1bae16a40e3800b0c7618dc31e809f243a15c406f803d0d821f2436780a10b2243545e38dcf04ae49d2050cdd7243a002c1a080050c9a193c2d4809f0ae2037c01e86bf0fb21bfc36c86bd0fae1aa405045718c7618e47198e030b2215c2050ce1323e2028286ac63b0c6e16443368d1c813f0d04002864d0c9e375c2d4800b013d38ee0028da28d6b06ec35a41c7a2c6071a6fad1971a19071e1a080050c9a193c6eb85a9001618ec31b809f1bea037c6ca8e3308e611bc2c88de1072e11d40e34df59bae002c00283410c9a193c2d4809f0c7637d4719859111d137d66eb921d007a1afc3ec86ff0db21af43eb87570d52002c00283410c9a193c2d4809f1bea095c0504df58c7618dc70985911a3a0d4c336847508de383a6f0c591005d375e00283411b4718dc326864f0c7246a26aec00523fa00f435f87d90db21af43eb86a9001647b40568001003d1ad601e86bd0fae1c2c31b86391bda054c8e591b68ae3389c28f8d148143002c31d863d015a2f1c0008007004207440c3409f8c7618dc31c863d23da38845e28bcb0aca2f1a017c63b0c6e18e468e8d150ade343a002c00b0c7618dc31c81cb000a00bc04f80a1244e48dc22f8e3311da15c4473445f80160e92050c09f05960cd471f83b10d8d027e1978333065a391c8fd8e34805f0014017809f01be37848b180a11b29027e31b863d053a027c01780050396002c91b91f7007a1b043e486cf0a2e37d41d183a58c7618f416643a38c7618dc70983011c05096631d86370c7a095c3368bca813f458c017800b04b2487401e86bf0fb21d2c6eb8da3005e096490e803d001618ec31e82cd013d09660e586370c7216142c483b124621354714918b0382464a04fc6c30f621e0c35f87d90e96002c31d862d0c6e18e431e8e131ab619b48d38bcb1a32117c1d283a31c120954127851d0a2a0aa417f842121c500be005863b0c6e18f401780df01ba458c6ca8da908e60ee44448e251b26389c04f86b4805f458c002800b005e47dc01e86bd0d821f5c3e4870b0eae1b3c12c8d5d0a2e37d6005863b0c6e18f46e78473059a0e5c70383b9233a369a6e7c63b0c7218f47078e5304ae45647214d5da3f638ec71c4259800a00bc8fb803d0d7e1f643a5800b0c7618b431b86390c7a37d46e78d5d1c0638cc12c8e269beb0014005863b0c7a47ec71282cd1c0d00be005802f1bea487401e86bf0fb21d2c6eb8da38d821f243a186bf0fb21d2c36c800b0c7618dc86a8473072e0b3c6d18009245d43560058e531c1e0abc7214df5892237d471644918c7618dc239846f072e11d42484df59c1e4924721402f801600bc90e803d0d7e1f643a58dcf1baf380c71982af1c4d373e005863b0c6e18f444488ed0cda47c2017c3410016194431d864f005e364c1938e271b5b0c3c459402f8c6e18e42c484d5001618ec31e888911da00bc146803c8ccf11f44704303a39a03d2157c2a92431096628f9167178a346418182ad055e0964128866706160c348714da38d821f243a192609b2b037c0708e2c830b0d04328864d01d211f424b81849a1337540e08dd0830b18ec31b86390c7a2efc6848d05030a0a34701402f8d821f243a186bf0fb21b6492782d1005e389a002c6372376001209bc137007906f60df9156800b00140de8e2900160ec428bce331c4e18ec31c920711cd0ec631b863923a906f6002800b0c76175c2e586370c72037c0de851708de0ec423a8d950d8e460c11e92291b4646bc1138b650ae22d826d1c63b0c6e393488090e69b2b0b2c36345178a2e435472983391c85145e31b86390b0a167c72483371c7d06f606f800b037a0ec4905803d0d821f243a186cf020e494c6fa81bd000a037c00583b1241600f436087c90e861b3c08392530d7a1f5c374863b0c6e11bc23a8473072e11047258dad21de145c8c180f51b45145e6eb80f101663652083c63b0c6e11cc1cb810721cd06f606f8005037a002c31d86370c7218f428b8dcf04ae))) (q (q (ReplayFast.packedGroup 6 0x6545328a5f05f2296a19ec0df065a0cf46c78051007a392c3608d830f92475c8cd433d865a037c022830f07850a3e31d863708e60e5c93380df1c0236347058043065a00f493186c11c0e1f248eb42558ca6194431d864f0c7a06cc193825504ae0a941478e1b1c9206542008a5e854b0c046cd428f8c7618f41878a5b174206542008e1c84ab18ec2eb85cb0c6e18f46c68e0f1c1610041878ba118ea0a2c11a8b32849f0cb401e8051009e374a09ac64d0ca2125c31d8dd11c1e0a3c705409f87e61262025c64d0ca2125c000863b0c7a43d46be8d791ace11f45df403186c2438a005d195006100162e985cb0c7218f4002800b1b9a037c06e8d951c4e37cc7018e331b52460c28f84f91c4a012c26e80a717b1002e09a8dbd01c6002c04f8da0826b037c06e8d951b52027e8c191b8800b00142eb85cb013e08f409a8dcd049e09547138df31c6636a428f822305490aae0008d6f24421ad2152c05701fe18ec31b863916c24884239839700f61b443d886fb0272136471742558bae172c11e82a5043a0952152c2570c7a21c212ac21f1b49093e09a8dcd0bae172c04f823d000a000431d86371ad6380c7048ded1b4e384c1138339049e095423983971c960b8c1d142558c7618dc707921f0cda2d92127ce131ab618ec2e985cb0c5a18dc31c863d1c0e13e41558b1316be2dec5ba8255049e100c1fe86690a3a145487141358bae172c04f823d0ca2193c1d8833d0b0236f46e08db71b42370c113813505490cf604f863b0c6e18e419e91b90b12145c16b84728a2f0ec42eb85cb047a194431d864f064e145c71392211c5236b46c945178c7618e431e825710e2222444888871b5e0be41138df6867b0ec42eb85cb047a194431d864f0c72380c7048ded1b4e089c440887b026b0c9c17c8874813f027c09a8dcd0a2e021c04f81351b9a0cf48c185170ae2389c9108e330a3e1ad61718e2d1baa194431d864d0c72125c714847d1a0915c68c18dcd04ae15c491a8e430cda0b8c5e74571a30648ac1718e530ca219342b8433d8a2e021c2e585d309f218e419e8e271be6389471984dd0a3e241219ec5cb0ba613e4328863b0c6e193412b833d1bee38d4723925709ba19b49238e4308de11cc1d9869386b6126219ec2570b96174c27c86510c7618dc32686390c7a0cf4237847307661264349851f17b246946fe46938b96174c27c863b0c7218f46ff8e3d1caa136c5e18bd905f20d545d2433d84ae18dc31c863d067a147c5f2866d24b90cf62e585d309f238f47298401067915c624b85711c99199e28f925117c115c631d863d04ae09645df847d1bbd0cf631d863d04ae096419e8bc28a2f000431d85d30b9618e431e8d691ade35dc6c082570a3e2f1487a918309f239146ba4135813e000409a91b92306021c6b280010c7618f487a82cd1add04d61d886510c9a193c09a85811b82370c6d991b923060a9424b8dc9064e0be423e88b4826b0ec404f80050c6e18e48dc85892306135428b8dfb1c8637747248e5101fe0cb40ac804f0269145e1d8864d0ca2460c24b863d0a2e488420082571c7e222c6ec4517876219343289183092e18ec08382571c52199c6ea44919c7e013c6ec445f9c52013c6ea42e18002359c0278d78813f0b8404f43a39c1601146c6434d9c1e0c0620080a085c300040438d6a813f38241808e13067236e40028dd1013e00f40208d8c813f384c19c863b0c6e1b043e48743013e460c2398e07072e0aa415582d4813f384c19c8ded1c06383c200809f05c10c060008d6b010e0ec47058db91c12380c328863b0c9a3744027925f092e383c147c4010ccd001600281c1037e37ca002c28f1c0500068b18001000a36f2017c33523f63892002c30100020d34017834d000a0e8a1d2c35b0b590e8e93380010c7618dc6dd8dbf1b6e01240a983a308e60ee46d080e324d50e8e0008db901fe36ec024800b1b92483c2b8434d800a000431d86370c7236ec6e081bb1b46162426a8dcb24aa036c00590ef1b650cce8fe92131c010016002830180023732155ce1309ba37b2002c3b10002370c00283b100020a96328863b0c9e36141938dad1b810a3e0e28dec800b00046de83b10002370c00082a5000a00be8fd8dbe800b18e431b83b1000a162426a802f038200042c086510c9e18f46db8dc11b960c9c19682f902b6221c460828f24210a9631c8637076200142c2858b0b12135401781c100020cbc248800b007a1af436087d70f921d5c3a1923f1b91071e8b586a8805f00046dc400b81ce3722000d163001600bc28b800b074a0002025cdf31c6618ec2e985cb0c7213e471284dd1a1900060058001007e012c0178047239e0e8c707409f8c76174c2e586370596137427c834d1a2500be01783b1249a0002017c001000b012c01f8d988003458c005863b0c7a00bc1668001160a00bc000800523f6117c71283351c4d001671d8005000200e431d8637013e071c9068df31c5a38940a9847307720e5c6d4805700ea1b2c3eb86a91601071e00580a1a3c2481204fc02f00020cd471382ab00010016000809f000a071c0509236838f001470a80010016175c2e581c71c2e386419b8e1d230608f490241c780020014050c3351c3100be00092250002380c704833724ca383a000d1630016000401783a50a2d00be000809f038e) (ReplayFast.packedGroup 6 0x172c326864f0c720b8c2d28e2f09de38942c78d44826b028471380051c06001c0178e330a3e3854326864f0c7216a46cf8e28805f38546ea804d01ae0ccc31b863923f600bc71282a901e700f436087c90e861bf42c440a1800e03cc00380a1026a0b8c00280070142093c09a82ab06661b1c12b80df0ba6172c1478255028e05c427781d7055d0956329864f0366095c2e285d30b9618e431e82e704aa13bc26581270cce0abe329864f036618f47108d8924290aae1998e1305c6381c19c80df1c023744026803d0d821f243a182a9047a383c32986510c7618dc31c80d11b1a19a4059847512ee25f4236856f072e0b5211ec63b0c6e48220ebc1d70a3e494209ac64d049e04d4328863b0c6e08f424c846e847b18ec31b91dc826b08f409a424f800e18dc31c824f0b0a095414741d783ae0aac6e980431b0d0aae02680411b1d075e01e86bd0fae1acc0eb8dd31bc6363c0598015033200b20ebcd8903ad095631d863706b611ba127c0071b450286000863b0c6e18e431e8d6b04ae0c045cb8b8f1b46161417c83571711001e00280010ba6172c003824f1ade05cc12a824f000a001c00080a11add093e00380050002174c2e5824f1aee05cc12a824f000235dc00280070141095617191c0849f0014003830102e6093c171921a849f001400380a10601061616b83c08143193432785a3009705cc0f14007800a000431b8639076247ec2c285890b1613540038d6f1c4e37540178e2908be389415482d10e7e1f5c3ab8353069e11fc1848e2b05d2388a003c0050c6e18e4025858909aa16142c591fb076218ec06f80071c1238fc2488e3503820cbc01e86bd0d821f5c3e487570e860d4c8ff82d2800f037c00286370c72162426a85850b1647ec1d880a102e607741278007030a376c0228d86830b0ec402780411b31001e12b81c1031e061406f858b007a1af435f87d70fb21d5c36c86ff0316478c0038003015a0be4005834f1b31093e0c28dd11c16381c02782a905a21cfc3eb875706a60d3c23f83091c1a0ba47024185866a0cb471b40a1800235ac1708d791aea070419682a92325012e0028d950096389c7018dd51c5a0cdc20080a11c66487428f82ab1c4a0abc3a587d90d7e00f40208d92814338b419b80011ade37541d891fb1c52117c712818508fa00f436187b10f0611741d3839d1b52022c715404b800a18dc31e804b1c86382412b80a12476391a050c0011aee390c6ec86510c76172c326863d0baa0ec48fd84971c7e2f3c23e8bbf08a62eec1dd808b0789012e02580a1047a383a050c401014208f612b833c814318ec31b8d6080973654002863b0c7a0ec402591fb014208f40b981dd03c6063c2c582cd049e013c6e882551bb90b3631d863d1c92382c12ac4010599093e01e86c10f921d0c35f87d90dfe1b6435e87d70eae171432685cb0c4a18f41278e0f1ca238e412b82fd17360b4428289e4849f100412786d31ba1093e12b91e3000e02b211ec1c11a12383c70584010309028619a9222809700046b58257009500160028dbd1b6e175c2e58235043a21ca002c005000218ec31b864d0c9e02846b78e271be638540dc823d01d20d4412a90ef22e616a41d1824f07850e8e7198df30ba6172c06e8da9230613e47128de109ba029c92343519be638540dc863b0ba6172c31b864d0c9e18e412a90ef06a203746d4918307450d4631d863708de11d4074917300a20cb41e186bd0fae1d5c3628351061e364a12ace151be638b412a85cb080200046b785c50c7619341758e2b0c4e38bc30f8c2c84ab38b46ca80011ade06e47148255049f1b043e486cf010e36a402b822300e508f605080051c4e08f47198e150ba6172c326864f0b4a13c48bf8e2e847b38546ea80d71be606e40008d6f02a21b2c716824f047a38a2127ce151baa013412786bd0fae1c2c36281d88d9718ec200889e847b18ec31b823d08dd1b162c98e2e8a2f100c1fe90e2869b000431c863d1ad635e412b851f23a509660008d6b21ea09646be433d8c7618e431e8b8f172e100428f8e528603000431c863d1b0235ac28f8257172d0a9602891548143175c2e5863d0142382412b823522ea2c1a12ac051066200f211ec5d30b9618dc31c82e306b60cf2079ce091c32194c327863d24950286002863b0c6e095405090ef01e608f412b800524ce037c329863b0c9e18e431e81b3054a06540218a5f14ca100417d8dfb007a03fc362423d8c7618dc877830081e718ec31b90ef0699028600282550a2e18ec31b846f01e6095c05086390c7a08f2079c63b0c6e11bc23a92670c7218f47008dd1009a0284079823d972e0be41aa8b8881e7037c2eb85cb014a03cc37787b10d8600f417d92692392460c11e46b585ce0ca2334c0df0c7618e47008d8d1ba202cc02180f312ee25bc37782fb23b115c6361803c8a2f0014147430186023872147c6530ca2193c31e81b301a20a3c12b8517020e100491c8d9a8a2f18ec31e8dd31b1e3874059840112b50a3e31d8d8d1ba2383c059840112dd095600282551bda095c147451584862e6a147cdf11bda37e432986510c9e18f40d983271b160c3c0ca8a5a84ab0014147825487870cb48d543a38b5a0cf627a857e851f18ec31b8473072e11bc23a844124ce194c328864f0c7218f40d98327051e095c19e8e1b1b32)) (q (ReplayFast.packedGroup 6 0x1e862e682fc8f3b07cc10647998c1e1a1c23384108f2f153c20747918b3e3ba23c7c4ad07611e262a587878af20cf23c1c29d053e1dee13d87548ee3037c06b900e8ed703bc37686ad003d1d9624680f88ebb10e43314757853e1d560fb9116847707e411d46c585021ae62ab81b4831300b435c862901dd046e07e81890d8a046a3a9c5870b0a1d46257840e8e9f0f541b6914c8e970a8c16747438d0a0a7212ac00f0166095239fc4ad081d1c6625784f4837b152c20741b1836206f237dc7190e0106c637d862b048d06b60d8865f03591cf61ab85ac8d6f1dcc2024003805a000c0c446b380ae035c35b86b322fa00bc03980a9042e092c14c473981c21b0a39bc1b703a91cd634190f68e5f1a1c307846708251c8e34490f88d8b1b1438047218c461a6c240471b8d22188a38cd1b5037908ee0c78124846708cc2e8823a8e071c0c399829486d718bc8d1436986d20daa385c32f22091b4e19886d28e130cdc8c246ff8c5e4682003c0d9000d1bf631a91c28df318bc3da46f58c5e44ea294c6310a51149631885248a4718c429144058c661012261c5e309851bce1a390cc840f179c10343818bca0e021c2c5e507090e0e2f2838286ff17941bf466f8c5e19ba12dc63504b510263198408880f18cc20346ef8c66435a12fc63504bd097631a825c86fb17941be46718c5e19c233ac62f0ce913162f184c4897f178c25f44c18bc61302127c5e9049d1b9e3e887c282131f4408446e58fa21e8236cc7d10ed51b5e3e8871a8da31f443cb45d78fbe175a367c7df0ea114ce3e485328d971f243d246c98f921dc2363c7c90e411b163e486f48d871f5c90b452f8fae14ba360c7390e5d1afe39c87188d7b1ce4373469b8f221e3a34bc7910ef51a563c887648d231e443aa46818f221b9233fc7bd0f5919f63de87a28ce71ef43a9466b8f7a1e622c0c7eb0b0119a63f587a68ccf1fac3ce46518e6e1e22327c7370eb9192e3c387b28c5b1ec43c1462b8f621c8a314c7b10ddd14c63ec85308c4f1f6439e46258fce192a311c7e50c95175e3ee864a8bab1f6c32545d38fc6192a2e5c7e10c95170e3e385c28b531f142e145818f7e170a084c6f30211003634d800c8a671a5c00645318d2a0032297c6910019095602382548a5b015c8b744f98c66477a269c62f0ce51346303914a899f18dc8a744cd84ee44ba265c5e92231125e2f4862a892317a4881447d8bd61332108c5ef0421084e2f7821288bf18dc33f44138c6e19f2208c6370d010e3e2f6838e881f18e4298440d8c76103a1fdc63b08210f0e31d840c876317ac26543a38bd6134a1cac5eb099d0e4e2f584d0872317b41ca438d8bda0e421a8c5ed07190d362f68392867b18e429743338c7214ca180c6390a59083e2f7820e842b17bc10a420d8bde083217ec5e90c490b862f4862884cf18f413342638c7a098a130c63d04c10b3631d8412855f17bc8884001800235d2155c0011add0a3e0008d7e84b31a1c3314255a3660072066c7bd0e11032e06686610195093e1f086090c4508f611e80b301623be211ecf1f016e3daa0ebd1cd01dd04d6237847106e21042083c7870e6903ce06e82230d9102862258a9c807b1cdc3a7402f8fae1b5a003c05300e5001600086530b8a18ec2eb862d0c6e193c31e8005000e16046ac8dbd1b8235946dc8dcd0a3614848fd8dbf066a0aa40178dbb007a02840b891bf1b6a06bc1068dc903222a045398a450cd60ffc1fd8a5903d609ac87140a1800204d46b2403d9b7636f46dc81c1000235946d980db009a00f40a38171238e455201ecdbd1b66036c8fd8dbf1b7207046dd804d007a1b043e487430dfa04fa017c0071b8200146e691fb1b7e0aa419a8dbd1b7207040008d650762370c01781d71b6500be31b863901b6013c0794007800a0004329863b0c9e001c0178d6f1c4e380c0508e15020e05c46f281af032229cc2008e2d237e38cc28f824e820f00bc0028007000204d46b740a18002075c6b7402f800e001432985d70b96193c01780a104ae095411e8171035e096408391bf010e08dc91a828e84b318f470c82ab1bcd041e12b8259020e18f46f482ab8322296212cce1d020f100408342558142095c01780070bae172c31e823d010e08dc12a828f246a09646d5428f8c7a36c410f8b0684ab175c2e5863d046e48148df8daf04aa09668c08b0684ab18f420082551c3a46f44ea423d8142095c01780070c7618f411e8b8f000243fc6d1423d800235b46bb863b0c6e19343278d8104b243bc2d4834c814300bc70080070c9a3824328863b0c6e193c6c680430142384c11e8e0f21de16a470583270b220c3c5fd40a1805e0014003833301be47ec934803d0d821f2436780011ad6021c8f28da6805f001c002802f0142075c12b80010c7218f46bb92331b01028600280070002075c6b5402f800e0014000802f03ae35da017c005000e00bc0eb80a084ab087c6d741d782e604d62eb85cb027a021c11b40a184ae00041d88d790ca2193c31e8d63064e0c3c443402f800a001c0008d6b23f6381c2e285d70b9619342ea80871b4e024c8bb8e0d0c4e0f0411b83a1231e2d62003c005000e02847138e03005e38cc28f81d70269093e7198e031c2a00046b786530c9a193c31c81710b4a38bc6f281af0b1e064455f41d79c6638540008d6f0ba6) (q (ReplayFast.packedGroup 6 0x37ee31a826d1bf5381629b85410a7e37e645d873f116d21561b88469059920763f2890d0a86213a3f2c5370a7a21423e8c50b0a0e20ca22bc4570a7e1b5e29c890c88af23f429b88fe803f007c4394313823a06d200fce1310020a6405384151c26221403f826f003e227c1b887b5059a10b42178441076611a470b8899115a3cf484a83130dfd08a61148e06803f09bc0f7841500fe02947878fe904ba1ca43b18e1b08ae0f7c2198435003e226c44c805906c60c441c144579e1e03e44508fcb01763d6c042806b1c42226a144c28910aa091440e42898482090c40d40a7814e0f8c03f40a780fe0954053889e845338147b480b71e39029e03f80a71ada384c442829910e6007e03f8289003e0a2c6fc8e16803f01c440080a5083a09bc2fb81ef0fa209747ad8fdd1e1e1ca4396801301761b5c34b8fcb0452226c70b8087037e0d8c3cc8e91080e22b401f801f066e115c8a842899002029470f8fdf1fd6021c0e082890fc9381e7038fca8fcb3d7c7fb8f151d2e090c10e8013007e00747eb86a9028a1f943619003066a13ac7f84e1f9c3e3d7a710c41706c60f3c1bf8e1f9f9e02ec78a40a78532029a3fec4670929029e05387fd1c3609f441f853d0a8e229c39f88a29bf31e6445647fd814e19646fc40a78ffa195405347fd800a384c3fe86630a6a37e66fc806b1c3537e603f8255113e020402c8e13110a21cc40085e10c6a09bc20e889b06c637e470b8bce9bf31e6424a88ad08820a2c37f47fd8bde17b403740a780fe0954053889f1c26221403f88731002029445087990d1a22b43a988a905160cf47f78565114d029e041808100b201fc70988850ffa01ac053887290fb111420340a784aa029c44f42879fd640440598f3c84ab0dc41fd40a788ea105c053828b050e0a2440080a51c2e226c4568fcf1d2e3fdc78a83630d0a090c076800f003a0dfc45486a90ec21b0c6fc878b068a1202053c87d014e029440283cf20223cf476d824304a921f623a8e171fd51ff642c807f1c2601bc1b683fb06a2016444287fd10eb090443d47fd8bc2105c12087fc9077003c00f91e924b11ff60f5826b0c6a1ff405282c1058a21d443e85450c46172c34087150186081c015810b036a20ea709c88500fe38447098e230532387c32b86591c41388e32e865f1c43034404080d29c3f00148998e1b0bde09fc033820f0cc638742ed843d0862103c70b8899113e229c17c9073212a095c7fb4e1d886e03dc0684e1b90e6386612088589c2f228470ac3cf1135384e708807f1c2a19647094e159c2201fc70b80811c2a034a70bce1100fe034470ac6571c27363c45546a58d4a0dfa708c0850112032a707c6e70fdd2f3e5e785ca9c1b364c1be4e0b8bc218843e68e098f2a175c2dc84c09c0f3d6c05d8f0e9c0b02c40598ef69c0702dc7904e0182de07726ffc16f027d37f6317853d0ade175c3f68df69bf714f40c185d50e4a096a6fcc3370d8537de2fc86709beb37d476a8157207537d60b4815102ce3afa6f9c53f1ba137c624f84c29bdb165c35187d29bd313ac0a24de7a3d200b26f2c69b0c45378e2a783009bc310c406946ab8a621aaa6efc6150bbd077e0f9827f041d05ce0b981de9bbb1a5c3f987790cfe159429185b30cdd376e0c1856520d537661f984949baf0c242404dd587ea125a3c6c64907921e326e9c21f1f29374624e84c09b9f0d841e4837e9b9b138433387929b870d846e14dcb8896134c2418dc98d361fca6e1c3c909a60dfc6e0c7630fdd36fe1fa8437092936f6033820e9b77142c3104db980d6083a6dbc4330cc536d621983509b67182c6d8c68905f936be2b286709b5b0d446d5c5d9076136a61b783509b4f152c3314da5897e368636887aa9b3f1a243314d9b8aa616b26ccc5d30d46166a6cad1290b9a11f26c9c6950c45363e30491289b1b105c2414d8b885a0dbc1c74d8983ea445a6c3c7610f2a12fc2de837c9b0b07d41074d8383e6359a6c0c617046d35fe1b6838c9afb04840bf4d79858a0e426bbc68d0cc51a4e34686929aeb009c04e4d6f8ba619fc2944d6d86da0e3a6b5c1f3042135a61f383509acf185c03e82369acb12b41804d63850a09826b0c42f0785357634086229ab7009c17b4d598c2e01f46a2c3e3077d343630b807d07b20efa684c2c52235341632f86590b4531d63bb8bcf8ec60dfa5e3c3470a820c6a5e1c6690ba92e961e7837f06fa016415880d5065603a41a0848496cb09e433147e788321f9a5b0c069071d2d7e03080c296270f9c2494b0585b60d42371c7250dc52c068ed8620953b07ac12f495b87d644f2445c06d0429221e3e787aa8fd7127c29447e786c610223f2c3390d851f8e32f866106411f8621783fa8fbf138433e85a881c7038c06e87de81c7038c7c380e51fd9038e07180df01ce3e2a3efc0e101be3eaa0e3c2a905a2071c01047dd874e1c2488a807a8fb702ec01647d983760a523ebc5ef0bd604a200bc0430622005c00547d19fd23ddc05b8f3a8f93167c2c147c786e20f0a3e2c55d06511f0e25785848f7f087c03947bd892e03e23dac3710856118c1e1473f8a9a1cfa001d1532332000a3d3c6870f4d06360df80ff04ae089c0c647b38962177a3d8c43b0cc51eb616083208f4f0f6c3d2c46709251e8e0e091688df709fc10642eb85d6025a0c6c6fb0319) (ReplayFast.packedGroup 6 0x38d62a48e349ed718d47b54fef8d0a3fba8d3c63d054146962ee91168347437c0d151a383ee08d28d0c3f721f1466e1ea8350a32f0f9c1b78db4a32b0f8c1de518f89fe04442a38dd0a31714fc25f5189895a153423e518583ea09dc130413382de04f207dc0fb029604ca09cc67b08dd03fe07f8138a30711a43e35181971609bc4b5517f84de25b24c0c419130145e6283850117a145de15c8df0a2eb45d48bb85410a7e32028bbd1751a72151464851758a6e14ec29c8c82a25f2a542a18cca875f0f2c1b083ae9303109c21289809c0744bc7018fcea2e710cc1c7516f8bfe17d42fd8d4ea2d314fc6f984c1093e32228b3c615095613ba8acc17503c5455e66382b919191efe00787be876b0ed4239515588fe0d4a0ebc057016601040eb41c581f607140995145883a4512353c5f10d4e19ba6f3c41f079e382a3dfc03f1bce00720ebc0d903ae1efa8a8c1dd0aae078a8a7d14f180a0f2c61c514f87920f346074dcd893a37cc2b58dcca29b151425f514b83d2438a89dc41906c60df26f2cde5090906260208188a26f0dcc2ef512f817602c478a51278d0a198a88cc42f064d44468a9802ca20b117432886d4a20715ac26f510186220bfa711c1f704c1040e20c8e228203040c0808580a1ff16043e550f7893e14e426050f5895611f2866c5d90b9a0f0276aced51d7d3a262f790cc89ef127425f44f389ee17342794e6d8be219ba735c2a905fd397603780949caf39747368e57016639aa72ed0f51cba02dc74450f5817602c472d50eb8232151c26250e780b203a404a50d78aa60ec2789c5471e25435620b836aa16b14fc77a505586c20df20a4c149029a3b4a3e1c4f50f8613da824d0b520a6412426b9054a16b435485984d92169435626d84dd21913b560a48ed4a19b09fc87550a3a26e0df2265c6050995425625584f48fb3036c3ec4f5b84f20982447c5610a3e3d6c448888f20e712bc199504180aa02dc055503584f643aa57ec0dd00ae01ea2d5c0e515f904e60df813887170b241c582f48b4f169c32a85aa960b119c34383d309260db458283baa01f174c33f8522a00719fc3bc4ff58f9a1e5425f4ff1883a18cc0f780a5224d3fbe2bd860d08253fb62f986209fd30db430b85de9fbb0b641794fcb87d645326eec49f097d16f629b84451bba16f42da852322b619ba6eec4450a6e377438d4fc98be218826e1c41f1b850c7e13a831e9f67197c32e80d09f5f12ac1d8431f8a9200ac2e98673063d369629f8565093e3694291471b882e111420246f388421c6c3794f9d8ac612842914f9b850215740d94f9587d2362a7c5c2891f0f220c7c38834905f1434280882e9f0f08fc4364f858ab6048c0da4f7785620e327b5c62f0c62225c3c488909ed3009c0bf4f5b8ad615bc4498e3b11213d663b483ac9ea33ebc10e8f9a9e77173430386051c8938de21a8e369e430d548844f1f8c02128487144cf8c1a133a78ec86d00c2205278dc41f0bca07bc1458dfa9e2704442624e1f8a76387a787c49d0bc6438a782c43108193c067878f0506123c02787c30f06223eca77fcfab04464102476ceff11c2112c4764eff8886114c47c4ef9868e1c8277bc5cf0c0a11c41664ef59bca120a774cd931b9d0fc61f8912887bb0f746c74359886a0d6271bc54f1c6d3a461458dda9cab0ae4729c5c31ca31a541be4e4d8d2a170a725c0270131392617c90ce9c8f10f41934df98a9237e2722c40f0666152c2c34e43804e0f8c71fc2d705e538f6052825c9c4f10ac7134e3b8a960cf271cc02701350d662aa83589c6f0d541934e358a8a14ec425873f109d22ce214841d116523ce3c3822904ae23ca719c11f035938be02c80d29c5b184c0c2464b88660f4c6b64573867215cc3258afc91e723cc114435986b20c9a715c49f098138a60c187869c4f119420647878f0e389c05980b71ecd389e3c38ef501623c6a150c637054200126fcc53d0a8e37e2712c2f90a45388e1b1837e9c2710b47094e2183060be48318f9d044e40d270fc49f03060be42944e1386de0fea479ce1f044e3d447c280bb1dfd205e007801c801738840058e13110a01fc14c881711550c4e13e8312902f0f946c786550cae1a2c341868904aa11bc07c8753067a23cc71188091016205c4098811088a15948514e23814a227a479cfdd1fd23fac7f68fcb1fde11ec28f88f29c43002c442807f077222ac1f286831b1d387e7e38f5701763c2a395c5d30d461652385c5570365029e33f872a803f1eec2e9400b9c26221403f80a7003e2004005870b1c3e02941dc8855113d387e03f8801050a195c1dc860f0f3210441d981e11c3e10e470b8fe31fbe3c540ca883e9c3f22841ae8899115220fc1a3802b1e252f0e2e9866b097d1e1e7868fc901763d62385c00b110a01fc70980a7003e20041378285082a195c32e85e10c6a0ee4307845f099e1e1c2b088a7114a2f0c41f400b803e221400583b990e60a2c456400b814e197433081b31c3e076c09e858b031e01fc4428e13003e20041428657072e183c42a87990822117c3c3889f01f20ee41d9859f014a229c4508e2105f60be444c84391c2e3f5c7e78ff11e2a3fec0e280db00821c2c0054e219fee3f3423f8ff4838f0cd40e34e1f814e197433081b50366078c08e8e1a9787128429e818317861492703c7e90ce1))))) (q (q (q (ReplayFast.packedGroup 6 0x4be60fb829704c14bde1fb8490a5eb182417052f39ac6134a94fc633253d4bc6015831aa5df09c43f452ed9aa2150c5604ca9883e105c6544c918232443255fc49d1be61e4c3358ce70cce1f4c90487dd073a4872545ca8b1922152455f4a8b8a82150c5454d398db21dda557cd390a8614fc5574d399a72151c55f52eb84e229ea5b2c55716c94ba62a983a2a5cf09c453a52c784e204649634cd7888a335a972c71525c716fc10352e184f6098296fc5c103d21c6c5c352dd84e229fa96dc453088a33a296cd2d91a0e10744da52d9882e108c4d5529184f24a4296bd2d517e6106c61152d5882e10845f852d3804e0bc2968d0e10c414b3e4b7841712e14b3630a829e9603178458052cb850a098a671c45319c54b2620e842318454b1e2e592c38e2a1b4410392c309854b069608c38a58b154c7d74c8f8be217cc64752958a724a52961c2b100b20d32960c42312f54afe95f898d084226d295fc429084631f2937cd3124de349a95dd2bb17e64af62148970a57710842118968a57317446d84993a572105c20e8992a573329c2118990a56f07dc133421b879a086a95ad26f22b64a82959c5470bad39560f48e549ca337743cdce510f354ac61b192af86c2337a956c11902262722934d269127d49fe139927e934f109c4d3421b8886433c3bb86d90dce086c1d644b7896e438a955c54714f54aa62a282b91c194a9e02c8206934f106420f89a6a06b18f481a52a584e229ca913d22718b14a8e20c841f18454a862b785f90cdd4a7e1b18e0c98eb0ae46c3451386c610642f886310bca47c42228c7521ca1a5c0fe87f30a26170a8d1c13b23454a761b1849f0be218c42f291f1088a1ddc34b86e70fe6079c6b19142a52f09c494b521583fa438a872c4190bca47c490a90e4a51309c4944529b804e0bd2637c419084a107c63752998ee647c294bc11924714a5629e8a76a527079c88b52918eae098a947c6d11ba14a263189288a51b0d842c05247a48e1e6a945c44b0cdd4a26212831ca50f090452546cb8d961a62942c5db222d4a0e30a8238a503182489e4e0d8bca383293fc271125949f620f8970a4f70dc493cc61700fa0efa93bc61305ae0eea8dcc3570b452d3e1208b4e863b0ae429d85e50c46172c8dc86910da20c740cc9176a4eb174c33f926ea4e7182c17e527187960f3c67152638a72498a937c4a10ade148a523c53d0a76291a936c689225949ae1ad85a2a4d309d4522526784e229ba0d2c02b034949963689176a34718548d14c819902151c2a28a8a99032abc2a48c80a4c714f429d8a88a4c300ac31186910639497e602842312d5260e4c1925f12fe10844c9525f884610a462e4983884a107c2138982a4b3496492d525d933a10a4633525b97da10a44b55259884a109c4b45257981e49569128ad6a3ab475449f525389fa3fb2928c53b249f14e45fa524d848a2802503ca0715c5492e0ed811f035d492629d85391909261629d85391309491e34a8384a48b17d46104f7184822cb27b1c24116313bf67b18f7101663bf2921c24513f1482e29d920aa483076c2d64d939b260e1291fcd23079233ba91ec61309dd48ee1b390e2a01f158480752398c62127c29c9237a2161302807c631093e14e48074b658c7a2d92443cf9d110e487291ac49b076148ce3688df0a4633724240511d8906447431051c7a38e2b8a66bc44b19ad48be2f085e315fd48b6895825ea457158c6045229848a27fa913c245141948961208b1aa38717dc59347eb8a721faa8cac07d23292e9621e87cd0faa1d8434d8ba4a36f46dc8e152238706488634a879aa43f185411a521586c60f3c8f892150eed48762808feca4370b0c7d746f98ad6140437c521984822ca290bc355092548563b1820106fd48366aa8d170c5e483263ad1f106c60f3c63a5213895647fa908c49d09f614fc5e1520f823e0e8a906d0e523e1482e2508d6ea41317e42b5866ea3f347e46655207828a05f2902c14502f547fe30384eea3fb313c2b58c46a3f709cc4b751f98ad6330a8fbc27312f947d62b2856f1989326e222844b19352c0e2b2856f160547c61b1871a99cb114c67251ed9a56111468b51eb88a63bfa6cfc5e91b3d47a64f291e584862c1a8bcd1791731478e1e78384a3c301fc04d4a9d84d62a728efc563199147762508580a3b7159428386a6a3b31b9c3d585288a27144c33751d78d2a1f547e451d584822512578c5e10bca2bc28e9c56b1bed35be3188d6ea39f0f1c17051cd8c5e175c3e68fc8a397368426051c98a6e34fa503cc51048a281a8e3c27312ed47163e68620a3872b348e0c26f127d46fe56b827312d546f61208b22969709045a551bb8a6e14e465f51b98c6214e424f8d6ea36f09ac1398954a36b090459351b39aa214fc69d51b185b20bb2881c3cf07922bd218fc429063d1e8e06f87a281e7055c0794dcd89f637323eec5f92205039607287dca2ef14e48bb43af8bea0eba8a2c26f228946be2a881ae8b7b15942de51ad885e0ca27f4c5ed1fd136fe07b8dbe8ffb1a1c3fe47db80261f6a1d2c68d07491cf62aa873c8da7013c36951ab801e47aa6b4c4331ad146a60b881249def182477b4df18a7237c2582c60f16093e7629b8f9c9b7b09fc6de4df389f637ca6e7c41f1b9d1f1e21887c69acb15346b24f8584fa3e121eec68b07b9) (ReplayFast.packedGroup 6 0x2bac13d8ae315ae0d8c1e78ad505f2111c20287770eea1d8c3c5837f22762b9402c82b1068e221c2428ae101d23ebc32e80d4880b09ec57c8a4705f2111c1e78363219e10142208ae5110e2b846fe8ad8888f0f3c2a98685088e1ddc3bc87750ec619fc3c5913b0562435c24d85cd0a4615842d184130682110424044478aa60d8c2028441250a445c7f782b103ce44ec570875f0be647721ddc4ab234907b698e800d266e2b745718ad7079e31bc2ed8ae9057e0ac486b81ec857f44ec56a875f05f24a620f6cae503032ba42de8ad48153449486c400da63a00340548c2c82031b2c28740a9a5ba4cd499085e7266e2bac13d86230d2204041b18181078e314415f8c3907924be45fe82f921d2110423c831906360de460f83bb03da02a452a41ed8bce07a478f8c4a81530aec17c85e726424cd42e5871501522de40f6920b0332081a15fd33715d64cd4080818118a20f1c1b185e72642175467386230d2e09ec15f83c926b21d5428e82f921d247c496f844119fe12a45c342bfa66e2bac99a93210baa19a413d8c7d1a620be4874926f08820eec96d418182020d8c99b8aeb0bce4cd499086230d2e1a5413d929f06fe016402e8063057e314461c932f094e06045478a5505f243a478f90cf08822aec6fe8a9e8303179c99a932106c60ac4253827b01523c7c6258faf0cba034a054c363266a4c84311869704f602bc1258b3d2666436415982f921d20f8c2208447077602a45bc86db2416060429944a783ce31ba15fc101266e2bac2f393352642188c1b1929f056217543348ce70d2e09ec15f84a726b231bc0f381f70a3a0be487491f1219e110467f8b8707c612a678f83bb1a9d129e63e8d3105f24c3493792c51a5d0afe94f93350c461a6c6958d55192648342228dd682034cdc607400da63a0404952800c839303f42998701030d003661181c910ea4cdc575827b25f207dc2f3827b0c7a30a4006835f18f230bc0fb8a73169e309a006ca85079e30a42f38aa30c461a54706837f00ba018c61782b10bce2a142ea82170966092c2f881fd0b02126c25384a90762154c08685d30d4617546738c2b001a0d1c2b287331bca19c43ec859883934cdc6014101a63a2d2c0808513265e09c4943410d8a5e1cec15f41019ac60f3c1b186330bce4cdc575827b02024cbc52686230baa090494f86970cd20ac458c91b505f243a48678441163a0f8c1dd92850aa64cea084c4ab072904061e783630c66179c13d80af04961dec52686230baa172c120929f03921a5434b869b05760acc1bf805d0dbe31bc0f3887d14ae2e0417c90e9219e11042238b5b01520f8c36d83bb0a662dec08684a903020404084487d879e18cc2228dd721c91b7e1b1887d21b22e020e4c3cf06c618cc2f386230baa090434a869719ce2cfc1bf887d0be2111402e836b0cde072436f51a585ae48f26fec3e307770b5c30991a50775358e3bd930498df09ec88b4c5d8aa643d25a7cd631bf92d2e99b8b4b265e48925a5cc5d16724cdc5248c6f16960be49ad8b4e98df317459c933714922bac13d8c6f05f230449adc5e704f6499c97f4c6f83ee179c54a8ccf04e217c42228d6306d5317699b8bec96734cdc4634aeb98de317228ec5e71926326459e92ff0bfa11140f485170a3a19ba526c241149a152429d8a52949b2ce429e8a4c949329242a4853b15292926631853d1505291e5238aeb14911bbe1b186eea6b321f43f38c9905f235526efc36321b1317662e8421082e316a62ecc5d0836329a68cc5b51c1931e62f584ab1bbd144e992827125ce4bac5368a7305f2144a551c6311a312a16551853b0a7a2a1243ec36310f92a9e553853b0a7a2a1a553cc790a922a9a9abc4690f8d4d5696e8ae6a25f44bc29b853d152d4d4e2f085f3094243fc90e53518bee17cc5a4534985864d22878c08121e14d3e20f84191a0d4d2e9a5934d965608fc505534b848a09044eb53498ab209ec9425347848a27ea98ec2c32639478e20f91e2a68b105c656531d887a4c725bdc5f10bee17cc5bd534380d2034a9a0c2f915a94cfe25085630a492be6319863115f12bee2fb85f515912bde2c284ee95e72bcc57d844315ed2bce225844515e54cde0349336a67b0be497f50bd888a15bc17c90bc95d71524575533b96522c9c7ce8b24a67317dc2fa8b1ca66f10ec13d80d2a66b18cc3188d16a6672d8c5ac8b3d16fe110c87453318c6618c4614532f84f64be2996c5f50bee2d42995c65508bd4ca62ea877321b1449e2f58553224d3be62108ef8a64f159473645bd85f216f28cdc36d23354c961388a8095172a2c29d853d0a6e2a32991c56f1ac637da976d2ed0a7a14dc5615321a64214ec29e8a8ea6432b042a48c92a63f15949658674a63b1564194531b887601a41f68390a63317c42b5850122414c5e30a813b095613c298ad31518e314ec29e8a6c95472a8c2a48c70a62b29ec2a48bf8a627112c6095311a5422fda8bdc61522f54c3e1f582e0a61b0be496592faa50b4a141d8530b86be0d421ebc36d07ae0d42984c56b0a021652983cc39260b09045905303858a4b12980c2c70651486e2ac921aa5ff105c31885d50ee6111438d85b525fb4b2c1b54cfd9a3a433c67e52e183ee4b8297dc5650a4616cc3384d198c5e18cc68c4e2f8bce172c38a8e2f040d033e02c80e9019d)) (q (ReplayFast.packedGroup 6 0x383c36543d79902456c33a41818996003428786f503020f5c6128c3f188a2fd42de873318810f5e287800d0dea06043ec84cb04f611b41eb8c3f188a2fd461282f919ae390499e43d7830200345c2913915bd0afe2de8c2483030034265850f0dea060428983d7057e178c3ec827b1ac638bc268933d0de538be26586f5001a060428983d70a1e0afc71782710e6629f2717c73315c9375e536827115a9358e3998c56857f1f6415f4517882e17543b985d70fda17ec26984f91bae145a15fc5e3154609ec6b184451c5e0afc53e8a7b05f24ad49368a78857f105c2f1827b1ca24cf42eb8c1b0fda0afa728c5e304e22b8c56c849f05f217ec1b390cf0eee1a5c37387f303ce4bca717c445082e178c5fc8a6d17de2b5424f85fb06ce09c41b590e31baf0a140f3826087af143c0c083d70e6630aa1ebc5130302003437a87d90996143c2f18aa325aa2b6c6178bf1185630a45398271023232bc2eb85d30fda19ac9509177184e0f5c601431d85f20c72629c0591697042c10946f38e66313a268c73317f50f5e34484d08303003437a84cb0a1e144c0c042bfa596134a0c0c7d9154609ec96a8b4b0de60f5c6eb84450c12162c2f1827b03022b8c15f82710bae1e2c8e7848087af178c3ec8bf118522b6c53982710232174c3358df122ee093c1588c030cae0f5a379c5e315462ffc5408c2f18a62ba417c93250de64a241588c1108760f5a5a5d2d50bc62a8c6b18caf1696375c2f1818115c6306c13885fb25f92d2e5a58a729ac72ffc6108c2f18a62ba41b38443264a43a20c0cd6304e206026fec3471bc9375e53685bd14f5358e20b85e30bae1fb4222931e833b042c1064193893e165c0c9819d2396320237ac6f507c318241f04aaf955e14dc29e853915612d2e5a592ef15b533f61fb82e096fb4c945744b4b982630a42fd85650cdd1bd631e827b087a32a400686f516fa003428784cb154618f413d843d19521bd4622913915be179c5c28cd7187e305c6208c250bf6159420b85328deb18f413d843d195200345a5827b0eaa09ec96586f49593046471746f58996143c6b186f50c7a09ec21e8ca915462b22050c44501412b262f18caf19fa2b249758c29164e105c2fe836a959332bc2f1849f0aca19d43f687ef222e17740f38ac9149629c453985fd06ce1b9a564c5e304e204642eb92c3083e105c60146f584f61d5489c8af30c7a09ec21e8ca915461bd4142826103ce2b242f18adb15c62b1c5728ad9093e1b2c1b38e0e8deb44e4579827b15461bd45714ac98bf617f456446f5893e178c56d8ac715b217f437a83670fda4a4c3e04d63a272132c2878d6315d1367e03483ef071d358e13d8755264a34e62f18aa3165a30bc6108c5303d2180c20b8367093e438a67eccaf183a29f461585fb04e24352657c445262532a62aa8d9e9903127c2924b8584e229da5c0c43107f52df655785370a7a2ac25bac41f180d2d3e2e782e0969714e45574b3f8c62442c6ee4b398c160b82577c41f082e2bba57cc4a10c02158c09884e0950b0b0498d4a579a720eb2526c38324423772443d2650b9521f608582ae8fb3498c640477b8bc648e239dc3611825147615c8e50857f0afc627400d8a1e003428984cb0a391c061218a4a857f0d1c5fc40cf8c1a117a006c00d0a26033c571400d801a033c2898ada801b0034067851315b900369a4800d019e144c574400d857e144c00642bf819e4cdc2898ad718de17442ed818115ca44f486b83c705620afa2ccc2852309144e0fa8c6e88a31dcc20342918ee6377a0e9c059041d033e0fc80ce8203112c90440cf8a3a132c13d8513019e09c441f40cf8fb2147499b88870e76293426a86070ef6486c57580cf185e135430380cf0bce2a8c54586230d2e09ec0808bff05f21bcc86782b11f5e19541278c208203179c5518a8b0c461a5c6698c9705f21c0443e8cfc819f2a8c2f38a8b0bae1fb43db86190966033c615856514e62c7c5f885fd0d960d1c3388451089e16542cc829103a6074408040cf8bce2a2c2eb87ed04f64bfc22282f9019e31943658b2e949b1cec4438aa30fb2179c99b934915162bac2ea86690ef6295c5268c2f15160d8c62685e70baa19a457c81e915092be62ea86691e3e2a165c288b5167d295e2f38aa315164cdc57585d70fda09ec52b8c270bf215bc965867094af4bfc22282f926211cee13d873b0a39221e55187d90a3a4cdc52b888724362a2c6298ca90c0e302c61480cf8bce172c3b1827b06c6111438086550cba44a41e3837f019e3bd2380c7012509221e52b933719522a8c2f3877b26922a2c2eb87ed18a630a4222888694af09ec39d4a4d98d232bc6648cd3116b0be47ce4887910e17f48fe866e910f2df49048b748fb314742658c3b26922a9c97385e70a3a09ec3178c350e761f642eb85d50fda19a44438f0508824c7c47a488784f62a9c4438bf3261a308a443c73b186d21f632a824e8fb32ce43bcc42511691cee34491170ba20bf21f0c3e105c11cce344824e8e030ac48e7929e8dbf0b0c19046cb8aca17f433746918aca14ce2eb87ed0cdd14be31786311aa9143e218827b0a1d147613d800d0a2710c4287d117095317741fd44478c62175a0f6c42117d9003600681ed15b510163e9867d09c107b60068ae7263a003499b8af103da2b745238af9266e) (q (ReplayFast.packedGroup 6 0x37d40b6816902b23ac2378c5f10de144e6068808f01a5440e77791ab1e9943fe9268c38a1cb15045804cf58be633d286ac2c905e532461388c90a19f302c1e58c1aa01f0d8c20c8450a0073f2492286209ca3114c9934e2ba5d62b8a06ac0f701a9383e24f852299bb0d8c1b08cdc9bdb46d45714d398c5e18c4667473b86c61cea654c5651bda3f22637c3f30d252bee2338fee95e70f6c34947a58d0e1e923e3c4630f8d114622885d495df009c576c3f305ed0c8615883208de317ec2fe8b588b93181c28bc68b07e1143e8b08df2863b37cc625409f86aa027a018c6030061086e1b183671949064e27d85630325060680190d8801b086c0c0800d18de07dc0fa91bd15bd086e00685c90303086c63781f703024c1c63781f515ba086e637821b063a143c0fb91b48a1f086c0c08c50863b086c63781f515c5086e10d913318de0c740fb850f250e143c0cb8c6f1c1e0c740fb81f50bc621d420b92970482187c3788b2c8a1f31bc70781f515de065c18e81f703ce21d428783cf15ad143e24f86310bc609ec71185f1088a476c5728ad706c64a7472982f9056238ac56a421b8a2e10ec287831d093e14e43188c6f03ee07d40f385dd043621d420b92870bc64b1a10dc5170a1e0c7463781f703ea086c43a45178a1e0c7463781f703ea145c20b88748a2f145c0cb850f063a31bc0fb81f510ea4a1c29c85e304e24a5c30f86f11a71145e0cb850f063a127c29c863118de07dc0fa81e70bc6060413d8aed15e62b5c71191db15ca291443a85171ca22b5421e8aef15f6178c43a83631952394a71fc2f9201d0c760c08a7f030238fc96e831d0876127c29c863118de079c2ee85e302324b0c2e584170a1e30b271fcc6f03ea38fa81ac63108364ca27b8c2b126151db63b683ac8b83170420346f1882e14e422291db0c66178c13d80af04e2175c97f933d0dfe3bd43c582fb01b6120402780ef069e193c3784de78aca379a7b1c3cd15b13d6603882328a2f18cc97f851715b1086e5638afb093e18cc2f18ad906ce086c17c8a8515a90a960dd82a495db0f348818aec9cab009c0bd47ad86ae15543d64e419eb21f2a71fc18115cd314e29c8c529c5f0f546b64ca9856232a2715c43d1951388e7b88ae895930d8c617431d801a060418e8c428d234a343c9431d83020c7461c45138aaa46e218ec18114fe143c0c081970d22144c389852f18de079c0fb8c5918a2107c61685e326aa0d8c13d849f063a438c21e85fd15922b2a18ed355185a0c745fe4e0f8bba2e026f8c617228d32a61ab832b8aaa0caa399c2b9248e45da389c5470a722b020cbc713001a065c289827b15be090497c8b228e27065c00685c98302310a253d1611ba1065e2e48a750b92144c0cb8713094e4d5c2f18c3518462b7420c8241252e2c8427e8507052e30cc2678c368e271ccc2e4c27b0a261c4c2e48ca9148a388c9434ca9852e4a1c52245c9832e1c4c25385c91951379e28381929953151c1e7841f26ae178c13d9331195209c412085d70f9a494c71185471bce133c59245c9832e107c38982970a8e32a46f382410b922c9a654c51310b121d643a8ada8e27060453f84a70e26065a110c22121c51c4e654818126ae4cd4289827b15ce314424f811904e20d8c2a3841f0bc6172c36884c305624be41f18b2b03d23c7c62587132699358e01382f2995306049ab8c2c99031dcc377429185221e4a0c9c5470bc6064c2eb85d524721edc3348597032232020cbc27b0d22144c654419383261edc3ca87a91c56065c6404ca99952388c92a4ca9852e4952389c0271c7d1a460c08c0e894f144c2538181180a32a461c8a75186a305456e85470232453c2fa8c5309fa141c6198c37099e0a5c590871303d21a42389d1b5250e172634285e31be24a5c2aa824109fa2c942bd91b8894f00342538aaf0b921f62253c27b25f2358c38983cf083e144c2f184a70b9221646f88a7114f6292c53685f506c218c424f8e549be304641388f63236a221e2f18631110d129e13d92f9079e178c2538de714e229ec5258a7d0bea0d84318849f03d2141c87f86209bcf107c2f1811904e248642838de7252e470a253c27b25f2178c5718ae515f62b64318849f0a0e0d8431087cd094e1f02389cd63083e144c2f1818104f6307c6288a7f15ce0d843188539093e09c42e586f325f22caa2e4c6850e2617246374a958a8e14e454a4d638302144c6078c0115ae29bc605914f0bea04642a38c5309fa141c6048c0d099e0a5c9124c538c4243847154a578f2a1d847158c5306fd1cce0c08c388e27155481a45c38c0607a42e146b786ce295c20344d18d6e1e4a0c0c181001a30c4268818118690c76318831c8deb15c4316845c89a30f842684691893e18c42f183610b021e4c3898df106f6081a268c50f0a72178c0c084cb0a26134434892e1050a4b5c39946918302178c29c850f0a261344318849f09964b5c37a44d18302144c265850f04f610f434884d10c164c3a654d2e715b91cce61d8c23182a2b742fd845325ce0daa268c63d1952127c2f186311876308c60a8add186e2c842fd836708a6134237acc3b1846305456e8b210bf60d9c973914a8d2318f413d843d1952144c265850f0a72178c0c086311876308c60a8add180a30dc2fd845325ce106434846f383d2180c37344d183d2) (ReplayFast.packedGroup 6 0x2c7203bc05300ed4a3e1008203251e172a9bbc1db0e7945868b084bea6eb14fc5e1c49d17852cfe29c8b3ea6e7445c14e5371997e13f46624f1d9e3a23429b7c5fd0c5e0a2c1378e06a33f36bc8cf90f6835f072c0d747b18bda0a043d851a3852e468a937c26d24dd4db66c391c4a6d7156c09190f4a077047c811c55b08f93b562a985a29d5b18342be84f0829b053476a8eac829b408c0a9814d2055408e811815f20754da61f382c89f23037406b80e11f214d9e02481b70ae14d961b6861700fa0f0288fc5f50886447a3b6c3610bf6134c22583c90ed94d8e32e8661036534361b68d0c89a310641b1849f0572453417c84d0a6c312bc82e535f8ab20e8a9aec43b0699448627d856b0bf24482785c0bb01623c2a8a7c5cf229d42b66268b9505162c92826c171045e04f2825d04b02d2058c0ac901ea097412c0a5815d2075412e8158151204505e609d8178a08f10e41c84f6d8bca109c2eb4f658a0e2cfa7abcef3209642ac26e90be9de73bcc82384d720993bce26d84d9215928ce5198ef28e33161438c85869df73bec7af80b31ed928ce7ab80b31ec928c65188a32946f02ec05b8fd094674d7451a8a3f09f628e2518d35f146e28cc2808a30946f13f42838a36a6bf1414285850d1a654d769ae8d3f0a0634d29aec4ff0a12352a9adc90110a6046443653598c521c3a900cee508023b8a39bc1950e6d007600e920103a90c0e0f7825c80e703641818072a6ab04a4092855b07614d3611f8adca6931a2c24c533d89fa138a99dc42b08ca0f0a905cb1904822b527cec42d2305373603e809a9b1b01ac10a4aed888636323d0c12115da083432f86590f4211f2576c5d10bb60bf432a847c957f09dc109478588660d6c3468b128e63009c977470386c20f2c8eb837e8d4307cc905466f8a0e14fc23bc5e31c1616cc2d89236880b0d6c57643ff80d60fb41c641df80da077a097cdcd043a04ba1ccd0811e8a0654837430b8a022afa156c33101ce0a9214ac661071d094e33e87f0849b04843ce418785ae0ef2097d1d3233e37ca083c26f0bad041625085650be218c42f082430d4210146d7932701ce041c2cb87b70f721ea43728f9d0a4a137c27081c1073a04bc0828183052a094c39841058382039c08287c107fe0ab42eb824d030d0ab61ce833708ee11743c08253a3224742083c5f10aca12843508daf264e039c20282430c6217840e881cf02a213843cf86e50f521ee47ce852526120cdc23c81050fbe0e6415683ff08ba1dfc3c2810717720a5417f824d0616175a082c253020a061e3818186880b12842b285f1195218840a88404835f127c33581af098112063c587ed09021634337512ba256101a99bca0d15d208fc59653359a7615146495333835a2062997c1710279474619a91d0a6531544256811f08f94c962bc8300a63f0fbc39a5305895e4c125b0c43b16c14c7605284f8a6270fb46c543ab86c20eaa3b5c0470ed53e5e10f821d1f2d4c46885914ca61f01bc04c530d884e0e12870c1e70b011aae6e890e11fd9008635580208d4b1a9431041af821606ba985c5791ac94c1e3b09054a60b154418052ff858a3eba97ec4eb027d49fe094812723ef09f489f515ba3ee2ba26e6c5f91b9941762a5905ca24f09fc8ad4e0f8a72383a6cfc43b1b3d1eb621c87ac934f18dc8934993934e264a934d27f24d14bce2ad920e9bbb14e46ee51af84f246ba8d6c54f235936fe3458dbe8fb701043ed4d8584ee36125e5c62f17952f963178be49b5310b46d4522f8bce48ba582c433160942d630585169e3f18c478f43258bc642d2191c3250cba0c8a0e2c21d038935de6bb800ca567178c9594dc98902372489852ef85ae0f8c17a4e098bc63822975c41b0b954b9e13e811d04191ff61ef87fc87e31a1c1f852e184fa198a1f8c60507e14b7e08584c4a5bb0fa48b952db823a0aba872c50121c94b562c485a2a46b009c03e83e3013107f62e5876306fe38340fe82b1246a438a965d2cb1aa2150464952cb8a6e14ec64a52c7848221ca6c0c07d24f217746c052c384f61e0c1315265a4ca2fc42128c02a56b002c04d52afa60e2b7294fc419253d458e8b18004a54b08cc0b7847d253b176c2e68236a53310c412a529789d2177a1c1c363070545be30a84f49a0f10ec9a14c9da5b632746834003800647ba67ad16f19e94a4e2258720a51b01a4944c0f701954a1e6fd8cf8a487490c56a528584fe0342937c1830341499620c841b17d935de31e827b1aed2f9631a863117c92f2e3198635179541762bb8300a04b409465c842118cd409620f842518f93cde2a9847c9e6719642d24f259e4a417479b819920513c967928191033e3cca792cf25032a4092931ca6f083e29d2926c25508e21032922c41f090907b620f81eca47304d4206522780a601d2912c5dd041d48362ec83fa95e3179c578520b827e37c28e5d1cb1589086e10d92af195947f61368b9c9b8337041c251f18cd214928eecad9048a27f28edd34715ad472e6aa818317d5470e23e85db0419427e863909f0cda430a8dcc28b13c946d683c909f04ae400266fcb9b05162caa64ec44b19bd326e64d8c9ca35743fc56e51a5a44e2ba26bbc4371aed45de03e8232a2b7019c10a514f8bba08d28a5c3cf1611329e03f8098993b32742298ca6a27b2e2c1458b1a9beb)))) (q (q (ReplayFast.packedGroup 6 0x237426d84d71cea3b041d386791d7900e62e685d1028a0a7c13380371c8a220448289111122136c1458eb2806f002c0a285110b1200dc01c80e509b642b2072ceaf0a3e3b0201ccec30a3e3b7201bc1451db239fc75b8ef3044e21fa002cd89000a4b3409b8039006e01c40028d8909aa000411087c3022613bc2ec84af078a0a7c10b813b04a2039477583a711b6209c28488d481cb0b4428f8ef101ca3a6a168cd711d1d094641888fd0a122432089cd8904421f0c002829f0276044a110c137007200dc0388005050a362400082210bb20f146d884af09aa245c475890f11ba0e841d483a71dd639a474c8ecb066a0aa428f82f901ba0ff477888bf09ca0d6475e88f7037e20dc6e44221800a362427a822109de158482e8db11b1204dc5518039000a0a14480891711d6243c2f18539272e23dc222841707ae19d474c87ed0bae09a41289117112904de0028d89026e103416686610bba4dca09bcd89000a04dc31d813508e21714330840b0c260b442ed937285a313d42ef822184560a7a09bc42b07f6173c2ec84ef09ea0a7c09d939702271d4c32a82fd120203fe41a8509122500de6c484d5000203fc01b8e591cfe00e41fc8e13022611c421583fb0b9e176427781371cf60b249cb8e370b0904de154833506220882089ce1307f239fc15483351cb20e5c1b882d50fc21d041648bb9220239ea01cc0371b1211bc239861300720f6c17f90d480730db41e983c0806f00146c484d50002044c1cb83b7076604dc237868b08ea23ac16882ff21aa0dd41a88d6d071643bc01b8e671d463a5c0598783102900de1e8876f0d9245ac37682d323a200e401b8e951cca3a84078c0b301e10bfe1aa82f485a3197421a84330ea2100c48741379c261f8486a411380fe11c4239822f085648348b740ff800a362407f8e8f1d8e39dc765840105fd03fe0028d8902260bfc07f8e651cb6100473440ff9b12001400080ff1d2a3bac19d80e1053e135410b8615045e13cc38c8eb702b206fc09b8043008a1e4476840ff9b12001417f800105a20be407f807f0c2a08bc279916f0e3212bc6d8890e81ff03fc17fc29f0c2a08bc279916f0e3217641668db111d503fe154833509aa0e5c07f82d485a300041548335000a362426a82ff05a203fe3a3915d053e085c11780ff1d1a100475e42ff85520cd4110411389aa00047398e851cfe100419d82a910de070c0db8e871cf2044c110c74d05fd044e7428e7f1ce6100472c830f1d02167c089822111d521be73f82a91ce6038419d84011cb2135441b8e8110de0c1417f83070622044c9cc8e7a90df0cec3a6c7090e99044e3038e7f1cb20c1c1888e7b059217244ad835c800b362400088ab0226001241bc04523251c268c882d08d1711bc1ee847281cb037402b83a70e1201d63a2911300e90016303800509aa0bf432a86570cb21a2c34487510ea604d413191ff09e6103400585d9027a0f14336816f036603947618edd1d9e163c3ab40e580160394456889d11da3bac74c8ef104ae223a072ce8f1d8e39dc7658057043e0392336c17f036a0782089c607000a4adc17e8e7d0caa195c32c868b0d121d443a9813503c647fc0d985db024e083446b8ec31d963b3433681291206225c41b886f02263a2c12b8ea69cfb04ec27a85db0469398e13c82629b13132c4554d7384ee36226b8c05701ca3b2a46bc1ad0eae235c28488fd1096060c44648d790624ccc0c1881e8eaf2144486818311250886110840c8807234448088bf05920ae417c8ee0844310ac709842f03370d7416482f08003066c00082210cba197c6b88403053a1d5c6b844039d26183420188d711d619ec9004d719d263b1476b826304ae225246bcec51dc63b9c277851f095e243a201c60d10aa10341fd84030bb219ec2774221833600044808ec51dc61d44487849f0a72147c77388d71cc623dc11088eb1c26215446884030cf6103421788bf27324e52201ce931d8a3b5c12b8895256e220c03f821f1cf908867498ec51dc635c46b984172402100c33d8ed704ae225495b826304ce220c13481e70441398e71388eb05f23c8445f48d79d8a3b8c28f8ee71dca4e5c3a940019d263b1477180010c0e132c17e86550cae1a2c34487510ea604d47739201081a4e420cdc8d7271e398c7628ee3120213fc27d883512264e4c9cb8ee50f12243c0cd8edf05e20c441ab88be8337240429c82b127324ddc16083570aaa214c46882f52232066c1e3929f11d54e6645f82c905f2384c475539786b60d6417a936905e13b9648b8901000223dc772813508de10bc70988bf059223449cac2b91dbd3b967498ee52402112c47588dd06e20b329c9ce930002195c342868d026a103490088eaa71f3a4c7628ee30002132c9c782fd0caa195c34586890ea604d42068ee7067a48049c8c51f11cd4e3e79d860b0b12051475acee709b23ad246bc90907ee1cd448582e1092e1824478847111ae112c772538d8e7e3b147718ee70a3e243c9098904a483196432f9240a71715641d85389823a449a9c3c6310a7610a42eb538592f225f48e98974a7074b446ee52cf933a107c4da49958846107c4ca42598c6e0962964d2c9259d4e0613c81b4a6ff09d421185d69aeb0f8c6ba537b80fa4dea9bec2b91bb94dee1f180968cb704b40bb45c58cb6171409a53798482) (ReplayFast.packedGroup 6 0x20043c387af9ae622143d7873f1f0a0ecc45347af9ae6221441b87c3107e4d843d748479002229c44f88990f22221241bc0010fa22026410850b11451f462ab83128f23060c3c847c38002229427e88a28f47227c400883f1ae61e8c44287af8306229a3d1cd7311321e460158f311e1a0be40528890878b0d5c1e247819ae609bc442476f9c063bea38cc71910121d1c20d87ad10051d1e3a384270852108c457874d86b2231a3a3c805084a107c401835910151c66211841d11660d64470423d90621cfc41640bb847a1c647e680bb1e211c6611e8f5c8e130b146d58d688e0f203c90d8803083610944048e1310091bb629a875108ad1b8630f80008dbb0b14364835d1f5e46c2364c43926011ad600088e90a0e238a345c001117a141c45b4679858a466a33ac43307ce35e2336c6330c6a2222304c2c10651181600088190a1614144258c5d109917161358271107916f600088b70a16208a1ebc3d7025115d66fc8e3514d9145e00088a30a0e22a227ac001111a141c44944f389fa141c483448980022454283890288c3000442885071095100e1fe882d0a1a23fa1fec7d100010f5e0ed812a87a31a1428943c585860c8a1e0c685258a154c16d85a2876f4934166865d062317642074001800222aa17fc41f064e0ca41a082b12145000600092f707c20b6215fc6550cb206d20e3c11d03c105d60e0871082db1a342bd926a82d715443a840ad8aba43b203ac1db24821c2a000c0ad000222ac0f9860b24e62ce417f82370cb2021489f4001815a35cc442816d015a05ac000801b115622946b98299028a132c0bd817d0772047418881e10d120bf43048f3b057e11cc2c48f5700ea43442008175108d05ae0568d7302da051c000801b09aa22ac303816b09960bf409d86550cb21a243a8866d023a229c442829f0772071c1d9c183107d071e797800f007e418c0e39060875349bc0c191f10e0d02b600080ad11550e2e09d817c867714fc29b89010e7e243a188cfe709b63f52056c01b0996039445680ad110a0a74005887306220a2c3038609057e0514239889d23d6227a188c2e105fa0fd41f786570cb244e407c8e5c815b0c4414f80ac86230bfc95b416d82da0002182c1b3035b156c09481ac85ff182c26582fd053a19643aa416d82da20820b5c4cb0c0e36c43e1415b82b605ac0b2901e85ab020c043878685a31564161832882eb22240c188e680eb01d426c84d72065044e0fb80050b123ccc88b4075a0e2136c81b403983ee099201bc0b71e3100061108000805307440c18f2d20b20c44187905705ce416a000c001007200a42558113006e40ec731813d00e900de0f0803718ba04cc03a411389560a6401b903b027a425430388aa806f078426782d1115500a66c481130532000401c81750e7e162401480372719044e089803903c20b5445592b904cd044e17f80011f0a00e40ba873f03c63e1c34482fd0c0a044c2c4802927190bfe000855b007205d439f903b023e076c2ed85cd036a160c13286590532117c01488a482eb05d42ad82ff2076047c2e681b50cb20bf445542ff82ea156c7c2873f03c63e1c265868907ee36c496a8d950b9a0b9c9aa417583ba05d40f0855308fa17346d888aa807300e416acd89053d01d684a860d053d00e603a80008053000439f8589028a3ad401c802885a31cfc909926d0b0900de000873f006e00e4482802989b600a203ac8ab015a01d444240ad84ce098c2e8865905f901d639f88a710e602b441f818305a2195403a42d1907e1cfc45382d10d061a2445688a90ea63a42168c73f114e20fc0c18075914e132c17e88ad0c0e0a2c03a88a4815b21cc7c28e3310b208fc41040018002088445580ad04a31a248d042278cbe034a056c4cb234e009c09e83f705a21a2c128868b07ee145c3e187192252195432b833d044e02b2168c2bf0a2e44a432b9238857f173c77b82a988560fea128c5cf059a3cec303849721f202b432a8657044f1ad419340ad8afe02b2110c8ab01cb182c67e40ad815a039445b84fb11790396072891511ea243485e88e881cb13ec48188ef057e23f2056c90711e2241448588e50b7a22e203ac5890ade41aa01ec5a722a2168a002c297256d000600288a50002228c27d88ab0c1636c44544001800a0004089803d0052136c4524029828a3abc74680290b1239142ed829f1d66099c12b88848053051475b83351cbe3a3475780e51d82135c4848905067a19542a8854f2252213445c829f00ea00ac01487a31d6500f60a28665007a02b47578eb701ca3b0419a82a909ae070c2ba87090f5d00f601e80ad89b602b209bc045061e0d3a056c4cb121101d6746805500ae39bc0428e74807b0514746803d1cea01d402a8e6f010a1cd44554075828a00f473a807f072e002c1258e8d1d6e01d433d8ebd080203841104075828a00f473a800b1ae6098c1338e630cbe176c095840f1d4a160c6d8935a807b051475b82a9066a397c7468eaf0cca015c06e81371d7a19ec75981c104ae01d41cb83a11d76089c23583f9015a1b8436e803d0ae20c1402180450a223ac43e48eb8844f12242458eb91d3a011405987a280eb3a3406e80571d6e01d48e842219d6e0aa419a8e8d015a47cc36d41379d1a037475b82a9066a0e9c200846123e61e02089c14500721814307890900fe)) (q (ReplayFast.packedGroup 6 0x42f085d3019a200444c87af03490e0601780010a2e3e140f088a90a1a0bfe41080271af907f66b98781032f1ffc13687f881a30344244889e81a300bc00080d10cba10bc17f86b511d204841fe40d185a2145a017c001005e01640cb805d00de3ecc44f843101a209541fd82690cb209ec140835f0bb2103c1c081e1103a07f488c8329013e12a4168812b08c20b9479241fd8002187c207868b000217840fe886b0916141c15883b110c907f600085e10c36145c44d8899084a07f21c0c06f08620fec2ec85cf01a20a0413d86591e0a18ec7d98001091215d41c0840318de04d42bd84cf0b4a13c414c813b03b90e06037843101a209ec7b583fb0bb20d7c13482551f66016415882c908fa042c1c083c70d2612a21c0c52109ea1c5c34a8381113514862f0848a89eb081c0f588848917217442d84251b25100e1d887c287fb143441442ff80021ad447490f50a0223920cbc02f0002023c040819705fe01bc70988610d6a23a428685011052239416284ab2236090486d887a85ff065c017805901ee0324034889f1e0a09541fd84410bb2145c1688001095203a42f083fd1152143427a88a11136107c89a8062832f00bc074800105fe03dc0648069018e100c44f84891e0a0954926844109521e240cb88591ed615d400085c50a41100e362870b07ae269c926889e85ff00bc037805d9c26227a017c02f113e017407c82ff0806017424585751c2603a40008f0508623784220825504d209ec2548f6b0a4322842f081ed1de9122e07c82811bc1017620182ff0c76000407b868d1c4e1ed4215840d07f6123424585c70bb206f402e85350aea16b433192d503b606a462e85bd0903151429d88fc80bb017442c8e130592226c451889d1132200415c83cb00c23de2141c62f0c62244202ec3fb0bb2171c20684411c261d1c31d855308fa366c33181a904d20a0c02e82850dfe22b2201c8a905fe0ff439f8e131c0a100c290825510aa0dc494c84150b0a0b3422083bb0002140443388cb120a23c4485880f0c620f3c2f8848104e63db2290c0011c26100c25482ff1c0a0ff439f80e90bc2148435688cd118e22bc31886db884237f2356c5e111421cfc074841f01f23c146f0844104f63bd4345c6350c622242290c2691bc203e227ace050e7e217c46c88d31162209c3188421068e40ec6f28271108912a625483cb079e234a254c8c3079a231a201c2ff07fa1cfc71387b508561614206848d0916100c01382f505b24c5c65344038002143441043fd9c26000416483fd08560fcc206848d05ee009c20143fd8d16384c27a842510de1bb416480e9000217841ae83fd07f60b3432e843108821d44254850710d623d4409890d079e120c13993870f1512a621285e110ca23fc477880d11fa0d1c1e782730c6237921fec00110de0ff443288ff0a1a20b401382f70112436c8de43fd8002141c1fe886b004e0bdc04490db24310bfe70980010fc210bc1af8371081a110424484a922320ca41aa82c309ea148417f88f50a0e23ba290cca30a0e49c2254c4890ab2145a244c55506ae4462077c347090900be44f802f01de216439f80cb1c261d1c0008801114e226c3c380bb04e6018428d851f1dfa187c39f88a70c62384c44d855300021784244884f2589122639f88a70c62384c44d85e1114a16242f98855113a0d840fe423d83b638ca08bce13100a0f2c1e788070f6a202a077c0cb1002384c077885900c2226a077c859005e213405d87870196384c3a380010a36147c07788c90482142c27e8877104a232c09d802702fa0f5c0bd40ef8c6209cc2f08f6d0c461fb434a80ef04aa21541b887b5085e0b342208e6d1182240c47c82b923c503be44e806386c20f2c1bf402f9c26032c00085e1005e21bc24484f50dda018c2838865101a23f413980610f0e02ec21386310a3e188c77e86950b0a389c42a88ef1b9e2352031c0cb0bc221ac486881304e6018431887870176109c031402f9c26032c00085e10e7e00bc435890d1026233c13986310f0e02ec03084270a36018e28f8efd0b0a389c42a88f51dd2236a017c73f1c26032c0008501005e160c40789051196219c3c380bb0a3e018477e402f8e7e229c7098001019600bc40080bb0f0e1cfc28f8859110a226c0308efd04821614002887280bb098c1338661095100be25580010a02143439f8e130196178431a823d10221fec40287f70e0e14dc0f5826b2076175401387f90e4a060c6fd8a9d01be045c031805d01561b6c01786ad0dd2008c74f8e61008203ba08bc5e10b961c541038f671ce2045c3b5423d8c6a12ac000850d0966384c2f0826f0f0e21a4290823d104a21fc29b8061084e156c7d7861f109f0ac46c9452183d61e1c137863500021cfc70985e1207620742908183119a018421386230c3e1a546ba837f06c22362290c81d01761e1c70980010bc2213c421851f0a4201842138efd0b0a186c42a90e306c22112434c73f10d2206c81d8183107121fe06587f7103238a411e4109858a0422364c5590d911d5e06588130eae1e1a27ac001119e141c46444899c2621bc37680010bc21d440b590730cba197c2a784610ac215f420683fb0d16122422085dd0c5e39b488b87ed09ea09b42eb8429084a2012437c00109e713cc47f850111f513ce2798000909b1f0c9b088a69097) (q (ReplayFast.packedGroup 6 0x3360a6816102ca053c758407582aa3a92017c42708523182000c10900ea03340b68263031e0004452888506323172000c0cd04c6063c0ee8001021201d40b685530e7e00bc31983f9049609b445388a50a7a4b1408982b1053a071c13383b9074a0b141b181a11c19098e084807502da098c1e088a5110a044c94843c1819a0424302883d063335cc092426382da01d413185210a760c62131c07507661cfc13188a6876709ac41f8f8510b1098e0b680750212098c08988a484c722b401781090002071c31985e10baa1dcc0b6807504c602941338363107e0c6440082f90502387438d88a084c7098c133c8a52606226a131cddf0631061e29d903482db00042828821019b05b4084818706b6033403a86851daa158411e83c50aea00bc0e3873f00021784133826282db04240c38075019a05b41f9802706b60bd416c858d047a07f493442678c66175433488a71132128471242638212061c066807502da22920c3c10900ea033408988a5021201d411e883f021201d40668113004e0f1411e873f005e0fe40c3889b058a0fb486b931b1fba176c1c0919b0cc2445a0c3c0750e7e229c25088a1000217cc084823d078a15d401781c70c6617841b183cf030e1eac33f87630dce174c1bf81e704d2164c02c820f0805061e4508001079e00bc1b1807502120f1444c873f114e0be425080cd022608f42ba81c70d0a18cc2f085230a52158426c81831daa22141a085930a4e00146f28bcf10020514785416d8aa605b2089c4ab0af618341e084ee819b00040848075047a154c39f802f0c660fe42f083c5004e071c0c382630aea145c133863d0b26149c3aa81f70ba601bc32c80cd246a0dcc41f8c7902264b540e583b30746042c0d388990056200228bc07502120f1411e8575005e0fe4013818704c6071c00085530e7e18cc2f08121224e43cc8e181fd1ad6317415886590c46016496a869506820e0c42188af063e2012133c07502120f1411e857504ce100e2a98269249616f2133c29d005e0fe40848075004e061c13183c50aa61cfc37084030562435c96283a30bb617346b382371fba384408f838084c70b141f68517258a01f47ee41a1878e11bc6c084a8830f00bc084802700ea0f14000855307f2098c005848b0a2e068471983a50aea16f4133920707f211bc96282b10806061c2544403a53e226a133c027091618641e39207258a0ac494f9256834300bc0848075004e098c24581c7078a000439f86330396076c2ba85bd107e06840858266834317842e980cd03423864201458d81ee10dc57945178aa60b141f6870921ae4b14179846f220e0b62245c12104cf31749024263853e009c2a9873f1ae6398c293826704c617442ed8659076211f4162806f091605bc1d992d5212a4bbc16e8ca687670d6c1d9448b804e154c1d28d9b076703e4172809c80eb01d441f80011146142c4108075076607e409588a3000213f4452802702f604ec96343b38766216401781090002228c0e3807509fa0fe46b988a5109a4d841dc81f3228204ec30a8381046a451c1ac829d08d63fba1dcc8850bc221cc14c81ef099e0ee46fd43b39012000217fc43701ee31ba0e3c3f90832105c38c81c70f5a01a494492d6838f1d3493240d180da034203ac1090aae0004451850b005e0fe42f08821109a076c03a870b074a0d5c134865925ae226471f85a482fb05f40e3817a8213145c454802f0916106c39f8109103a18cc00085e10a420be417f85d70baa1fb433483b30b1a4adc002828525f622b22c6cd7310b24b1c000452784f616321d9c001005e0424245841b0a420bfc442873f103a18cc2f085d50cd207841d9802f05f2149c2c7905885ff000428681090e7e164c2de81e105fd16f62e2885704da20e22c9c2691ae649a42c6ce1d0019148639f88a68917122c45444f585864e2a245c0010a020c62244c2c326bd0c6644c921b11490426084873f005e0fe4000855b0912047c81d81b521ea0e8c24d826905620b0c932848b063222f428088b889170004486850112090c66000802f0c66178417c853b0baa174c33486730a460c642c688a8891300042ad8f8502121cfc017863307f217840f184890366486c7d7826905024994158848b09ea0be429d85d30ce60c64454806f000214342c988250fee206c0308f7489eb0004486850d1061122e00088bd0a1a208a244c00107fb20bc4198505120d042624483fd0d921cfc0178633000217842ba8859113220fc45488a704e2106c17c810907da0b142e9931b1ab619cc400834125e104260008125021220ba244c6c90ab61c241f682c506ba1b746ad919b03c64d8a1fec6c90e7e00bc1fc8d731f0a01ac0688381908e20fa068c27f0876034a017c05d005e0e040688f85106d069620a87470347019c06940d1907e000401780d11ae60e047b5857507fa07f40d281cb0e8e178444c880100561ebc0d14461810231ba201c881030621c21fec27f00ce378444f41a581a215d40178d7307023dac0008747034a178444f889b110a389c3da842b053a22b444e840d07f6172c2f88361079611042e785dd0db20eb437f8071046e0ee20d2c801114200bc06883810002069408583fd01f2226c44c884b0f5e0f3c0158f2d1e4a0584048817f10410ff67b48604834b20fc01780d107021d1c6b98f6b0aea) (ReplayFast.packedGroup 6 0x34c47f18feb037609f432c8d8f001e3e2c52688b1028e3fac140818f003a3f3c3b280871ffe3e2422a8f150086075434e85aa803b036c6f3400f84f2063c14c8fe31e2a3a5c7f581670086003c0dd801c815736dc0558de511120a0413e80e307be11d41cb800100de430c7c18fc12176100419b8a90815702ac1ef8de508ea0e5c13c865f1b560a648839279081e038414e872f0f92167c86d81e281c342248418dfd1f4502ae32c83df0cc2379424a888908ea09e46d580ab000242ea055c3971c0602ac7df80e108020cdc22e877f0c5a45b49b38e83011a3d4c8208f0681570e5c1de8e03036e197c883840f1a620a0413e818f01ba256c36686d522264664328845d0156062c9b382e31dd9062e17d818b014a2042055c95b0d9a45b406e805701562314430806f00c23e02701d0771f3e37f60708401066e44144ad445d88020cdc22e4de7809a07549ac80f49b4f369c4be4de5891a22241ef828104fa36dc6f0c06f012d36de13c8daa911309e44448dab80fa002a444c3df1b2a1964444848d05ce026a6d3c28b1289205e01f8816800702cc06b8041000536561b68db49b27109c92d4d89868249026becacd0dfa2b1a6bcc421085226ca6b8c5e50bce2b5a4e9c5e50bce274a5d1d25f084e49f25cfcb9f079e2e8a6b6c6612305358e12090fa9ac3363c6af46d78dae31026afd20b17f9357617282db2199351e32c824e86730ce46224d3186e219841fd4d038516134a5adc5f70be22d6a5c3c6f10c062e1a46dcc9d1a3d03c606b80f0866712bc199488988662222447c54511b5030613980c08bf317e444748d9886a23620c2c61303090026027800882c3013c0b04cf58bf64a2a39bc0430e6d092e2f9824a99bf14fc8904aed884e2bb2654c3351cd51d2e197874a8e33157438c422f845e0a622bcc6850af131d62758582876709b41d94c6f8cf616125e3c4af1d5907161ec93648297052c0e24bc58a964c9255fc619157d1e3e2a6878e96bf17cc8724b4b8bca394a28ec5390a392be63178de6910f15144434af38bc247320c9c63103251cce21287328de7179c3794aed84e62d7a55fc5f119e9027e21a809e955710845e34a91a20a489a526c8751859270e06c80f481e30104078495b81ba467236fc4350ab20d5436f47bd8f7a478248ac299099d244621082b9079e4db2486c06b1c5d242e20f8d191065241e21d8069120b0fb46bc40ef884203ba481c3410b3523ee24e86b509f6488440348f9889637223d8c5570f61043624e84a5021923d62f984fd0a8e2c0227cc4f9016a2bb2478cb010c4216e47fa48ef85b20bd2414c541105123a62f28bce91cf390431048e3886a0962228c41d014a1142470c11f0911236e2128c7491b30fcc90b488987d2222246bc2750a86172a444c64b06da22246da480b8bda202a469c5371951230e030930c8183018421380c09183347405289c291732b94594824118a922de45b8d4b0ade354245bc5650ad6351a458ce2318b1224e6a78d570ac63552448c5392555223e250856f09c122364b9853f12f119de32b8655081e0cf42ec86770785069e13a802b0852437c0d343338afa0cca444c49321e21252440c50315f121ee0f5826b040d21de220927890e304fc11c418185f20604291486f814a0c0a435c6970eea188c3c580bd090521a6234927a872715341c9486786ee438a432c63503de1f0242fc46906e2358242ec4792411216e3cb85d90fc1215e0c18a9c8d6b0f2435a484f86de1f82256c4ad0f2d17068a187ed0e4e1dd42e0825c909b09d453a484b84ea09bc53448478bca364a422cf011f61041e31a810688230a6420846e983061ba241ec5cb0b7212fa292c2b91499029e29280a704b520ee1378d5d228920e60f38b4a830b0f8c0c24837993a34c2419c3cf160120be2a8938090530d1c2ca481b87c6358a406c5550d1a4372405c68d1b6d15e62bc845e901318e46d3480785724532402c5b50b62109c5e747fb83e6359c157829c8f8711f432f879c8f5f07cc6f847ab85ae42523c3c1f325cd067e0cf8f391e4e064479a478186aa43f23b5ccd90896340a3a6c5cf0bba08da38dc2b127051c6631d842f0e0d1c5e13a854924c11c1e2f792e08dd314dc99f46e18582411a1c6c2c5071a176486b46dd830607bc145826d04b51b161e586b48d770ac496f46b586c20ae4212837c8d5b4b3c213842319711a7e9a7934519711a4e31985e5201d186e2ae8e468c0b176c2e682348753150c2b184a10751171e2ad811f21e9067e0cf905f033240aa0cfc19f032a409a2e2c59f03c1163630a82368a5307d455f4009865e03641d08008872712b41c944e789ce13b42ef407b80f644548e8452789ca4a5a290c171027d145e0b881268807162c8ac414f8c62053a1ebd1fd15010f062a3854515210ee61f18e38869f30c41e78c0686732c8c1458b928633292c52c828b15010b3e66f8c5884cf44f41e7826396420a2c5c8424b893a4cf20e3cc1118760f3c62c416d958a2aac1e78a9a82cb29bc53a83cf14fd053e31986351789000e0e1851f0672000a016c045061e0cb40a7802c80f303641d0807882c30cbc8aa415b807e20ea0aac3d70369053e35d834e8013357c34f8009059d05367cb8efe819b107c211892080eb0534066815b00ea0534066815b1d5104264e892ad1405)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21dc80e808d05be222689f865f076121de0b8813d2352401c7a780b3228220022c6cdff010616321c4c38906e51fce1ad82ec8fcf18cc20d93748f9310941e58b5e8f4b2b5413989688f17108495e477f8c5e18d45f5477d994634bc67d83c919a11d9e13e811d04291d966bc898b084631ea291cce31a490c5618a83090a451d762f6875c8e5b42a4836851f214d1ca67e0847f1f791c3e1118fac877f09ac495437186e20efa371d25d084e10944c646e184ea2972366d0751e96065484346519a9e355c27d8d428c5b27744f083cf13b1170645b88928b5b109415c9247100d16ae1ce839f1f4d146e2e885db09e1146628c8c850a922aca28cc5470a8a2a3a0c0c367014a060223ec3ed0dc1003e6a3800f115511ee29f8f0e88bb18cc31a8ace87bb178c29f8106877b178c59f40e186c6029431a8693179e11ec41d40c380fa1172060c9470a8a253a007c00f0502030433080c301c24b1a08dc3470b3503861ea919b038a03e416f8dcc8187030c2d580c1048a003c69882812592038431a83bd0c32178413e865902360f744b5925713f6301c02180e9107614fc2a28c0d26ee2fb21eec11b01820914120800f1a620a0496480e10c6a0ef430c85e104fa19641348363079e0f745e787670ec21af43c5847d01d20f8c0218f8b164614fc2a28b2926ee3582021c3e3008511f61409145090a24746c4888c82370304122800f1a620a0496480e10c6a0ef42f0827d0cb209a443a8c25180627fc1e7802707c63734074811b0a7e1514615937717e1046e5e78ef506be21da061c00f1a620a0496485ab01c218d406083bd0cc2197c13482450cf2030c60189ff079e4ca490788e118520ac45f8853b108d030e330827d018219e4122800f1a620a0496485ab01c207ac31a83bd04d2063c08d80a50185046e140865f12d60cdc48e8363023e11f2061c2450c32030c394872d0ec61a041ee914524ae14644fd40c3848a12cc0f586350bc2097454e81c111360d8c1e783dd179e1d9c3b186bd0eee1f9c35f80c30a3621ec00a811a8b57003c450451987c6009c0748dcc88bb436c0c2445580de48d21eec3cf02050ee603e83b8877b003c140827d08aa11741de851907ba24fa28cc0590c3216ac1e7851887bb0f7407483bd00b24dea1eec27d001e11541ee8d3105022b6c05283e301f23f3a2d5d23523550ef613e8455077a2b1a28cd23523b511f61d190f508fa0ac44ba849b0be62d2a22ac3bd05021154030894500c2016412292351239115622a845d8cc201647174455877a016458d9235268d101e32c865f0b590f7613c82810cc209f402c8955159a01847178b8a877b0164007828104fa085c30c8f8b01f235d21c9c2c307250cde4b883cf12d50c36307846708210c0e16b81c485f7016491a4229853a36020eac2291029062e2b285370e55010e03e8de0801f0bec060824503aa003c1e380431b2a0ac469882810cbe09a4400889f1042103c20e818b2076228a17dc3dd11550756060827900860f7458285db11560a746b392c68317179c30f8b3f114d030613e88588087226c1ee827904fa0a04698800f0086227c1e38659031e23646d580c082d32cb41218a0c81831964330849306b6197c1de910705b60b5c1d880c10e5e103c2c140c1883218cc2f286610cb2125407484930682197c134840f22ea188c2e986810d2e1a8c0b480c112fa25ec4bc930912e9030605280c082d32e7487d8b9926122e52060c0c10fce4d04571404388ce1104698828104f209a4021816912fa2e746178c11014a0d541ad8bff18ae150434941699a62227c1408169083a10644b5416982d20d8c44d416981c209f432c824f15e234c413c846717961104140865f04d205a46078ad712d617c40f580a508a2101c3bb877d0d2e1b9c36087f309362a7473685190ac20c04605416981c209f432c824f15e209e423380431a622f2c220828104d2063c0b4835b18aa25e457280a508a207ac03085c1080e0d5414687770efa2fec38a86bd0d8243a42a2820715da2a7400a8245023505a6698827908ce2f2c22083551c0a0a0413484511001038613c88848157109c052836301c5010e233800f078e09f432c80ab0086363c45840438cb202ac00783c70cc212640748d31050209f40c7804307ba0382071d12b0605038613490fb12f62b9c6168c0f1656029406086e30df9010e07484411a620a0413e827904d2063c30c8a4d24ae010c8ea841906c602942e0840705161df456386bd018102ae13e8659049e2bc413c846700fa19842208d310cbe09a414e929d064e227c44d8899081e0d8c87488a6801f34c414082790cc2196432f826907be003c3d2824f00022004442889f115622b488488b3014a2bcc44c8ffb061a3fda021cb071ac62b3200ecda712a9003e13c8d3105020f7c13e865904d2063c44480ab1b8a371c00781a91fbe3c547e980151b1e007414c8f8b149a495c3cc8feb028e076c20c83631162070445c8043179e175410187251af9010e29f8537023500761ef807d1bc201f43b283bd05c64c3a007c0ab11120f7c23a8fe3001e00740db8fde803b01f47c48217072e0a0413e818f003a3a5c07180e100863c52070c0e103a9038e0b4900081c31c34387917d0c5201dc4e18f5f011a3f3a00ec07d00364c3a007c3df04f202ac23a82990f32) (ReplayFast.packedGroup 6 0x2bcc8d240178ab243d2004c88924fd000e0b8813f02e2005c0468029024e01042ab800900aa082c104806b09aa037c0168059000601c4000816b1ae61c2c997858d053a085c30a857b07a21a142d182e306b613bc24d90cd009a012c85b90bf00664072026c001121e233447e88bb095216b2025c0010e5a012c2548901117e0ae4468404b800241e428f90ba8083012c001807102e2002402a932f009a00a4093801700ce01ac08580f1052e0ccc02088a30f8a200444c889b110a229c6c980d881e3037402640e18bea17c461040dd9ae60a72014c171027a0024962817100aa048c0b98017011a3ebc033921b0a9a037c0018071009a038497e82e3000235cc43b802901e222a40008591060a0372078d00d1e7202cc7f240298ff2204440987f70ffe00a440140e19f5e197432a854d258a486c176916706ba31bc6ec40df8122005a06ec58f0b22406206dc66709c5005e0b88017027d036613788868197178c2f28cc0817717d45ad40578aae0e92029c3e708660e42020c0090cba4d8c7d78516807b00f41d3839f211900f684783a1213900ee58e8c1f048627f200bc00902e2005a001c00902e2000c0418521002f010402a400382e204fc004817100aa032c00b81710012015409e822b00764504046800305c6000419180531e123e4c02b8f8c8007459c0938001031e3f147848f931f763e840018f8c802f03640b8800900aa00f427584e905da4cbc0f980bb0076023400b8faf24361e3c32a865d06ba31bc24a401789d202ec275812703c6063c000816b1f1a3ed47d28f091f6e3eec7d08c6f1f220cd40db801681b305c400480550122010601d81f3027900f60048171007a024429092c524fe04f201ec00902e200f41718041219a4d5486b812704fa0364350814081b348f42cf870a8083002401e82e300820d6c1ab81710a420154962812704fa155c06c813d046208ac238913f1b7a01ac385859f0b42458c27787070bb20b3421f40d982e200242908055019704f4026c615017501060b8813f0cca162c0b884d5258a133c2bd813d045601340008fa11f1a3f147848f931f76070c06b80410ae500f6004817105da4bf42d38dff0266015496284ed024e02ec01c8743007902ee0f98236816f0d9c601407b84de038203cc41d180501de1378b070a2a2792039cb231886090c5014065923a2514121897a80ab04a4255935480a73c044228f03062e3ee201dc03b041e197c7d740518aba1e02004c0010011013e1e583cf144501360b8808d0077049c094827d041d00d61218b28805b124407281408027275c4f2828b141900261738009006a00b47de8ffd02e20b9c0439019209a426c06d8f7f1e9602c402a80410026019411d8188805b00249978893058a05c401d813f09aa00b416f82e9001200d4026832f05ce368c0278f551f763e947d08f8d1e12461c0288013032a02dc8888740809f05c4997813f09aa1f5c043904d00fa08b4065852706e60fe403b8073201a421483f804f0382014a03bc2d5100101ce028832f036e014c80b8ff90ee202ec8b24053865e461c3a0919117721a64654830f1e82037c78b403b82e24cbc01d813e805b00d402980091c02063c2018073010e3d547848fbb00263e3405b802c80e73dbc7919017002628dc016405382660024700818f1bfe00ec26a82df05d200d4026832f009e45642c5857b00a605841a986d31f82430c23a807d08e1014e3ad87592322454c8c38f7d0fb63d22026c2e7215e42c47bd8fb7010e413480a9091009e11fc06d80f50dd618a48a9804d1c02063c3ed8f44809b405402780db210206ec855832d0ae100d60b8813d00120ba416f82e7042e01347bf90c1215e0e8401a8076809b05c409f82e909aa014c03986d50e920132039c21700120ba42968f6100ee0e8480040538076139426a821700120ba416f81711ef649fc2648ff301ba14b436a864f0e9242ac196840f00a642c403c839f00e501e602990b1081e42ac03c8073a16601ec03980451e8901ee6378f450b1604da03cc40108f22a42039c04d20de4244855832d02e90136197807a8077185400482e905be05c48b3888d09de049c32e855d0bb20e3c16440358daa1d248e890b8801303c4997821711660ba416f82e70a4213540268009215e42e4019c33500f1002601a80f1265e085c45982e905be013c0398009031e3d148558ff303ae00ca01ac52109aa03c4997821711660ba416f82e7007601e48578035031e01ca03cc07b0e8a444c03c852d200101ee1699187074242ea01ac03520de3d148558ff3038200ce18780b321221acc019407382e2077202bc0b3100501360b8932f0a4222cc07880d9042e0ba416f82e7024a082c033806b035a145c90d830500e6013c004804d036e422c8428fe50742015c03d404d809a417a039c3991e8a42ac1878840809b01347f0907900ae11fc03943058d9a3d2c8af8ffc8013036419780090e22015c80041ad824606cc2ae82c8824b04940948305035a4bfc140806e81e322cc17482df02e20b9c0418fbd1f6e1ca4197813f09aa3c247dd91871f1a1d1431480f0916705c409e82e902e2023480d82df202a020c7c983a105ce4064197813f042e1354169874522262bf47e8488d911a224e0b8927e911b459c25582df076121de8d4851702e204f409f91670956)) (q (ReplayFast.packedGroup 6 0x2641798071075d00d601a8a08932b079c871493d93863042494c995125209b449e4afd8586356a573cafd15ce2d1257ec3cf079a2d024d7c3ed1ab5257e20e8c5a8f1f1e3c20f8427135d1e3e6598423132d00be4af802f0f1d262657e8999084a262257ec4270852318a47ec8fd15f90eee2c283ba96ab01840314b5184de1a925a4cb69079a2d5a59fcd21079a33b24d9c9b31336108c65b49b3883e109c4d94b378b061cba599ccbf079633b2597c5f50bee2d4a589c5f50bee2d5a588cae104e625d23d5c13d0f551c2e385897295fb3194214899a95db040c0318ce08a47335c2914ae787962d42567c1db02fd2b1e16482f69467076c7b449d598420f2c608403794663c2c01b8fc6935b26b44ea4ab789420be42d04aa796ea30c254ec4690821294e2da85f70be64d445298b36952b0ae46044a53a5522db24c5c5f313151dae3b5844519c91e362f08a531bda21d43c6920a9023356c01383e3102127c63628c1893df2a544f784fd13e12a56285850517a1298e27e90ac92bf00bc4cb4919923225ca49ac95f126a09bc531495f84ea09b44af4a918c6234e41e78d2c94bb33241e78d2894af22dc48e4a53964a09045704a5196ce0f3c5a4457186c615c2521cb0f079a2c2a520c26d172128ee1f68ca6946f2c84210841f165d287661d841f1821284e15c8b4a933f2c1c1368a4a931f284c4cf8425131d284e213842918d1247e4a2842716351e2e3c58a130846247a4e1c9c314dd2866013806b07da03e404e4a0f941e294429c8a52941f14f42a38b6e93872e2c36e8c0a863f0ae418f49b980d64c4a448c891252a30fa4d6c24313c9265613a826f148506b66c5835b035a192c23948c587da36a2375ca95152614f465e43a38dd6109c1d147ab8c261eaa377c9950dde32c2066c8c5019a28722d0c1ef0b41264631a863117b1262e2fa85f716a9261e0f78183014a097a3aec55d0eb9256e53e827115c923064608be8929f04848934857814a215a49dc429083a2cca495c295041d246613a8a76922329f41368b98802f048400b49018c6a18c45f04759884e1d6247ec427084a262a46cc5bb06f92316213841f124922de13a89c8881307bc20448b384ea09c449e489384de09b448c45558d1a1552446c27f01ab019c06a488b84822b7a444c20f0cc22412443c6350c62299243bc91d13ca02944ff47e988421fa467a486b858a009c1f68fdc908b2fec2a48a7c9083313c409c53b17f5204616c82f0900707dc991475f8ebe31dc2128cb2900336bc52086708dd7283c21489208747109448f4395872a0e8c2ec86ea8e23273c29e8a3a809f013c38847ff89561f0a3fccbad079a2ec23fbc2df000642523edcaa7079e292231ecdc11935058631e81608faf0d8495447c586b61e6e1f9879985b24a6a3c7c425130d1e3629d82f924e91e0653b826d17251dc67068ca08ebf107c2108c608eb729e41368b948eb309cc03088e88e93151c29c8ab68e8b076c8d74197832e09bc13a8a5885d70bac04a46fd8c6a1bf2291c5231a011d0e21683fa8e8326e455a802b190d06b634681ac8e5b02940c343af85960eba394d3070fd9139e1b984e68113022411c471194320f3450e470f8cbe3cca243c68d0cba121c2d1423ba70e08ec4c845a58cba195c2d2405783b6015a116c42706c208b21edc3db004e03dc6e641a78a92069a385c27315bd1c1e61f8daf18891bf63188bd28ddf265421389ac8dd719741a845558aaa365a1e9c3d31b29118e13a92b286e3118c1b846d58aaa3a22352c0a5083a1a92369c06b1f291ace2b281ae8d4b175439286fc8a2b10d428a40d5886e0352204c18308111a662218ff08c9f09fc44545a183064762204c2f906ce029491684088b23000c04a458f8b06117a2c6c1cb235d15ce0528367030d15c605290d88a5b01ac6b54521882e447a25bc281096d05862f78160852f0a5c3cc451784ee445a28ac55d0e0d143e0fb82971acd12f608590f6896b12742ff850e845b08b425a84bd169513b62838649057213a42d985b50f36462a275c425057208c42d985b50f364532274c88f2389139608584db80b235aa1fac3f501ee4d2226ac5db1789133e24f84648993128472640b588861324081878d0ebe02d464044c9817221ac37744b78aba06d20d7c6a30a7e06bc2cb44a382762f1a24ac1ef1e3d11960f785f70dcd00b617c802c880710ac23285d9078510061ec8d8a87cf15f498243a780b20e8215ec68d24d50a8e15182bc874316c42dd86a487330d84474438d8aaa1d721a9c443066b09bc228432f8bda0cb62198258862b09bc7b6430f893a0d845a5430589fe13da174c5dd22e50b9e842851f20bd0b8e090918885ab429482284db21250b4e29b90e2847718cc975403d807a3eaa11bc63126a5033e34380ce84631514488422d896e3832115c545093a4c420ebc68d038101b6036827f244a4d720e0c5570e0d06de10f821d1f3106b62198b1283131c3c82141758a72295a0b9c5370ac61652086c4a30219057e0af8eba82e300f47d4416184ee203209bc5e3242104ce32e840e825309b4137893a824b14d420787d881e32c4412189ee81bf0b141f591290caa195c6d640d988760e4202ac563009b0c542ca404b8b9a173c1f58d088083429484b851f20d100ce1f6838c805b37746d08e0e8053) (ReplayFast.packedGroup 6 0xfb46c580d905624e0c5428907189f2fd46188c171c92309261fc61912c62fae445876700e51eae6b9830c8c9f171c3d541d78c7610ac0eb406d80da193a5f4ca0113f627244f2826d10650c5648e89e5062a27ea5ecc9fb09d227e25e9cad915aa1b1456b4679886619e25e8cb2116362c942f98832979f29bc6068c090dd22e2a409c53710252ee648c88911eda25ca5d8c83317e51b5634286370da92eb6536826d1711070631b868503812e9e02a8c0c930f308c4c38b90974b1a141c64b978ac620a25c3c1e7041912260908488896f314c08584b6970b09fc13b895496cb2d0422f465b8396196a36bc631000217846068c370dae2d94134883296cb1f2c3e68631181a30dc20f8175188129961aa87e294c329c44b68c150a7a4dfa4cfc73102c2065a282c5e30a092586530926889d70f3c27549598bea2e1a290c3cd0a41041629b8104916709b445943f5886e0fd249bc65d2419032e2f080ca9263179c947490b883e2e92228c63508a120f61e7890a9077178c41e48058c6a20ea292c5450a491c5e21487168b5f16bc4024833883e20ca282c5391ec9041628281048a3b109428e46e18d1a2d92309c61304de1b82309c95904da24c20d6c1ad04ea09b44b041ad94ca09bc49b40d381a606b41e386131ae6065c8a08067167d184e134811d0f0e4e2496d92e71b1a46042ee83cb0c26268a0d6c0d3000206b46b981971152253c8a091270f02267c08585f718a506b606982690b8e04749c492db0fa236348c08a6721a613b40d683a696eb29bc1368b8a969305d440d484d909a25c25a0ca7104ea25b20bac49f02e92c4e583826f128929ee4b8826f1721268e8bf8b8c933330d46058dcf183524f64cc8063134505d61b090e102e922a653d826d172d206e537827512d51cc64b4827514d90f461d384e923010e9e5c4826f12d1034e06981ad01a64b9c2ee92db0f0e184c06987d107a2171c8ba92e70ba24b6c13e811d1b1a4e243c380010bc2496439883a7004e3da4345817b03962eb46cc81b505620d0432a82f118ea2e9a398c0d30f0e09f408e8d8d25ce171c3e883d10ba24b6c343802707e605ec5d38c7521a90f4606992e70bb6056c06987870176171c8ba92db17ca09f408e8d8d271200042f092591602175c1e387b7004e3da456381cb0682166c45441ad8aba0c4a0d2c5dd2675034e069812118ba133a069c1a503e6185409d80d3000217848a08df1127a15ec8d184f10bb2126c01383d11ed605ec3ec810b035a10143a384a90ba62c0433585f5098223520d6c06b25ba28620d2cd7301a624540d281ad080b009c5898404835b01ac1f481ac834b034c48a88910d1600045a08731170a2e8c13f81a48e632d0406982d70e62206c1ab82c886330ce42a38318968301ac1f68b3f8016392a589c3590591240623984928d7744f4608406d8d7601b2267c1e11ed10e9e5898001099e328c58086311202332c1d38d84899f2c4c00085e1099a01ac48085cb16020f1c5a48b3f1b1630ac6278b99183a0d9c2674b2f986e0f3c60640d381a622a257bc00116012bbe61b841f181924f630a813b03e6037411a491f996a108c4cc466f897a449a2cac973083a30920d8d07903624142069c0d30276009c0be415b85ae1652069c15b04fe2abc0008d73004e019c893868b0216247c65383c70cde1054069466f960219bc597491f9b7a1774309c00b030916563098af682b735cc0ad445f98023db44b6415b96ea056c2ca845f24b20d5457787310562247c05d89c3168200046ee93830f261c9449e83cb091b109c4b6445f87e6009c3068687061a4784208848d08bd2d064bb8427181502de05b8c008b2b056c5ba8aaf0b2a2d041aa8aef0e620ac40008be501762c042f085d70fda1c1c7b290ce96830004013828f02b60fcc2f08aaf0b2a2f942eb87b70bde157c5a08bb115de0d042cd81cb1ed2002c8f08e4b0416123a5d8c595155e2dd40ad8b4101760fcc01382b117620d045634bb18bc22f942eb87ed0f6e00042cd81cb1ed2042c887870786721c1a5a0c3f305ae184c5a08af68b2b056c55780010bc21834343802707e61a2c2eb87b70b2a0d0422fd29b053205f463a845e8b2b1a1c30685950ac22e9a186c6870619056e5ba8ba302b52e1605d8b3189522c020adcb75155e00042f0868b0bae1edc5988b85175a0ac40ad83c726722c020adc307004e00046ad83410b3612a47778f4d20f206540ad4b8587c60b5c39883410b2a158491e8b4180164332598c68b16ea2abc0008b85078e0f8c58085f50bee4cb45a08b3109d62d4a5c2cb75155e00044438b85175a0ac41ae8d5a975b17842e586d10bae1f3425486210b6616d42fa84bf1c1a327a5d3c29908bd2e1616482d706ba0bb25bacd73004e0fb40358099001604ec0be4b6f86aa0b0419148878c6a18c44438d9d12c200ac5d349c78722198410a460988721822449c893123609d44e34b6993a209c44e44b5fa4ce2b5a530c00d0b7925765c28ade926724cc4ae827514c124ce136826f1265299e5af8b9292c700343c0493994ce258c136893894cf09bc13a8a6696cf4b6c8694b5f84de25ca5adc56519e90eae16583aa877703dc21b87fd0775192e035864a95fb0fcc1aa8afc96af350427e8d4c968b0d9c22984509387301c2138972875f018c82a80590562))) (q (q (ReplayFast.packedGroup 6 0x4b6c03941c98bee18843e68c530216072415783d083930f640e442c7817218c42fb800122660b1c2268aa717ea14ec580444d817e02e489993890bee00041218bd8858f02fc03385f7187e086600086210f9a1e5433740bf800202fc10c4237a37e13a43d242198bee1864957888b24ae08c490540bf817217dc0009133257602fc077c6310bc2188458087cd03e2261205fc0b9226617dc00086190f4a188438587cd0faa4e0c367869b0562231412092af089a21d449f8ae505f203bc05f8aaa839309f42f0806b170e12f20e1ce0f0fd6070c0e440bd9c264b5a05cc6310bee000430c84a7017a02e410c8237058e090c22f8a09007601944fd8537084e0f2c5808f85116d117e05c8219069608da1d7c41912dd0d2e090802702fe3e140f042c787d21b4c219806b1f0a0e4416387a2846f02f42538001046e0d2c144439b8c7618341bdc1a50bbd0d2e2fb86190482495c49f8ad9084e0f2c31087cd0f961d843b483f3004e0eba11bc289094e02f405c82c515fa23149798d690e12177432f91170701086605e80b91c3214c47c281758aa607741d240b9894e18c42fb80010c3238642318175182e01cc4b98c0706c20f2c0698427187a02e46208537046e2c040f392e7123102e60ba8e1908c6301c60b80bd094e25cc21383cb0c6217dc00085e10c421f343b08bb90172018a0bac24308c6386405e84a70bee000430c85e106960dec0ba82190f9a18841e5803b12da29c460e80d3084e064c60c4219893e14e43188b6508be0d84134827710ca3db44aa4175893e14e412185f7000217846008c0d14de27ec0698c090326158c92c83f3004e0d54242879f0f9a137c270862105960e6c10c82ef056205d2242c7950f5243dc43e8bce86f7127c29c8631000218642f0827d06f6117c3e68621079600ec4b692db25ce109c4d181e710ce0ef222fc5390c621e5427c90f706c2042c22f82af13450dee13e849f0a7200042f08c0d13f6034c08e92e7181217742b1802706f61e7c3db84e10cb6165a1bdc4f9055202da1a5c24308c6386405e84a70bee000430c834b0ace0dec3e68621079614c401d437b893e14e431885e10f2a1d845b284bf21ee121425b837b0bad159e12184631c3202f44fd853181a61f121a5c58b0c32178413e81d7016e0d2c27c87cd0c420f2c3e8803a89f3127c31887950f8243dc0cec1e7033902e613e872712e617bc2ab81d7184a02e40b088e30672299c4378b9281731dd42138bf503e202e46ef44b78ec2042c2fb85e106c2018c43287c1084e079c5c2820c890b267c5a086c51035120e60686b3182102de39d80b688c7386405e85f7000217841f4843300d60e3c1c8835f0bba0ac4107827d1122118c0f781751145118e2668884869727ec02b8c0c856f18c424f84bf1ee216020bac631093e458205ec4a7017a17dc121817506962e8c25486310002178431087cd056e3e143f285d70b26065a15bc5f70952000431087cd174618c42f08f85056e07f42eb434b80d626e47c284cd08fa0e020bac631000217841a584a9174618843e687cb08c605d4448848314c105d600084a90c421f345d1861902ea00ec60b8c1d12da4b6c1ee8b8c82eb09f400086210f9a1d843e58ba30c6218642f086d70a6e175c0ba876725b60164031918088c700041a584a90c421f345d186310c321784231803b0fa22982231c0010c421f2c3e686310bc2118c44884838bae09a45a4891888c718c430c85e104fa1f440bac07302ea27ea1a5c06b07da26e423e834b0f9a188450c90ca86971e543ba8c4f1bba43dc158810b138d0ade1e28c7083e318c42eb9387249d02f625386310bee000430c85e104824abc7c5893f096e108c01386210f9a1f3c22688b911ae291405e811f0b8e481205ec24115b217dc31087cd0eea1f5434d8631084614dc58084f910ea09a42f087cf11ae29143b087950fa61864445849f1bba43dc1588019118a495c6308dcf06c20adc2ae805b017a1f040d78485090607c41a5444d8c323e2c0138241127e4abc21180010bc211344458647047a482c4b09386889b1e5431890f708c6042c5678a44869714c42b48567089a0d2c8f7464786ae486c1618810897b127c31887950f8237741af8f76896f3d8c56e44a7894e03dc21b9285094e18647c580f707e6009c8f044a78bee316c12184b70c62000430c85e1180a30549578a0106c2019c13f820f042a034c3b3894f03ce042c61988911862128425344b78482090c62d84a90c6217dc00086190c421f343ca8761096e31bc25e889b106614f429d86471f0a253c4e446479f16357c4708a44897b18c42fb8619097a20cc29c8beb252912f692b8c0704fe12f410a44b78bee316c25480010c421f343b08241048618c430c864918ee12dc3238bd31f0a2b625e9d05505622f4a323c647000200344b0894f17d12f4e7c292f31f1512de2fb8c5b0952000431087cd0f2a2f4c63a8c3f21ee12dc085912712c12f4e2fb8c5b0952000431087cd17a6318c60b4bd38c32316c1218c770c9209a42fb84a9000218843e687610f96090431885e11b9e016461f817517a531de92b89fb00ce36143b38b749483290453a4c758ec231be02c806704822b5c6e78ad898c72fbc4478c0098c32f4c56f4c5b80d2316c1e390cb004e329a62dc0690bee000431087cd0eea) (ReplayFast.packedGroup 6 0x2fe70d827f039200b2028ce1b1f0a000405c802d1c3607342ae800f03e217bc30c85e1035e238c0b080bf00a231044b98073188a14dc21392db0aca4dbc5c940518002386c05c802d03e2003c2ae85ef035e238c0e68161017e1ed40288241884e0eba028ce1b005a02e40078001039a17bc2ae81af11c605842fb81f1017e0d546b982890f6a127c31885e100a208ec2d4866b04810a2612181e703de4b9c4d64241886a15741908ddc84770d8c1bb8c2b171e25bc137850480a34e0c1588050817f17dc60680bf18221fc46d78243090a44f20b0c00f0bde0584150880c835f000405c802d1c3607340f886310bee18645d18241035e31041a783d10a6e2c020d7c001017200b470d824103e215740e68ba30c3206bc121800f0c6217dc2f08539093e0a243108b0104761f343e984b70d1e13e4359871915910a262f083cf186e280406992db186629ec5c881370b960ddc232423b8a72003c2fb85e10c42314c3e6810b09f21f341b182af10be08ea0d7c00f0c6200042f08c07181a46ec12184a713f6174c069922b035d090605c802d1c3607340f885f70486000412082930512228a149c3cf0fa22802144c5390c62188462987cd02160abc3e8831484831f444fd423b92de041c5c741f1887224320e6c00f039310f40d140bf8906301a02ad1fb15b500b605c80bf00aa00b444687b50f4500b602a802d24d2072454580b9017e0f7c23a83970c6217dc00086190bc207c492c82891c46175c120920b11721edc3f68a450aca1cac2cb86cb1b5e08ec1a18349039a0a4c1fc86f485130f7c39785611c4e08ee92c92690c6218642f082411f16482c45c8875148a24fc39582f90e2e0d041588d5a83e3015401680b9017e00041e982c503e100b630c81c9017e02e407b84370ffa44cc318802d0f6a499411d88b107761e3211dc0bf04d23872016c1c9017e02e407b84370ffa44cc02a80010476499418d8dd716be2df44ae895b0aca0ae457c802d14e508ee05f87c70171072605c80bf03921ed402a80010482482c43a8a45127e0be40158f4883e349a41e982b103e1072617f80be82d314ec11d41558d1a0552077c55701dd055630784671ae61042077c155036501561448f85051205a40e480bf017218c42fb80010c321784928840124b203bc2eb85cb0ba6090c3db87ed0da219fc22680d325b61f44973845f03ce0c34383849f077a438c1bb8bed00aa3022226c07313f64df44fc440181ee10dc9c482ff0ffa118a144c169039202fc05c80010802113492c86310bee18642f0864f0512204c12085d715ca2b847c5879f0942158c270811f004e04b40bd440182d20724000831b089a496218dd2510c62178412085cb15ae2b5456f86d126f905a670c8f851c32113430c847f04860f440b483a725b627e20b4c44d1c32000425b81c90486129c05c80bf05724df43c98ce70cd21ed43d5840113fe0c6c0b444018bee000406992db080215946d7802d240512de5b3803488ff38642268649039202fc000861903ae1f44121806500e6129c4fc89ff00ee0d8c6c280590a490a2602b828888c7019c2fb861902d2090c01a8073224e36148dc810b233d117e6068c4126fa2fea226c0bf0172003c70e4401985e315c45a8c4c8637159401641c9839202fc05c83d3056244cc3258001058a07c210cc429083625ba0f8c2412416222c49f84290779072605f80b907a60ac42198b052266192c2f680010f4a117c8ad81c9058a1c2a0e4c241159a1b845728da505f21ed443a40bf914202fc70a81f118e2072495d80b9017e086418d897114ea18c430c85e10c4a4abc360806b099a10044c3431b98e218c400085e1048218942e986bd0ce61134638893f15aa2914015831b05620b141de8ade86370f1c6bf8da900b22b6c06282f908fe0c6a10cc19724d221341e784cd1035072605f81f1001a02e489987db000238546028bf30392109410c86310bee17842e582430da2449c5f4937d02420d3a10ccb75079e29020f8c4631c32086405c800f017e18c42fb80010bc24aec25b833704863e141a781f10a72127c1de877b0f6e174c2e5810b0cfe08340f386e706ee2fb44fd80d30fa22e9c60444b7878e000430c806b1f0a1d9c6bf82b1077a01ca231ce19043202fc2318243094e0f3c53d92db1401129e8c08485a5b627ea231c61900d61d9c03284cd00ed117e13591c0843302fc0e4938904320f3c1218a0084334e2405c9133048627ea0e4c0b9226602fc30c92af079e495a05fc6310bee00040e48c71017e4aec10c81fd16011136486842d0f45086605f92bb039231c431885f70002258458040bf839231c405f80b90c6217dc000800d226608644a7824317d10b1e58082c717da10846024219817244cc0e48c710bee00044b086310c42495416387cc839302fc7c281c9257618c42fb80010c3208642fb80010c42072405c80bf0c9e2c441f187a50fa61a8c0008289023e08f481881ff15ba2e5c57241c9817e07240919126858f17842eb88330ef10866580853b1abd072605c80010c323e2c1f180af031e009c88140bf8c6217dc00080bf0392224410c8c3117ea10845808963123108662fb800104324aec0778731032e213462984eb0216206c0358528843317dc10c41c98bee000416392bb01de0b1c05c80bf000218640e483d194ce)) (q (ReplayFast.packedGroup 6 0x34ec0f787d0812300540ea8983004e0484065819701761dfc28c85d519ce02441f1888311ee225448b8d0311b902ee0138091053603f401081d51306065c1e383e3017600042ba8b0081fb07544c18027002a0484085803f012303e495a403f86320ce40cb83c707c602ec0008e0a804318bc31a8d9112ce2eac0158a6a802b07540cb829b041a079c2ed8091004e008479b817b019605149b0802d0a5e1ab41678767002a0d5c35e929b015637a43284015841a009c0bd817f028a4d8401685db1e6e174410a8059028e1464563859f09de005416b8706804302440ea81970536071c0b686ad059e19bc3bf834b01964bb42eb87ed041a079c3b380270bb6085402c8147002a00840ad8706804317042bf902f20d63d0c8e5819923a62aea00ad02d1e7a3b6c832884711d2005401f80fd054e0d94010416d838e0b3c0ea86ad0696032c048820d0bb617740cb829b0f2e04cc359826708da19cc84e86f51e7e05b464c802b1389071e0ea834b0196009c048820d0bb6177410a8059032e051c01687970266260c35981c704ba12a4133c34b059208342ed8e431c8909765e581970d66172c3b1829b205a3fac79e8edb002a008c01f86a904ba1b3c3a085f10dfe381c19f856d0e7109765e5825d108e040c15c8bf084bb2f2c58d85f71602141c60641c784ba099c0e3425d86960ce45e580cb0bae1f342ee92530fb642b42379276812308342ed81e7042a01640ea8197078e024404783e304ba3cdc0bd80cb028a4d84016852f0d5a0b3c3b3872706c223a43898a0f17aa348c6a18ab31e3634ea393cbbd250e2a7a12ec5db03ce17740cb834b01961f9435682cf0efe097435e879725da1cec3b3425d859e1e943bf86ad0196065c14d86b30bae18943f686c104ba1f9c099876711d216d41b0872719fd1f9e339846d1e7e1bd480980b313891f961a585db0bba065c016879713061acc3ed813382660fea3edc0bb17962bda3e8cbd51bf62aca3b3c7671531097612e8b9a8ca30004020454d8a9a103a0eac29b00d6083c2ee85d10ca21f1c16781d48f8f0fbc1c786572251075607c81d48ca301ac01683ed041e176c2ee8133071d054e09081528a031404328463d8c7a19c23e0c5db1c891eae13a897a8f4b33446978cfb1b86355a3d1c5410a7e32123c6c5d91c891e16834907f032a3d023bcc33914c60b3a3b3cccd1bf62ed2276c4ed074d0ba6174820e8ecb178c91b473ba56223a239bc4c51ba20ae464547338c6618d45e447318c6618d45e047279b5e1bd4695844b19f11c5e3178a908d7b10bc92646478d7a191a386c77b11991c2e3bd910d22d2374415c8cc28e130ae43f3450196ae14042838d368e0f12a446888f70792237237ac6f106d51b1e54f8aa914aa2b1430188f88b17162c38686c7048d1b8600091b5213e225a36bc58706791b4e2e090c48d9f32fc0818d0a8d970ae466846bd8dde314c18d418da1423f0c8299005031a41ea359c6b30a86150429f8a888d671acc558854919051ace2a2854715191a3e5e584fb0a0e26f46a78b791a222d445ee468d8a86151c69f467fa19219ce64e883711b6110c67f466f958635445f38d2f1706334478d8d568cb7208c41688310e662092094c12910962592055cd5516fe06b48f680aa8c8f191c580464f8bee20ca325c76512722c0201bce5702ae00da28fd0bb0a3e41e2323c1ad18a624ca0afc111034d054e2a991c28293057c0a48eab02a640a20afd03902be40820b3c16702a2055c76941679d76059c81c463b8c76088c10e8fa88c77374c81f461393162c02055c9c1199a2f8c0558d168b5309bc5a2451f8a3e431a2c9c6130b95162e7a690790e6e422a2b4ceef102e3d322b3c427083226aa264cdcf06c2179430181ef09910f7e213863504de23a21b8c61707be01f41b8453d995610744cd41698c9205a44af897e8a6312842b792a1073a137a25ec4bd180d0ed66da8785076a1fca294ce13043114964be841d185d141660983cb180513e663583cb18bd12f61e58c16843308645f8841d12d112de4918419124101e603c896a894f25f42138c10891b1234600448585822992241ce130b2911fe492841d1451118e2f985f114b9117e2f985f5183111365f982b9180910de2fa83cd16010c2618483171e8d10ae6b9829888030d6c34692d487a301ac33a43bb9276251c20d894a875f2994106439786b6356a1a4c41f164100b601688728687294c580432189d62c6a016c02d114d0c6e48f841f084e26c218acdd1188d0a86035847c85271f343e7879510750a260f181b2835f10ac12c4161879e491205fc431241902e61e584e880a30d84485402d8486208405c8e1b005a07c402880010c6206bc0b080bf0fca2bf42fb824309122fa205fc0bf00a205840cb81af017200b470d81f10bee00041ac8ba30486226c14483cf09122802144c631160214f441f41cd84fe07220d7c051017200b470d81f10bee02fc0d781611136228c1ac8197112200040e6823b8cbe3c820e6c7b50482127c31885e10ef62c04085823b132a08320d7c0bf00a2224405c802d1c3607c431885f7000218645d18161032e07340d78b01048605945978be90326034c61983cf181106be2fb8631032e07345d18243035e2fa20e6cc07106630c20d7c63116020ef41e382b106ae356a0b0cd731c35) (q (ReplayFast.packedGroup 6 0xb46b980150156043e257857d0c1a0c0414c932a815735cc277801504be14cc279846f09da12a41a7801510be187430c85e11746065c2e586d1060e02ac0b2833503de043c4198c371866308c1b1847a821f300c60484f71ba23c3c00c810e866b2e2c4198b9081570054016885f0c1e0c1c0cb85e114a213dc6e8810b0156196420884410abe0da4419837716ba0cd44a6436980322d0c4a48a4f08a2043e08783688abf452c58744ed88de065c2798ba309d914ce0cb802d0c7e18d42d886410cda45e442f83370a332e4c149c6210526144615891ac866f1fe41e583cf1775097e30c8d73032e13bc00a86b31306144428c852f0a66187c30e8337069e05942af8567089a0f3c12f81ef1635113661b8c33089a04da12fc5e10c4a1b042e586d1079e300c6048c0d014a06466e8834704be06446cc456797622fb22afc5e1171e2e7c5ca8b990e122e2a299c98309e60d0a297c6330c6a16c43988baf22f22e841188bbe8a5718d42d8917917162e242748b928a3311a430791830cae1042288c1970a0f1acc4c589830bc2140431a85d70f9a12a427986208a032e545cc8b8b171a2e245c988fb172113be0688a1889db2c042f985f71649136631985bb06fe2eba26bc4030f2d130e5c8841f171502ee05d8a410f022dd42758bac8917153c471446f88de150c2a38c4088df29f429f8a76880b2e74137897c84c7098c61d4365990e152455a43398c5e18cc68f43198f5629fa050c5230142151454342618fea37da0c9cc51032629fa10ac2b92446201a0b6cc4b17fa0ae4908415b86aa0b2207ecf6d181d025604a90d281ab0a7c13040bb9222141c3c04095a30213b453340218d1a2b0c29f8ab2802b0354013848b002a1984013815b01aa101400a866101aa197c1898015004e008413f82770176082c04a40bb804e4812010c01504ee09f406a802726c209fc0b6866102b60854065802d01760b2401380d5002a09f413b936104fe05b4330815b130609a414d8021005a175c3f68e43249a03f210ac01504fe09f40b68661004e056c06a827704d20b3c0169361042a042c9024095801603e404a431386ae0c9a153c2e30059056e0358e2f1475035600a80d504fe05b206ac01504ee09f40ad80d4842b0ce418c82a704290bd63c6835082b700540ad82f18cbe1b5a0adc01504fa09dc06a8015024b197c3a840d5805a0492020c15b0679005602080d5002904962c282f0808335cc00a81250346197432b833d005a4684000829b121e0b3c02042f18536243c4298895122e244c1678dda85d30ba48fa91f8839317446de419b89b2135c81e41998f46066469f4125802a072400a81250536002c6f481a30cba195c2188313033600b42c4912d121e23ac45f8853112a3884441419b834610c4237865d0ea6002c9b081bd05b20f8c88340bb8c8a1c4c05d4125802a049421e81a30029049609283650029056e2bf852b0dad049600a8067167e00546de85db2712066c0de802d059e2f944a7829b024a449c08581e7078e009c1f683e30196409405d87670e4e25641b082f10562056c5a5849f11510bc617883410b8a1b1c00087848337066c01382f4833700544a7802707da066a247c02d11550fa631d887285eb0d7417a43659b7a174467e433f98422c741458b8c802b35cc00a42e999a6477c66742bd8c5e14ca155c633185d097665c8cd1068e319a08ec55b0369005600a92e70ba233f408e41d598320f2c60441998a7e151464a411d8536005408e8199005a1ae40ea4199802a054e2a88312802f14fc2a28bfa802b005c0a98017002a0d6400b8015038e063601383f306b62b1a05dc02d059e02ea0adc5cb2466056a0bec54b0aee0af200bc015038e0a6c0be8e37005a06343d08121002e1704167825d041a15fc71881e7121e22546fd8852831b00540be8e37038e06346ea8198854f007421386ba84cf12746614199955e2f94016819701961704167825d0bae1fb40cc8df718b1063600a8dd502fa0634016829b03ab0b3c0ea425d91a2109c40a42418ace32b420e899c80f3090403c41d58002243c2c28040831b12bc3cb417d8696228c3598015038e065c0be9259031a37545f2802d0bc6170416785cb0baa1b4467381991bee355466a850126fa32620c6c17d0d6600540e38197053637540ea810b042a00840c6803f807e39120c6c5e30b961b440c6868f18fe140412e82b9098612744dd8bdb1a1e1a945bb425da6e233420c6c5e30b961b4488687651ba216cc2df9157160206346044215a15a1de424e87650c5e18d45ce41d5804e05f4902418d86ee0ae40c68f0f17ed063664791570c022cf20bec18d002a071c14d85ef02fa1244016855f059e009c1558ac7091e4ad20e3c3e9038d05f600a818d038e009c16482f320e637a40be41c780d60ba20c6c3f3002b00540b6c02707ee0f843de40ab841a02462ed8796807f24dc36b401583aa065c00a810b0242032c048803f005a14bc35682cf01761c4c2e586d10d7a05b4055403f8122009c0ea80150242042c14d81470a22153c3cb85d90bb61734257820f00b21f8400080f900160cf44c9846f0dae051404d85611a8a0d5c1e3818d064619cc47682b116f600fc31e88de833300b4625416d800243da0adcccd19261f5c67c40fd8ce611b483391cb0de244c205dcbd516e6) (ReplayFast.packedGroup 6 0x354c68e8cd31182377c64b415b832e2f942f089d500f2172c39586d105d215942b588071911045e055804100320f1c0b2811701ba12a416c82a9229e000c179815b2535045e055804102ca00fc5f29141155e00641e385e11ad61e7432c866101ba275408b83fb09520754206874d0882020424c834106aa4c6459988bd119e0c7c4284125991633c43628cc4808302ac00c83c70c2245040f98637007e17bc02084b10bbe0dcc59b80f9004e3732020c0ab00320f1c7138869095100fe6b98041015600fc04dc0dd1b0500fe04d810b007e02ac8a08041003200042548e3700f21acc5e581970bc2172c36884bd221a374454a8bf6807f010401f409b81560104178879c808300641e380ab000218642f09141032e0104092810b02ee1ebc03e8003013603e43368e370e5e1acc93282c90ac2172c6ad86d106821cac47f8737119d05de05580190c320104092810b2282065c3088639000207cc2f7866d095207541b98e370bbe1acc932849b0eca2ccc27c88c90f922352092d141078e07cc6b5879d0cbe04946c1807d067a19ec883840e824b184425481251c6e4992092c1970002178433684a9067a103c0f08e370ac2126c092812d03aa17cc270857502e7199c2ea41258472020c0bb40419c4e215438340198156006402080d300d6049489f40419ae60c04055801903be00040b9810b066a0104557825f0a4a16542f8828c8083042c0ef800103e618e415183151fd201042a78218862b10543228abf0c421f343ca85950432153c1b442a3800211bc12f4173815600640ef81970602000418a8be5155e0cd41518173259212143ce436986d20ca415884f682e705cc58042a3832e000410c8aaf17ca178458085d515e617cc6478669054635245ef8d131c3e2af218ac0ab0f3a197c36b83019ae602ac31b801903be07cc18083770216384c55780010962097c7f4848306d2127418a4377815618440f98301003218dc2f78d6b096207842ef83871e4a20fa180c46f066a0c0408580ab0032077c000825f09061aac1b4c80f083a239218ac31509810cd67098018862b19ac3e9845f0c410c06055801903be00043ce865f0cc2384c20783010936120c18a87cd0f2a12fc158832904310c06709819700020c0418acfed11490c062f087cd0cda175a151cd371a822f5c55a86e91a790a4e2f985f11899097e12f87810e622c042f98c3c84bf097c2d985b10be61d6c3b2425f8c42382c3e6879504bd0066055914100310a3631087cd0f2a314c18a425f92221e046f9875a82e72bcc2f98c4c81f7127427040199ae602ac0f98173003204ec06e921e803311bc00c807902e600645e58197015600042f0862515e62c0436085b7157e17cc44f8d8317be26fc1428e3c803305cc0cb80ab000207cc10b814703f2059455f86210f9a1e5423783010526006447e8c41181a109c4dd8dd109ee042c15883ae8033270c55f86210fa619f43e6879501f6109c21484a7048e1234604871f0616127427b862700320a8c3ee40fb957e18843e58ce70fa619f412f84a7048e12344ba93850e3a0c2c24e856b051a1bdc07d84e08527000431087cd0bc22bcc2eb83430c6a2f5c5db829309d22eaa180c001157e18843e68ba3032e0c041a14173815605cc09d8bc701a505ce0008173089a0cd4359843506d21f3422843698d6614d43b083770832150c65f83691a151066549836915410dde3b085350a7e151c54b8aa506d344ec1588328866b0cd40b98197015600042f08fed0c4216cc2d885b5113e0da420e8419132d0da62e586d10ec60da46b5805906ed0cd60b98197015600042f087cd00f20cd2226c197015611bc22644519fda114469985431559114629f8547157111364c9800103e6178419a87cd1fda18842d985b10b6a17d42e586d10ec6113402c82110216130491a8cea889b264c1bbc37f18110cd63ca87610bae16e431a87310982139426c41739c4e11bc0558001066a0ddc4c186ef13661e3c18d92530be6314c9c187d302160ac4351879d02e60d043f14377832e02ac00085e106861f347f68621132216cc2da85f50b961b443b1834f06d3042c2608c3c869f35ac3ce80591ada0dfc6504343800217843ca85d70b7218d431886fd09822ecc08584db07410cd6055800110aa0c044c186ef0f1e494c3e687950a2213da180c197000217841808fed0c4216cc2d885f50b9633ac4d08ca10da2130427285ae8603065c00085e10f9a175c31a85b10a3217843e685d70c6a00045c88b89172613ac5c5425f9716109c4aa4165853a360a05dc53d084e10644d440ab9ae602ac446802d0156059418080ab04be02ec25e425f861a005205dc197060211bc2f080ab002a00b4087825f017601e42e586d10c3a13cc0ea8027093a374408585e10b960f1c28280b721c6079c108805923c203a419a8465100a251219acb8b07962e32180c02d015605940558015005a043c12f846f09e6065c18080791c6e0d0a188c4f30c250c0612f84f3002a00b426b92590685097e05d866c82cb071c035865f06224b7205dce27002902ae01680151ae613bc055827f039a1acc05d816509e60c0412f834f066a10540d143358bc2172c368844d224e0f3c0858dd118110c06279852b068628dc3af85f71fda0b1e16387cc84bf18d42979357066d059619980148157))))) (q (q (q (ReplayFast.packedGroup 6 0xe5625b841d084e286a1c3c1d10ac6165c3db87b90f521b943748881162d05fe108817f072109361c38a7e8043042c126838f0d5a00821c7c0150a66432c276424d8a0e0932195ca1f147e285c5168a39146a23ec51242eb8f12064a00cc02d003105fe0bf832b041e196400a807f03ba366c07c82ea865708440858015071e0e54505873f18aa29fc6258b9b065631421ecc3c916d50e56256802c871f0054108810b072a26e41c783a906c90f0667983c9198d0d961b2897a876f00d41d7c5430a8229b21d4c73f00590e5639f819282ff08440bf8391802a049a0c9c02d02a505fe0bf86df1c4e1e24016819282ff1b7c39f86751c4e00b4976817e871f1cfc1bb43879656312c60f8b9b03de180424e8691231d0de60278a2d144a0f2450f4377805a282a1b4c02d1656312c62a888118a10d966078a7f17362ff462a85e503a218d40d34353879231b21a7c49d0d31097e3998c2d1886282c53f8b2b1896307c5cd8c5506ce178c088825e869718cc31a8a5e86870b141ff433d8e6630b4607897b183e2e6c61c80b70bca0d4a19ac3c91349026e04d8a8f0a822b0a195c1d107510c9e44986130c6618d44f5431f8a8615044e5431d92f609bc5cd431ba36614e48e44319883e30e218ac27f03450c4e399869f0e750c064b2841d1791090629f8c548177090440a88d1112a02ec47542a38e660a8a178cb9b0c6a0b8e46e88d10e0e0e62154c9bd19e6344498e8d2680430aa40658021032e0a8e2e9866b05450aa631a8b9a854f032c01081970b961d8c60f8c391b9e303a151cc55063a310a0c6c3550f35034e2458b3680334b040694015831a0064072801485430b141ca4295853215e2147cbdd177a2ea45ea8be7179a23ec5da428d99e6331c64686b51a4d099e3658c9484bf07bc25a424d98aa310c6258bfd183e30e447d8c0e83bf33cc66383c91a4d064e4878815112a214c45f879111d506362658019803222aa0c0c49d1211028606580a118a905fe3998a7f1656312c5fe8c0f173602dc6168c510c02179455b4177893a0d84509416d88d610420b4c3671e1d054e18c8a7f12f62cac5fe8c1f17360864616840918a104862b18180822f18d43188be281a731546218193189502ee03d8c388143310c0b68c0e813715242a18c94803300643c38153005901e62a881b48033006403c82e301a501e600c8489003201e4126865f21e6028400c812100f20abc08b8be51ad60164126826903e61bec00082b100d60d2c3a38575013602ea09cc5e1160218844c489810f9a1f3c0b44117803201e4126865f21e601e400c81211ad60164126866104d207cc37d82af00020ac4035834b1e6e3dac3a385750bb2483405d8d8300fa35646ae81170272341205dc5e10b961f3c3e284a91602211c7f685f519410286171801880f30a9c00cc01900f24d84069407980f207cc28b801901760d6403c914100f2049400c80bb0f5a006405d80a1078e0d5c3cc40a180321f1403c9141032e02ec050800100320d5c0bb8be5157e05fc4488b0082ff105418d86ef0e360caa0bbc07900020064013828f01760d5c8a08197014207cc2f7861105b24b4c15884b10bbe0d7c3a381770dd60df434a87d50c423fb42fa874919d505de00083430f9a18847f685b10bea1dc205dc079017605dc01fc36d07b201ac01f417780f202ec0ef80190f8a286205dc079228201e405d81770031045e1ad87a6817701e48a080a1000202ec443810b0032063425481970fb2260c32385b30bea17cc3b28cea817701e408b809b0142045c5f280790f3a196432f826903e61bec3ec8001003205fc55f84a9017505fe1ad92d4822f01e40f986fb0032045c0bbc18d024b03e41dc411780f207cc37d80a10002006444387d903e60b6416486fb0f8a009c17989830c221e74329826903e600042f085ef078e12c43118b010bbe1a542da85f50be60d3c1b940bb93062c02050c0a10542028405d8079024a00640008619022e06f40adc0dd0c09045e04d8217028e07e40b78555022e06f406e8707253a02142c54117a27e196439e40a180f202ec04d80a100d61e341f6803e81430494050820b00f2450405d80190bde0b2416c854b067a1f14969859d101210fc23883b6814301e489f80191b0a056c2b086612282065c05d80010f8a045c25480a082b738ec00c40a19796086455f8b0102b61a9c3b5852311ea02820adc3c106c9049603c879d0cc202ec00c854b01360c4c05d801900f235ac035854b067a06f406e82c905b24a7496980830b8a05fa08bd20d037902ee3c48018815717345e2407980320054020c789005900fe14a913e803302ac01f81df003200040f984cd00d644fc108865f0cc2042c45183c7071e17642078aaf1b1619b41c882b1032e443423e8528807f02ac01f80d3027618540f982350946037201fcd730156010404d8117008211cc00c80ab228212a41e3803f086a0d541938655092500fe0558001003200fc02084bd0952065c5578079021635ac3ce8059024901e65f2807901761dec3b2910d06f2099a05dcbe50bc202ec03c910b0e1504960cb83c70176056c1a0812482b7056c24f849d188d04963308659120102ee55f8be50bc202ec2eb85cb0baa1e7c3f687630ee604940bb825f0a62307212fc5e10176172c3b18d15127a33dc5a28be082ef) (ReplayFast.packedGroup 6 0x8402081171f0a005418e8c390622492462185e30266127c0f380bb01822d6491d8b6281772f7458b8bbd17920d9c78f4079808201dc00c80791f0a026c00a8073063a045c05d8e1325b102ee2f180b58636175c3cf836881572f9c0b98880813700545054079803209f40e34077808200b2027c6350042032c0f78073009e303c03b809b057215140ef849d09fe01e48b0409b86a631f203bc635004207bc0278c0f00ee13fc4de822d19e501de31a8077181d01e61b0803a80ef2ff415c854525522f0c1b08cf2809f28e45128a1f06f205dc50b40418f1217bc00c827d0aa201dc0d7809b002a3e140658a31009e008405580bb01c601040ea8b4c808317bc13e8551035e00541bc807903de1df429f86350d5a02d4020826f034902d63be853f0c6a1ab4663899d04ba02d2071d23f198102ee0558635009e00842f7801904fa154403b81af01361ab400a8f851462032c05d8b73169a2d645bc895317060d8424e826f0a7e0f7c3b290e300b220e205dc5ef04fa15440d7801500f207bc31a86ad1462032c19581990176038c075804104de26d44d289bd11f62632075cd4b19f6099c18740418ba6172c3358763051a127423d88070081038e0cc86351a4626dc69a8cef1a7e32141378361068e383436d8ef90732438c6cc82b3057603ac076844900b612940e787048177066431a86ad0196331c4ce825d1982334405ac49d04de36640ae8764815717bc00c827d0aa201dc0d7809b009e3e1414780798cee1c62027c09b003201dc2f7827d0aa206bc00a804f0bde006413e855100ee06bc04d8ba301c6262c00a80191f0a28c431087cd00ca03c403940778136006413e801500ee02ac7c28a3100f2032c39980b51886060405d83790326069619a89b4832706040ea81ef0efa008410d899304de064c3cf81a5041211ec1e042099a4e33a424e81311fe20e7427141d587b22d620d2cd1108f6346a0c9c0210eea0aa424e886516b22d8c98e8b6a8303008410d8cc7197226745a68ca5069e32b205dc02104361ccc0658993063a303c12082a30176172c706810b097601640c086e6816b1ccc065899312ca2f245de8bd5179a2ed45f38443079214fc05a8313064a02c4349404f95ce090c02740798032026c03b80ab1f0a005403c90cb00e6262c51889930c421f3403280f187ba00d203cc07701360cdc2f089930032005403c817f13de03c40d2824316122c345878b0b1286064c58a41a5866e17844c989e713da27ac4f4891b13e6064e319853f016a10da0c0c1e7042505fe091839280f3026c03b80191f0a140203bc07700f217bc00c827d0916026c00a817f015628c46078c430042086c065824116561ccc0f78bfd057206048b0417f80ee0c7404d873300f2032c2f780190aa209f412c8415091600545ee89f517aa2ed45d484ff02db0ae4115407781c618d44c580790bde00642a8827d04b21054245809b002a05fc0558077162605b40c98b0100760f2c58d41938a8a14fc59d416d96da2d4c5a38b710f922cd203bc0ab01c617bc00c855104fa096420a809b002a05b40f78635131601941218077006a02dc23d8a0482ff01e400a80ab146105b603c809081c700548f440ab81560a5203cc01904fa048c03c409b9c2604cc0f380190e7e17bc2a8827d065a005404d8733004230e45cd8c430bc603045ac8b6316f2254c1b3931d093a4492060cc2d12f6008401d85e306ce110c0c08ff08137006439f85ef0aa209f41968015013605b40bf80e3048603041e6887881c7262c4eb89ff00ca09bc21180a500760f341b384430d6e087c071417f802a26b40bf8a43018105fe00a8243135905b600a8a0104862c82099c01904fa36e2060c50b1626262c6dd87cd0eea2c7c31984170c2614fc0608b1d263a2c1a060c63712a22e94060409b8e7e024600a8072804300845ac85ff16f10086300860319e5006601085dd02661f8401085d1013602440bf80190d0a05b20bfc13306b200840d28091013600b400a825e812304cc04880208267026c0108015026600b40c9817f0bba1d0a0c9c193026700842ee85db0266075401084d501360054518825f0d66065c4c5866d21960a9c58082430775075601081a5032600840d2809b002a135412f809b002a008426a8a3103ca17740a081d505d6082420841d58136008426a8015034a0752175c43322e64da41a642a7863e0c9a126c2991106205444a80f911e5026e010848f0bb61532020c36118d9008600a82eb01360084020817f8196310c5058b9b181e18d4126408d93f6280427589f88043026c1758197011a05fc02c8015146200841c386ad054e18d46f589f514d204445ea438781360bac046817f00b200541c783b681370bac046817f00b2026c985802d022e30e45958c4b183e2e6c60784c918a1026e02c80150812026c25692ed06ee312c53f8c5505e3314428183868137005402c84090d5a065c04d82f0881300b425683b79316065c4c183b709520ff4580863507422e2a18fc31f139e152450a4311805a3142175c06b02fd0236713808d06b20baa046c17f00d61024343801507e60c4404f8355011a23ba188c25f03ab1acc51880cb032e01cc92c803b0cda0c442e981d5079619ac6e889fb02221c02208c19f20962062204c6df0e7e389c0c94327864e11fc20b84211421)) (q (ReplayFast.packedGroup 6 0x8400c815500b600b401581f1181e0c441e28c4325b20c745cd8b2b0a7207bc2f28c2d06c63c7c625402b802a008400c815500b600b496c805f181e10fc2f281c106ee01940168a7f06224c8418e81430082060c0158b79167a2d8c25082f91add00ae5fe802b1e1a3ca4052803480bf016c01680210032055400a806b0282002c126405b804200643078294808300b45cd403582623442018c2b922c1008645580ab00623154018831d004209f400c85ef006a034c7c2804118862e6c6258b2b0bc614fc31a849d0c0207bc871885f0e9e30b41b18c0e80831ab47ce92d8806b017c0188bfd12f610a46258b9b0c6a0c7400c8c43014204dc1b682b107fd00c600a8035005a008400c80150082016c286803110be05fc336874f00ee090c5898bd080ef14fc039403180b61434020801900be01dc01886350b6201e65c48b8b172208c45c94031a57600c203bd2bb1f3a19b4018c03104862c4a018c04f0a1a17842e586d104862c8c58c8b21164a37441a3803080bf3e14010405b802a2082020c021005a15442f0827d003218dc00a85ef160a1a1c3da851504b23e1420a8a31008219b41218b1316462c6458d816d1649013e2a0853f17e901062f089fb140a279448e89f90cda280c137816c804300840168c55004200b497680151416312c1788a7e8043010462a80410042065c00c80151416013c03b830710be4b6461c873314fe07445cd8c4b165625ec61681ef0a0618040528079181e17941b1807b0d26172c6cc90e300be016c3b18479021a44ea03bc041002a0084505804f03ca065c95f8b9b189630e453f8b2b17fa18d4281813103a20d1c6cc81411bdd013e2a18a7e8083005401a8021032e0064020804f1f3a217c4c180770c6a4792027c0410042065c33680912592013a048c0410a861c0203bc3af009f005439f85e10b961b4412180731496463c59240418042006400a89c900823e741fe819700ee013a020c021002a01041ca80790f15010600a8197004227242a189ad0c6a17842e587cf008201e4048809b095a28c204dc5f7160227ec1e78a008123277c316921c80f307c400c4041832e005401089c90e7e0102027c54313ae27ec3278a00808328c42f08543135a18d431286c10b961b444eb8a05140221dc4fc8a0303de0642010c30d0033006448a804f063a0082018c15d1b310086027804100f20064010809106362e6c08b80cb0d5a31446078c43165600c460f40918d5a12bc2be8de3173618d46078c4318722ff460f836107924aa2010c02126d6006203cce1300320084027804100f231549b58c430a7e0cf203cc04f063a013c0108f85002a01e407f809080f3013c00c802107ce010431b80791f0a024439992d904fa028c3ae8c510ef6042c15f4079809e006401083e71f0a0c6c399804125b209f458b8bbd17c62f245ea860306ce178c24f877b033a438a020ce27009e0c7403c801900421a1c31b851507ce4dac065804f002a0104054809b043631542848a3d124e28ac3968a16808301e4027821b0032008434386370a2a0f9c9b5818f002a010404d8117014501063718117259627d44b28be317922ea40208bd4815327d45f3850917a9026e00c802126d6013c6214079809e0c7400c8021009e18dc343851507ce3e1400085ef016a310c965818f00f218dc01086870a2a17bc00c80b50152026a051c0a3165502d61b78403073502a605489ab08362632054c429083a31ca051c1ef0bc62ff44bd8c1f18a230b4301849f014a0d9c054409b8bc6006401083e70c6e1a1c28a809b16b22c9c4a98b630ae62cf204dc01900420f9c0f7809b0c06307a04dc1170bc63144616849f21c60d9c60f4079822e4b2c00a89f512ca2ef45f18bc906022ea41b3804185f2178c2ea877b077a061c3348115056a028c0e14031893e07bc018401f8bc2007a010c019122a01e400c80210156010462a92ed002a0ddc08b86ad032e29fc628809b188602ec00a837714fe31440e881e505ce02d205dc16324360d9205ad2ed06ee045c0cb806514fe07442cb80fd0f6d02ae087802c80ef18d44d64021802a00647138021005a07945058c5514fe07444bd8b9b18a201dc616409b893e1424088876480f326e4020804f00d611f40a94077830602947ed404f805a01060878018804315f414c80ce803301040168b2b0032010403b80790d0a070420a86370042026c0168015009e1c6461c80ab188603045cd40ab9f0a0062027c02d063a00547c2804f17ba2ef45f18bd5179a2ed45d48361079213fc28e409b805a026a010c02d022e005428a81d7181e086c1bb83111f0a4924621802116f22c5c4a98b3d16c613fc052829126f900860108bfd016a02ac62540b58572127c5ee8bbd179204c427f83050a3a13443c9839d01b502ae0f785e509421b9c3bb8c2d0ae225ea03cc041005a045c18e80770032005403c86ad01563e1406580b48157008408b8a3d147227844fa8a25143e28fc25081ef06c21794169407980ee010400c8637002a1a1c28a8e27005a4b2c3718021022e0c74607821b0bca01e41888c4b094202ac5ac8b1712a62e0c59e812116c502ae18e80ab03de02ec2818c54817704c425087df0ac63152055c0ab17b901e60168a3d1472278424a89f480ef006403c81c1085a10542ab827d0c6e202c342838d00ee) (q (ReplayFast.packedGroup 6 0x3e40214021a31200cc0508089004202a6267809e804302240008033006249a48c480a1151618741f985e10f6a2a8c26780210ba6175433e8ce7014718648d28a0701460a144008671048a2c0a051d1771b0204b422085f9264e3122044d18901422a2c1f9803324d200042f080a30f6a2afc31087cd0112393c2eb40898002008404480a583963da2051caa3052604e2050c553080100a630c80288137496404d409fa3b60f2c8ee409b8c32476c8ee91a523ae4152048c3ed054102362b2801e8113262447e88d3131d01ee49488b304e60efa03bc5e10be2381a03ac55b21e901ce15892e880bf06ec6f3403f91b2175a019c3a90ffe186400483a90f86005409f815a80634624016402f93f6090c58d4021805e263c1d188fd020a262200cca2102222a6a004c019228235cc00c80090d0a008401f80311fde2bec2bd8469006601cc0e040338066026a018c0190042005435040218032002434281f30c2218dc2f780211fde044c01891f704fa00040e0805900d6083420a810b26c2017c03a87190816177c7b58707093601ec03b80a280f70e9c53385ad230101de240889880eb00640048021006247dc035805f038215ec34280738a2610fa02fc1c10af6121c7f7403180120084018803382260e42018c0090042026c00c40218032002434281f30c22005401091f704fa0704035820d024604fc11c82d9010a020c3c4803300621c6486a4031803218440f98015027e08e4041808500d618dc2f7843f00620e243d940338d0a18dc28a82c900ed00860198015024e0082019c019032e0024342861103e618dc00a85ef0aa6008409f82390002017c03d807500661d1c0ee8f6b0e0e01cc041820b02ce198c41588351032209c2178df9086d01ce00a81dd001200cc039407b80be00240108637002a04fc2f785530d0a01d4019807b0416198c1e2843e80f700540ee8072806701ac01940758032184400a81f304720214044808b03ba02d202fc009002a05d202dc5f511cd008600a8021027e00646b5806b0c2207cc11c8085010600540ee870702920282010c015027e00643ce866103e635ac004861108c208e2004c01900ea002403e8d83030a0b5c2ec91950cf648f2004c0750032005403d80211c4e00248fb827d0246016403583e700020a2434586ed0e0e19742ae83fb0122260c1af805e801301ec00a812700f60234001801900ea0084709801503ca065c71381f30c6e31e4255805b06be000440e868b01f2002402c805f082a0b444c140098e0e1a2c40e8001002a0274004875705620b0c17289831c1a22bc42188c7068e1b32046c08d072201ea046c01903e6184403a8bc7046a008470981971c4e18dc63c84ab06be13c4000881d0d16486c33d8983081a017c33081d28043006400a807500f6027c04681f30c2247dc03580a504fa078c0d98655004102962f78637003207cc03a807b013e47dc035808d09ce000c09186870a2a0fcc86a408d803247dc13e81f3002a4a0c5e38083011a00648fb806b00b2048c0858015014a078c6fa40a5906a209c41283cb0cb5027e03d8075003218dc04f806b06e607cc63c8390813f0064308807b00ea07cc31b85ef041e197c04f8391095602a41d8409f803207cc107866100f60054482927e80bf1c1c17188e900be2c02010c63706e611ac010841280f700643ce827d002a079403d4075802a006403a861103e601f44384075813e006430881f3002a08e4052806b010a020c05d807504160e4416c82f3011a0b2203ac015003218440f9823901061e7413e81e500e902ee00c861103e608e40528083010a01ac10b801503f23e140f280bb1c4e37d41bc8001036102ee00c861103e608e40528083010a01ac31b85ef017602a47ee40bb802a00647c281e50c2207cc11c80a5010601d2052c01923ee35ac1c880a5003200548fb81e50176389c0608073800203e438380728183006430881f30472022404580b4817717bc00c81f30c2235ac39f8637014a02a40f9820f0cc2197c8fb8329070102d625991f7002a37d4055c87f103d02a62639136814b0054052801924fe35aa052c01903e6222204dc01501361e7203dc00100f5028e3b288a281433c949994075800201d204fc015027d026e2bd81dd0e1d024604a831c811b15741444075833e01d4999407b833e20fa03bc35b05dd01ce84590791e9a1dbc0ca892c80db154c1d2405f8bea300202dc57d1ac900c61ab82ee804300542f78527027d00666b9801904fe008421881a2805700ac6328549152d00ae2a185411505008600c8637002a00ac34286d500be016c3d8806d005a2454010814f0196312c6168b9b1656282c5fe8c43181e13fc24e83630c0207bc018405b8056245400c806d005a00ac36a9321029e017c02d80cb1886312c6168b9b16562ff46078a7f18a212741b182f90c021682036c7890055017e7c28019005609fc4d3843b02261b543c4802d029e4c846258c2d17362cac5fe8c0f14fe3144250836305f218042f285a080b7034400c404f81ee027a015c8ab0032073401540419dde1efc7a6402b805a0ccc0158019002a0ea4518804100e602341218b1906422c82020c015146244cc4c5804100e6432c968806c8083013c00b8c40806b0ebc422402b911a0062010d2492669006600c860f00421a1454e8021122a) (ReplayFast.packedGroup 6 0x18445686370c22043406f854508be227400288a5110a227c42c866d03d605a2030cb051159017e02f803101da151400086190042002405a8c1113aa036a02fc03101da00042f0805f01be00542a2800108be01846088ad7181212743e28e27181a02dc60186330eca07ec23d40618a8a178406d83cb15b225b40678c1880bf018406f837100be151405182b10572032c59b8c1080c30dc402f889b02da229406888ac80bf18cc3368297185d00c607680310a5a49640768031016a15140008af300a722741e5889a806301842948061086600c42f886650c5e151400086190bc22bcc2eb85cb0baa0f1c3db86d10cd2014c503849f077a1dec15b8033056207ec6d483b515c9014e07680610062027c06f800103ee051c2a2809b0f8a18bc2a285e10b961b4438a847504ca0314029892d14f2017c53e40c5948a2b8c57c8ae481470ef45e18c46813f03b406f8001006201842a28e1301361f1431785e10bae1fb457983c70be2039c60c8c49188e3944613409b8c5e00042f080a280c315140189259000218bc2f085cb0da2018430c91db26fa281a030c0ed01be03b4000925908aa031404d403180c214a40848061013e20bc0008031005205f406940318a8a2bcc1e386650c5e17845e182b10062034a084c0ed00c2027c41780df0c5e15142f085cb0da2000457983c70cca04241588bc315c243ac53c40618042027c4178060821310cc17a409f813e14a404f862f0a8a03b42f08109021e0c0c8ee8e13022a091448e89e50b5227fa08ac62f127e2b342d48ada81a718bc2a285e10b961b4438a80d3048a014c4e440d3927e291457280d313a1043e2a2800115e60f1c2f8862f0bc200a405180e6821303b406f809f0a8a000457983c70be218bc2f080a3114a039e31785cb0da217542198375093a2f0c6e882b106a20d7c2c081fb127e2b3407385a915b1028e1e982b11786229204fc54501da000492c8af30cca18bc2f080a3013e476c03e816d0052061414e874c8147026c07680df24b2000433280c50f82028a062c147031e18bc2f085450bae1fb43db8057021230240628c0c821318bc2a285e10b961d8c0b689f0813718bc2a285e124b2172c3688001001e01848ed82b9221a4ab40848f1314890186076800124b2043c06f862f0bc20184537816d14f1018631785450bc2172c38a809b02320184971876481372b5c0b68ae080c318bc030809b1811043e31785450bc2172c368800112d624fc49682b921d504362f6836f08060dea076c0ed048621ca076c0ed104103fe336882f14e501366068b8b009a29ba07ecb91105e29d207bcadb118a2b5a078cb8b0e8a29ba076d2c7002a2162075d37915b1039e56d919715ad038e3f687b710ba4c22062c62f0ad64c248e99209055a007a02fc5e10c5e175c3db86230d021754673856b261204dc04d91d32412007c18b805f0189033e24e816d00c2033a06fc13b1ca9036e15c803e81a707440af4053823243ac3b282b10b7e4a9c02940d18afa1cba067c5bb042902d605a87fa81970fcc1cb40c18c820e8205ac3f10011012e02580de813713f449840758bc612d2026c58d023500ce2b2804c806336a41da400f801e01d4007803300620084048cc5d03c205e2007c091120e003a048c0910066026c979802081370244974809a8123003c048828102390246048809b8066133c01040918066462498a82b1001e00c42f585531e6e35dc2ec868b0b7a2e040488aeb01363cdc2ed85d90aa602d434284a91ab2359c03e867b1aba168a05ac4a901470a746b3409b8002023401f85f31195024617f800e811b0b1c310407380e2016a02fc0e700bd010e9988b0104d24be48db400f8122003a014ca05048a2b82010c859048a2082007c031006600040109189001e01cc014861100860f1c04f80a3023a19642c7802702f608bc98740438176117c05191b724b22c040508e27266100a6019918900e602ec007845f24b2008401880010bc200a404f902309360234134827917ca175c3cf80271ed205ec0e5812d00860f2c174801f09c23312046c11d0041010e4ea8c1d011a306a014c6210f96339c0218029160202d469c40738066003c22f918924b2008401880010c3208f4503809f0c6201cc05191b7160214ec92140738066008411e800f000201cc04d400f8042003c08e40bb9082150429b8bf8816b00fc054c2b125e500fe2f0803f0f9a18842d88d18807f1d8401f409b813e026a051c27925f1010e13491c722b646dc4018b108043462401992690002010c0518a8b0042260c22f84a901432c0431086310f9a2b8c3b0897723ce2662010c0a3008600cc05480332312008471380010086028c998845f15160282051c04300424624019926900620004051898308be15d45988005110d028e03687c503b9010e0109189006649a401880010c3217841f1886901462a2c59b89832662010c31180e9099e1a6c8d591db107a05841e783092485028e03e83e31e6e441c2338088814349a409c4021a31200cc93480310bc200844c180a1151602d41e384630e2e174c2ea867d19ce12a40198001099e028a05ac0010066462401080a11516260c93484cf005102860108983231200c4019800125d20ac40448abf095249a431087cd0ec2028458085bb06fa34e2050ca49148e4154461896c8113)))) (q (q (ReplayFast.packedGroup 6 0x10f4450825510b622744b0800d0d1610da014c8a10966005c09580011c26015c00880290f9a01a41e6806080d3000431085f500c31d3c44e4029802e49a400085e301120014964802880af384c683913300d209ec44e866d00c20f1c1e680d9150a212443182b1017a015a030d133113a17d47098d0704f619b41348b01150a02f202fc11900b7178c02f40578a8e3242028d2a300ed0106011914103e618640048017000212a431087cd0f961d84673876900a219142a38a6f14ea29c45408dcf08960d840208059223a0eb410880e900e21642028c0010c421f3400b80511746015c0fe847680af178c0858111055e2964083892c80a31864004801514ae0334580847715e618d408582af13ed0136605841f1869010600084d308960a147ac805a8073032c00cc02703c20e2a00bc019002e09f400a80390aba0d641444039802e186400480dd1b06008c00c827d038e1e740858001007205ac0298c53114d00e600b827d096600640e382c90c32002406e8d8323ee005409f8233010a020c7ee40238c3200240704019802e47dc035914104fa1e7408586190012000400c85350cba155c2ae89831ae6037492681a10129006630c8017001247dc035914104fa1e740858059002a000400c8d7301ba0a243a38d8301ce1dec453816b037a37fc3024019802e09f40d940178042005c09d801903b6452200cc017018600640288019002e000401380df0716042c0d481ab007205ac44e91b70082389c19780d11132008c932870c808304ec3a9829d0a3645ea00cc019050202bc00b8147031e000401380df016a042c254816b113a01042fa91390c42314c21e87cd119a223c45d4019802e000425980df021600e40b5889d08ae46dc2fa8019014612a45d180a080334aec071877b013d005e010801900ae006402683db009a48d400b874f00dd005e00c804d246a0dc400b8219007201bc8db809b00c10136010801900ae0064026805185023872026c02100320634008810b002e006400085e309660fcc01380391fba46dc15882c9098a384c33582190cda174a00cc021003201340c79133015e00041f180271c2e440a026c021024a006600084b308be008402682811a0e03bc25480190c42157430d8f9b0fa601441a081cb0d4614fc2cd404d804200e422f8001096646dc02680ef1ed6196403c84a917462c042a29377113101e6026802103b612cc07784070682000470988a1113a148444f404d807246dc010845f000201342548ba30172188405287cd08ee1d84062404d85b2008422f800100f218843e687950146013203cc3c72536028c1ae404d8022042c069401988be000403c801700320132052c10b0952000431087cd0ec203145d180a5019d02e600b80b88113022496485d681a74aec00b80d281cf46044d1870308090256259809508ed038e00b847680f31924322864100f1034e23b8dd1162102362128c0480a330dc6068051183901e6254808c809b117c00084a915ae13a456a4043960211dc10180c08033005422f8001095218843e58ce70bc61f340218761028e12cc631807901a60134011806304020062026cc09182230340268c0481a70a0497c40d186aa1574884404d82020132062cba30a7e031457240cfa36e12a431087d30d461f343b087950f9e2c0441d80a10c6a0ac4067845d15a2240c89140cf84062e345c88dcf171503164bc8c1d16aa303205cd2590022042c22f84a9046e11da05ac43b05024d0a051c55d0c11027e60d83cd1869022631782aa80ef300c20b8c0480bf172c9728764809b3f243e986a30cfa1f343ca85f1093a374427b93090df215ac27084df029646343a540438c6a09ac2eb4031a122137482140298bc6175c704845d02320d2a00fc01f14b609d44ab401f84da09bc4974011801e228c008826901da1e7400f40238bea02e200fc01124d203b401c91b68023004444c40198bc22b545f78bff17ee2fec317853f0ad60c2c03b82bd0e56007c08c845908b60a92008c031257600c407680010c32004400a80090f3a14b413e80230952151406d8af3003211da011c2af0c3200240b24011806215140008619013e01341ba801123ba46ac2fa8437079a23c431982b1118a48a407b40118062027c00888a1079a2272008c0ed000200c4014809f004e051c02683ed0a8a085c23b80890022046401186330b6223c415888c5185e03fc0214023800210dc44e4011848e2b6402f862b0bea35ec35788f10022008a044c0010a8a11dc018809f15ba305408c85f5160218d431880fd186901362a284a90112036c23b9347180a300408c85f5086e188405086350fa603c4351804c813f008407680310249022656e84eb15ad00a6018854500021864317802900be022487f843723b9022607680df0a8a178431785cb0da2175c0008af3011210dc60c8dd101c6046460e8a3314e10226018854500022bcc25485e10c5e172c36885d70fda1e7c2f88971182a30cc2988bc31ba230d41588119118a03f42d48c2280bf2b7421b8ad8805317842a2862f0bae1e7c076800115e60f1c03e805f06da071468682cb08821bfc1429177025a092c0448e2d005102260e282cb0bc2151431785d70f3e04b4125813b1149017e018808901d900c6018805f08520864713897c80bf03b402f852d004203b4018805f0a5a) (ReplayFast.packedGroup 6 0x13409e83e880c740240ab8ea280c340fc0ab8eda80af01340048065059e0a1a028c04d2309011e13b8046809b0a7c004c735001100b62f1853f0ba900360308ba300d2063c028800d00c6085c01684c3009a01f42658db1143a181c02b86dd013e1b042b7826080c32e8c034818f00a200340318217005a130c577807d0996018c0f78ba300d2063c028800d143a013402b806c80a3014442d806080c7000c031406d83061594322864904b6029c36085b30fea36ba034c06d00d201f2036c06d083e01a40019257002a00ba036c069174610540018315255d01a693180511746105403080ad2499018e1a48b1a80c307b40468bf280af0a2c2614053800604f2023c1f501a901160019256801f003c0b8403f889648c467a403d800603ac60f4039836e062201bc3f908d900a62b585fd19ce199c8e9821d01f5009603587c7000b17742e78005041d008e0238024801300247c5401f800600b200cc11902222b2c00a89e080230fbc5a78d9e801f16ac01e40058cb244a2001c0050006028c6c1800901b9000e00291411ae600040088003216a228c39f8f850d16065c45586df0aea0f4492c80530171000e0028033000a450407c8d7303e6000400880dd001e185411a801911461cfc7c284ab0d16065c90d85750f86000c00f8707130602e4455401f80d60fb404e4019a5ee003e238800501ba45046b981f3002a004409f8235229e08cc302860b059a39142c488a31f0a07741a18707001e435c2d382e50dc1003e4c987071ae600544518f85032e19b409f80f90002003c40e802300b202e404580ab006e2052007c68b0e0e000440e800f08be018c92686bd082a007a007c70711ba234435681290731001600880050146228c010800f246a0f6c33c806e801f006405180210022228c0079235077201bc06480c7134e01a200cc0a30022228c39f80210002003c57883e3004e48d41dc805900de032406382d104aa1d5405d835d15d61a2c44282f707660ac431186950032228441e889a803323441c188ea801f44cc09240058002004400290b51146008439f800f06b208f42ba8019258a044c62e82b105060bfc08582c500da1d1c9348af1039600a444e889b079600fa014c8bf0112214a00cc005216a00843e2800f800a42d401080111146003c30a85c70122078401c87f70715003e00290b500320044451873f0b0600840008afd07e602ec455845f113a226c44c800f0796109408f851f1c56030a00cd0b50022228c4358020800b00640028db3004100160008011028e36cc45180050c2a04ec9628113212a0b6c16f82dd08e20b1438390c120f240047a6856920a2430c19880450d5206fc39c4005802236cc451873f047a258400080bd0052001434583c50aea015c450845f1066226a02bc70715e221b4487890911ba23448128060805336cc05e870715e20044451873f047a258400082830b120f142ba802903ee445c96186611a0a1d1c92683410bae1f3480180b511ed00a60088db3114608f41e2857508e21cfc141870712c2154c14e86e10052384495285a50e1e44e2014c70715e200043a385d70f9a400c02b88dc803300640728021804222aa00cc029014a171c00c402981820004052873f01ca2bc438380270052001445588a108be227444d8621083e1f343b080af01524152014c707000200a4450889d1136107c03988ac805311c41418583000201e42e08f050051030600888a30d920d7416289ae817b21ac05240af8d1616f440e85d680f31c1c43688dd102a02bc03c88d0815f0cec48940a58022228a019c4cb0011007e54580a50c8618843e986a30f9a1ea43b087cf0bc202f432583d7126a007c0d68385094200ca052c6210fa61a8c5798b01018202ba031cbcb13262afc2f086210f9a1f3c3b080a5017a018c576837f0206336466e810519b502f68978592814b224c05285ca8113069c4bd4023801211b40448023017902e60118b0080c3128403040898ce60222039c3610172112c03940ad8bd218dc34180ac8187393c58040bd903a2c0205cc5f108961c0c873911c800f45c4003405780ae303a05ac67306721c82057ccd305d231a44148cba814b1c442a185371399028e85a83e5049e1cd432686570cb204d43aa822881430f24510409f9812107c619409b888a289a04ac16f036502262bf86d280c317fc03040858bc614fc021407d8632303a008c011044101e61b0875880ef18bc94940718e5233d2021c5ff0ad6010a030c361242a0e6202bcf1d0731013e317856b0fd1010e22582bc8083112c66f402988da19fa00bc3ef0921004600b84b30052049c020802122821e7411d8010808312cc00b8029024e186401080091ae614b414e8d83008100a600b883f0a8e12cc00b80150256000401480431136013c1e5889d07b61152027c83f096604ac027801106b207841f98f24809f226c70e8269009e226421280da809f387432c804e80874a345b7801080530054450802911360f3c00a80010052005c02b926900de48d4450889b09d6226420f803f05620c8c1a0889d0bea148402180a1235a218202bc01500022284014889b09d6226420f8017087a015c030889d00d2143c2de866d106616d417d88e880d301f430b91630f0604d43a68d4480c310f42fa86210f9a1d846c3806305620164113832880af)) (q (ReplayFast.packedGroup 6 0x24c00280168073007c1fb8098800f00fc00f801500020094009803b006607e40748007007200861e3809700b2008450040398092007a010c039003a370c00840078002276c4ee89e30042276438e80071b8500fe00f803b002a0004012800d002600cc022803f003e0114024c3f70c75011600f80150076000401280430446004c0198471029a0e7c513825125ee00ac2c38c190ad64112021c9db13ba0f244ec403f93ba276c6e589e28027000c01980150b32004a01ed0f9003d00ee6ea801e807300540198a0c806b00cc00a80350136288a01ac01503f2110c22980688063012c00f402f8922007a011c2b1004500b6016801e8013005400440238792008a010c001004100ae00a8a088047107c038401f803e22aa010c249003f000c076401787860082008c01f1baa007c60a8017001a108c008896c802f007c0188003163a00044fe801f002e132c61085fd0056307460a801515b2179c27d856b182e33f41fb85cd00c643e481d80350cae29c413882bd088210346574017982a00ac60e800113fa005456c8003163a007c00b8021082e008c60c8039182e00bc014801d263e308201cc003163a305400b80210046306430084170056307400089fd002a2b642f3801f099630842368caf0ad643242bf9329028a29c482982710a8608741b54023a5ee007a00bcc15002e305c011800113fa005456c827104e629c44b680bf2075008e00089fd003e005c60b802b183a005456c85e707ee018c5f7873f068e008c60d40178056307400089fd002a2b640018b1d003e00bc00e931f07de0dbc00b8c2116c230644b68423005100be0158c1d000227f400a8ad900062c7400f841f005e30840148031a5ee3062017c4cb003d00ae128801e8047007c0118c1d0c6210840c584cb1841007e01d803c801f0a6c007833f04c642b42219048803300641f58b4f1f9500665b78a850056213c0108003058210e43a783ed08fa01ac1a8805906be182429a85590aba153c00f92d900f648bc31986230baa18942e586970e4a1afc01780390062006410381e90099006600c811909721bcc54f403180b6017c01880190c062a7a01ccadd12822b4c98e8af48063172c36885d500b6017c00c8ac103d2015a017cd3b15fe26dc5ea8857156500ae160843907da0d442ee83290cbe445a009c0010025008601883e100620084025806f182600742fd8039001a308c22583c9005633d4038803f0fde0ac41a083f70db20eac176402b8062008c615806f0ac215946b28c28804301bc018802b184a00842e48c2707ea36fc17f83410882337c6154021805e000c6128adb006201cc01883f7182601bc61185fb163e178c317802b09220044613801d016e0034010402b805600e60178dd500c100ae0188251184600e4037804500561cfc614402b984a25bc01884231856179c015853f07c2304c02192f7184d01164b78423006200ac01c85e7185601b43f6806f16b60f846094039805e2b6a018c061005f005400089fe8057000402a801513fd008624e81e90b8601d423d8695040a373a007c00f1832008416a40238aa61a2487c926d05fa132c2e690d705ca1cfc96a4021833600c200ec00316360074606800113f6005456b80450042304497b83e11baa0fdc6048c01001a301417085cd0046301c09781ff0109008e6ea8c0507c2300400a8d71003a3034031903b17da00ac5af804e804300044fd80150996011200ec251181e00bc1288015008900060008003028e04f200dd2f7028100060118001044608740988049028e006c0108ae109960f846ea849115d22b6456e83ef0eda2b5a00dc0030856008c000821d02a2056403c814703c641fa000c001003601f2000c049028e000400e802109960f846ea8ae915b22b742258066803b00cc0008ebf0046090c0018fd90072021c041900b1b0a3dcc14d80b120860b3c00e808b03920b8201cc0330002008c06e803880fb37d403c814703c5011e023829a80f3008c12882431155018e161938b0b9a0b82012c3ef004a01ac2e785d11255012603184cb047e000c596807925ee0fdc59283e10e4643e41708b1d165219542e68049081e2c9a03cc1f9028e375402840498a06159429b844b16b601243f881510f75018e0a3806280e70944615406f985e00cc265806080db14dc223406995ba00cc517402d87aa4bd2014c12f03fe18bc014802c8077005401d406788e2414a017c003005d00ee001803a80cb000c99b406380064d2a030c0031499015e29c82b680a32804001934d164100961f78024809b21ec0018b168033006452a4049a542094c2fc401980322dca011c00310e50026033804d001201440308013004601a476d4023809a04f4004805100c2004c81f805720fa06e4024806d2022275c506891d044a01ac4fd8feb084e035c01186a90d5e1ac436186290d3a03d40ec844f068a372202bc061009a04f402b808100c5015e026800900a20184009806f00ae1864143806480df3cf40f2818f050e1efa02bc06100120144009804d03f204f479e88170d5e18ac02b863b0491015e02b928100fd01b602481b901023ea40798fea80d3013409e808300c718ec4eb4061809a04f4034806100c602041f44061827a0134034806100a20024033801d00da3cac0598fd680db08740ab8b071d92095c74b40698106) (q (ReplayFast.packedGroup 4 0x840048471002d00260178033004e002400582db1fb9002e01a8039005a0084017803d0caa004c2e6840f0afe19640da80950066008400d8037004a00bc005800e8073008401280130ba200d47ad8265053500d601681e11ed200140958013005a006c2e684f506ba002200fc063003d00ce97a801e805b1c8c00f40259672007a010c735003d006e24b801e802b0fdc00f401385c2007a004c01f07c2007c1fb92f70f31001e00f83f7003e4bdc003802707c223ba003c01f000e1cd4000800313ae014c827821d053e4262003c01f1baa007c1f0801f00124bdc0008799000d002600f92f70e6a0024002802d009600443cc8001140a280c0328a0900820142004c251003d0016001801f07c200cc0238004800f007400883c91401001603f801f002a006c00f8013000e00e400f800501d200540008025002600ec0104005803e004c0038009000a083c2e8803500730fdc7d44035a39e007a015c0011419002600f8039000e004c7c780150002009401d8033011e002423880431f5600ac0508a268057007c019844b04a24bdc0158587006a306201cc015000200ec50040358ad63d42002c00700263e3c000803b0066196433084711f5600d4002801f011e44a42e78016800b007c01d80010026001c0198f8f08e23eac01a86610072) (ReplayFast.packedGroup 3 0x2a006c016802f000e0d04001803300160024002800100222724012805116d228242a1844b19be003c0188021001a274c03b4007805e006c0168007000600cc0058009000a0004008802500a22da450483470026006400f800d010a003a009c00113f1000e001802d000a002401780250002002c504856b0026003c00d8051002e003420b805c802f009427d8001002d004e00280330012004400580310ab6004c00d801d0b9a014401183b0804b00045024021800a00cc00480110062006c00e83c900a1005e4e8800113ae00a4502400f8002280a005c009004200aa004c0130b9e00f432b80330036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34401 : (runProg 6 (evenMask 217) (s34401,get4 s34401 0) p34401).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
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
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3922 := (m.poolC true [31] [2, 4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6277 := (m.poolC false [12, 43] [57] 0 0 (by decide))
  have Z6279 := (m.poolC false [12, 43] [60] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h64 h69 h76 h96 h100 h116
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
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
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R u69 (R Z3922 u32 32) 69) u96 96)
  have u70 := (R u71 (R u69 (R u65 Z221 65) 69) 71)
  have u77 := (R u71 (R u69 (R u65 Z231 65) 69) 71)
  have u85 := (R u71 (R u69 (R u65 Z232 65) 69) 71)
  have u101 := (R u71 (R u69 (R u65 Z233 65) 69) 71)
  have good : Claims4 f s34401 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R u69 (R Z4072 u32 32) 69) u96 96),(R (R Z7393 u77 77) u116 116),(R u1 Z5 1)⟩,⟨(R u28 Z1300 28),(R (R Z5120 u32 32) u96 96),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2310,(R (R Z5608 u32 32) u96 96),Z2310,Z2310⟩,⟨(R u57 Z3033 57),(R Z6452 u85 85),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 Z573 76),(R u69 Z4356 69),(R Z7716 u116 116),(R u76 Z573 76)⟩,⟨(R u126 Z1546 126),(R (R Z5246 u32 32) u96 96),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2475 u64 64),Z5739,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3260,Z6759,Z3260,Z3260⟩⟩,⟨⟨(R u1 Z825 1),(R u69 Z4688 69),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1894 u5 5),Z5408,(R Z1894 u5 5),(R Z1894 u5 5)⟩,⟨Z2671,Z5817,Z2671,Z2671⟩,⟨Z3521,(R Z6909 u70 70),Z3521,Z3521⟩⟩,⟨⟨Z1030,Z5004,Z1030,Z1030⟩,⟨Z2160,Z5505,Z2160,Z2160⟩,⟨(R Z2873 u87 87),Z6028,(R Z2873 u87 87),(R Z2873 u87 87)⟩,⟨Z3753,Z7167,Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u36 36),(R (R u69 (R Z4140 u32 32) 69) u96 96),Z7497,(R (R Z164 u3 3) u36 36)⟩,⟨(R u28 Z1348 28),Z5156,(R u28 Z1348 28),(R u28 Z1348 28)⟩,⟨(R u62 Z2362 62),(R (R Z5624 u32 32) u96 96),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨(R Z3092 u64 64),Z6532,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z603,(R (R u69 (R Z4444 u32 32) 69) u96 96),(R Z7794 u116 116),Z603⟩,⟨(R (R Z1605 u79 79) u87 87),Z5286,(R (R Z1605 u79 79) u87 87),(R (R Z1605 u79 79) u87 87)⟩,⟨(R u57 Z2518 57),Z5756,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3333,(R Z6787 u101 101),Z3333,Z3333⟩⟩,⟨⟨Z905,Z4911,Z905,Z905⟩,⟨(R Z1971 u101 101),(R (R Z5436 u32 32) u96 96),(R Z1971 u101 101),(R Z1971 u101 101)⟩,⟨Z2738,Z5840,Z2738,Z2738⟩,⟨Z3583,(R Z6942 u70 70),Z3583,Z3583⟩⟩,⟨⟨Z1098,Z5024,Z1098,Z1098⟩,⟨Z2198,Z5534,Z2198,Z2198⟩,⟨Z2924,(R Z6172 u77 77),Z2924,Z2924⟩,⟨Z3787,(R (R Z7236 u85 85) u116 116),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u7 Z336 7),(R u69 Z4212 69),Z7602,(R u7 Z336 7)⟩,⟨(R u28 Z1398 28),Z5191,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2401,(R (R Z5640 u32 32) u96 96),Z2401,Z2401⟩,⟨(R u62 Z3182 62),(R Z6661 u101 101),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z675,(R u69 Z4552 69),(R Z7844 u116 116),Z675⟩,⟨(R u100 Z1749 100),Z5308,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2582,Z5777,Z2582,Z2582⟩,⟨Z3385,Z6817,Z3385,Z3385⟩⟩,⟨⟨(R (R Z967 u67 67) u81 81),Z4950,(R (R Z967 u67 67) u81 81),(R (R Z967 u67 67) u81 81)⟩,⟨Z2030,Z5464,Z2030,Z2030⟩,⟨(R u62 Z2786 62),Z5861,(R u62 Z2786 62),(R u62 Z2786 62)⟩,⟨Z3644,(R (R Z7007 u70 70) u116 116),Z3644,Z3644⟩⟩,⟨⟨(R u7 Z1143 7),Z5052,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2239,Z5560,Z2239,Z2239⟩,⟨(R u57 Z2947 57),(R (R Z6272 u77 77) u101 101),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z3835,(R Z7288 u116 116),Z3835,Z3835⟩⟩⟩,⟨⟨⟨Z459,(R u69 Z4284 69),(R Z7653 u85 85),Z459⟩,⟨(R Z1495 u85 85),Z5229,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2427,Z5712,Z2427,Z2427⟩,⟨(R u126 Z3209 126),(R (R Z6719 u70 70) u85 85),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z720 7),(R u69 Z4624 69),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1849 100),(R (R Z5347 u32 32) u96 96),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2635,Z5795,Z2635,Z2635⟩,⟨Z3449,(R Z6857 u101 101),Z3449,Z3449⟩⟩,⟨⟨Z983,Z4975,Z983,Z983⟩,⟨(R u57 Z2086 57),Z5484,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2825,Z5942,Z2825,Z2825⟩,⟨Z3708,(R (R Z7066 u77 77) u116 116),Z3708,Z3708⟩⟩,⟨⟨(R (R (R Z1232 u72 72) u87 87) u96 96),Z5100,(R (R (R Z1232 u72 72) u87 87) u96 96),(R (R (R Z1232 u72 72) u87 87) u96 96)⟩,⟨(R u100 Z2276 100),Z5581,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6356 u85 85),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,⟨Z3876,(R (R (R Z7341 u77 77) u85 85) u116 116),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u69 Z4092 69),Z7419,(R u1 Z16 1)⟩,⟨Z1322,(R (R Z5124 u32 32) u96 96),Z1322,Z1322⟩,⟨Z2320,(R (R Z5612 u32 32) u96 96),Z2320,Z2320⟩,⟨(R u121 Z3047 121),(R (R Z6472 u85 85) u101 101),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u76 Z579 76),(R u69 Z4392 69),Z7727,(R u76 Z579 76)⟩,⟨Z1565,Z5262,Z1565,Z1565⟩,⟨Z2485,Z5743,Z2485,Z2485⟩,⟨(R u126 Z3301 126),(R Z6764 u77 77),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z833,(R u69 Z4704 69),Z833,Z833⟩,⟨Z1925,Z5421,Z1925,Z1925⟩,⟨Z2679,Z5822,Z2679,Z2679⟩,⟨Z3531,(R (R Z6915 u70 70) u116 116),Z3531,Z3531⟩⟩,⟨⟨(R Z1046 u5 5),Z5008,(R Z1046 u5 5),(R Z1046 u5 5)⟩,⟨Z2171,(R (R Z5510 u32 32) u96 96),Z2171,Z2171⟩,⟨(R (R Z2877 u87 87) u103 103),(R Z6048 u70 70),(R (R Z2877 u87 87) u103 103),(R (R Z2877 u87 87) u103 103)⟩,⟨Z3757,(R Z7184 u77 77),Z3757,Z3757⟩⟩⟩,⟨⟨⟨Z263,(R u69 Z4160 69),Z7518,Z263⟩,⟨Z1367,Z5165,Z1367,Z1367⟩,⟨(R u62 Z2368 62),(R (R Z5628 u32 32) u96 96),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨(R (R Z3121 u92 92) u116 116),Z6584,(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩⟩,⟨⟨(R Z620 u5 5),(R (R u69 (R Z4460 u32 32) 69) u96 96),(R Z7817 u116 116),(R Z620 u5 5)⟩,⟨(R u1 Z1672 1),Z5296,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2525 57),Z5764,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3351,Z6795,Z3351,Z3351⟩⟩,⟨⟨(R (R Z914 u66 66) u81 81),Z4921,(R (R Z914 u66 66) u81 81),(R (R Z914 u66 66) u81 81)⟩,⟨(R (R Z1975 u70 70) u101 101),(R (R Z5440 u32 32) u96 96),(R (R Z1975 u70 70) u101 101),(R (R Z1975 u70 70) u101 101)⟩,⟨Z2744,Z5846,Z2744,Z2744⟩,⟨Z3593,(R (R Z6959 u70 70) u85 85),Z3593,Z3593⟩⟩,⟨⟨Z1113,Z5033,Z1113,Z1113⟩,⟨Z2209,Z5540,Z2209,Z2209⟩,⟨Z2928,Z6200,Z2928,Z2928⟩,⟨Z3803,Z7261,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u7 Z340 7),(R u69 Z4228 69),Z7615,(R u7 Z340 7)⟩,⟨(R u28 (R Z1418 u12 12) 28),Z5204,(R u28 (R Z1418 u12 12) 28),(R u28 (R Z1418 u12 12) 28)⟩,⟨Z2406,(R (R Z5644 u32 32) u96 96),Z2406,Z2406⟩,⟨(R u62 Z3193 62),Z6680,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z691,(R u69 Z4568 69),(R Z7852 u116 116),Z691⟩,⟨(R (R Z1763 u66 66) u97 97),Z5318,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨Z2605,Z5782,Z2605,Z2605⟩,⟨Z3413,(R Z6825 u85 85),Z3413,Z3413⟩⟩,⟨⟨Z971,Z4956,Z971,Z971⟩,⟨Z2046,Z5468,Z2046,Z2046⟩,⟨(R u62 Z2792 62),Z5865,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3651,(R (R (R Z7025 u70 70) u101 101) u116 116),Z3651,Z3651⟩⟩,⟨⟨(R u7 Z1149 7),(R (R Z5060 u32 32) u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2243,Z5564,Z2243,Z2243⟩,⟨(R u121 Z2953 121),(R Z6284 u77 77),(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z3854,(R (R Z7295 u77 77) u85 85),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u76 Z479 76),(R u69 Z4300 69),(R (R Z7658 u85 85) u116 116),(R u76 Z479 76)⟩,⟨Z1500,Z5233,Z1500,Z1500⟩,⟨Z2439,Z5716,Z2439,Z2439⟩,⟨Z3229,(R Z6728 u70 70),Z3229,Z3229⟩⟩,⟨⟨Z758,(R u69 Z4640 69),Z758,Z758⟩,⟨(R u100 Z1859 100),(R (R Z5351 u32 32) u96 96),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2657,Z5800,Z2657,Z2657⟩,⟨Z3469,(R Z6869 u101 101),Z3469,Z3469⟩⟩,⟨⟨(R u28 Z988 28),(R (R Z4980 u32 32) u96 96),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u57 Z2100 57),Z5491,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2829,Z5980,Z2829,Z2829⟩,⟨Z3716,Z7073,Z3716,Z3716⟩⟩,⟨⟨(R u57 Z1239 57),Z5106,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u76 Z2281 76),Z5585,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6392,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨Z3880,(R (R Z7364 u77 77) u101 101),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R u69 Z4108 69),Z7457,(R u1 Z39 1)⟩,⟨(R Z1338 u92 92),Z5140,(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨(R (R Z2346 u77 77) u101 101),(R (R Z5616 u32 32) u96 96),(R (R Z2346 u77 77) u101 101),(R (R Z2346 u77 77) u101 101)⟩,⟨(R u121 Z3057 121),(R (R Z6488 u85 85) u116 116),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u76 Z587 76),(R u69 Z4408 69),(R Z7780 u116 116),(R u76 Z587 76)⟩,⟨Z1571,Z5267,Z1571,Z1571⟩,⟨Z2500,Z5747,Z2500,Z2500⟩,⟨Z3317,(R Z6770 u77 77),Z3317,Z3317⟩⟩,⟨⟨Z877,(R u69 Z4720 69),Z877,Z877⟩,⟨Z1931,Z5425,Z1931,Z1931⟩,⟨Z2719,Z5830,Z2719,Z2719⟩,⟨Z3550,(R (R (R Z6926 u70 70) u77 77) u101 101),Z3550,Z3550⟩⟩,⟨⟨Z1077,Z5013,Z1077,Z1077⟩,⟨Z2186,(R (R Z5514 u32 32) u96 96),Z2186,Z2186⟩,⟨Z2888,(R Z6067 u70 70),Z2888,Z2888⟩,⟨Z3763,Z7199,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R Z270 u5 5),(R u69 Z4176 69),(R Z7562 u116 116),(R Z270 u5 5)⟩,⟨Z1385,Z5178,Z1385,Z1385⟩,⟨(R u126 Z2384 126),(R (R Z5632 u32 32) u96 96),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6597,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z653,(R u69 Z4520 69),(R Z7828 u116 116),Z653⟩,⟨Z1712,Z5300,Z1712,Z1712⟩,⟨(R (R Z2556 u81 81) u97 97),Z5768,(R (R Z2556 u81 81) u97 97),(R (R Z2556 u81 81) u97 97)⟩,⟨Z3357,Z6807,Z3357,Z3357⟩⟩,⟨⟨Z926,Z4927,Z926,Z926⟩,⟨(R u7 Z1986 7),Z5455,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2770 u85 85) u101 101),Z5852,(R (R Z2770 u85 85) u101 101),(R (R Z2770 u85 85) u101 101)⟩,⟨Z3609,(R (R (R Z6976 u70 70) u85 85) u101 101),Z3609,Z3609⟩⟩,⟨⟨(R (R Z1125 u70 70) u85 85),Z5038,(R (R Z1125 u70 70) u85 85),(R (R Z1125 u70 70) u85 85)⟩,⟨Z2220,Z5544,Z2220,Z2220⟩,⟨(R u57 Z2938 57),Z6232,(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3823,(R Z7266 u101 101),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u7 Z344 7),(R u69 Z4244 69),(R Z7628 u116 116),(R u7 Z344 7)⟩,⟨Z1455,Z5216,Z1455,Z1455⟩,⟨Z2411,(R (R Z5648 u32 32) u96 96),Z2411,Z2411⟩,⟨(R u126 Z3198 126),(R Z6704 u116 116),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R (R Z702 u70 70) u77 77),(R u69 Z4584 69),(R (R Z702 u70 70) u77 77),(R (R Z702 u70 70) u77 77)⟩,⟨(R (R Z1788 u3 3) u36 36),Z5337,(R (R Z1788 u3 3) u36 36),(R (R Z1788 u3 3) u36 36)⟩,⟨Z2611,Z5786,Z2611,Z2611⟩,⟨Z3427,(R Z6833 u101 101),Z3427,Z3427⟩⟩,⟨⟨(R u28 Z975 28),Z4963,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z2054,Z5474,Z2054,Z2054⟩,⟨(R u126 Z2807 126),Z5869,(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3672,(R Z7037 u77 77),Z3672,Z3672⟩⟩,⟨⟨Z1195,(R (R Z5075 u32 32) u96 96),Z1195,Z1195⟩,⟨(R Z2263 u36 36),Z5572,(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨(R u121 Z2957 121),(R Z6304 u85 85),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z3861,(R (R Z7305 u77 77) u116 116),Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z493,(R u69 Z4316 69),(R Z7672 u85 85),Z493⟩,⟨(R u62 Z1518 62),(R (R Z5238 u32 32) u96 96),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R (R Z2452 u79 79) u103 103),Z5728,(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,⟨(R Z3233 u64 64),(R Z6736 u85 85),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z780 u12 12),(R u69 Z4656 69),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R (R u100 Z1867 100) u116 116),Z5380,(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨(R Z2661 u116 116),Z5808,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3475,Z6882,Z3475,Z3475⟩⟩,⟨⟨Z999,(R (R Z4984 u32 32) u96 96),Z999,Z999⟩,⟨(R u121 Z2121 121),Z5496,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2839,Z6001,Z2839,Z2839⟩,⟨Z3727,Z7081,Z3727,Z3727⟩⟩,⟨⟨(R u57 Z1250 57),Z5110,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u100 Z2285 100),(R (R Z5600 u32 32) u96 96),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R u57 Z3019 57),Z6408,(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨Z3884,(R Z7379 u77 77),Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R u69 Z4124 69),(R Z7481 u116 116),(R u1 Z45 1)⟩,⟨(R u28 Z1343 28),Z5148,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R u62 Z2354 62),(R (R Z5620 u32 32) u96 96),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3071,(R Z6512 u101 101),Z3071,Z3071⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R (R u69 (R Z4428 u32 32) 69) u96 96),Z7787,(R (R u76 Z596 76) u92 92)⟩,⟨(R (R (R Z1600 u79 79) u87 87) u96 96),Z5275,(R (R (R Z1600 u79 79) u87 87) u96 96),(R (R (R Z1600 u79 79) u87 87) u96 96)⟩,⟨Z2506,Z5752,Z2506,Z2506⟩,⟨Z3322,(R Z6776 u77 77),Z3322,Z3322⟩⟩,⟨⟨Z882,Z4904,Z882,Z882⟩,⟨Z1945,(R (R Z5432 u32 32) u96 96),Z1945,Z1945⟩,⟨Z2726,Z5834,Z2726,Z2726⟩,⟨Z3570,(R Z6933 u70 70),Z3570,Z3570⟩⟩,⟨⟨Z1082,Z5017,Z1082,Z1082⟩,⟨Z2190,(R (R Z5518 u32 32) u96 96),Z2190,Z2190⟩,⟨(R Z2902 u64 64),(R Z6084 u70 70),(R Z2902 u64 64),(R Z2902 u64 64)⟩,⟨Z3780,(R Z7225 u116 116),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u7 Z315 7),(R u69 Z4192 69),Z7584,(R u7 Z315 7)⟩,⟨(R Z1391 u92 92),Z5185,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u126 Z2391 126),(R (R Z5636 u32 32) u96 96),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6644,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z658,(R u69 Z4536 69),(R (R Z7835 u101 101) u116 116),Z658⟩,⟨Z1729,Z5304,Z1729,Z1729⟩,⟨Z2564,Z5772,Z2564,Z2564⟩,⟨Z3376,Z6813,Z3376,Z3376⟩⟩,⟨⟨(R Z943 u3 3),Z4934,(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R u7 Z1993 7),Z5460,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 Z2777 62),Z5857,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3620,(R (R Z6990 u70 70) u116 116),Z3620,Z3620⟩⟩,⟨⟨(R u7 Z1135 7),Z5046,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2233,Z5551,Z2233,Z2233⟩,⟨(R u57 Z2942 57),(R (R Z6248 u77 77) u85 85),(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨Z3828,(R Z7278 u101 101),Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z440,(R (R u69 (R Z4264 u32 32) 69) u96 96),(R (R Z7637 u85 85) u101 101),Z440⟩,⟨Z1464,(R (R Z5222 u32 32) u96 96),Z1464,Z1464⟩,⟨Z2418,(R (R Z5652 u32 32) u96 96),Z2418,Z2418⟩,⟨(R u126 Z3203 126),(R Z6714 u70 70),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z710 7),(R u69 Z4608 69),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u103 103),(R (R Z5343 u32 32) u96 96),(R (R (R Z1817 u67 67) u97 97) u103 103),(R (R (R Z1817 u67 67) u97 97) u103 103)⟩,⟨Z2620,Z5791,Z2620,Z2620⟩,⟨Z3443,(R Z6850 u101 101),Z3443,Z3443⟩⟩,⟨⟨(R u28 Z979 28),Z4969,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z2070,Z5479,Z2070,Z2070⟩,⟨(R u126 Z2815 126),(R Z5890 u77 77),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3690,(R (R Z7056 u77 77) u85 85),Z3690,Z3690⟩⟩,⟨⟨(R Z1207 u32 32),Z5092,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u76 Z2272 76),Z5577,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u121 Z2961 121),(R Z6328 u101 101),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨Z3868,(R (R Z7330 u77 77) u116 116),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R (R Z518 u3 3) u12 12),(R u69 Z4336 69),(R (R Z7683 u85 85) u116 116),(R (R Z518 u3 3) u12 12)⟩,⟨(R u126 Z1535 126),(R (R Z5242 u32 32) u96 96),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2459,Z5734,Z2459,Z2459⟩,⟨Z3254,Z6753,Z3254,Z3254⟩⟩,⟨⟨(R (R (R Z808 u72 72) u79 79) u96 96),(R u69 Z4672 69),(R (R (R Z808 u72 72) u79 79) u96 96),(R (R (R Z808 u72 72) u79 79) u96 96)⟩,⟨Z1879,Z5393,Z1879,Z1879⟩,⟨Z2665,Z5812,Z2665,Z2665⟩,⟨Z3501,(R (R Z6895 u70 70) u101 101),Z3501,Z3501⟩⟩,⟨⟨(R (R Z1018 u92 92) u116 116),(R (R Z4988 u32 32) u96 96),(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨Z2151,Z5501,Z2151,Z2151⟩,⟨Z2853,Z6012,Z2853,Z2853⟩,⟨Z3738,Z7148,Z3738,Z3738⟩⟩,⟨⟨Z1288,(R (R Z5116 u32 32) u96 96),Z1288,Z1288⟩,⟨Z2295,(R (R Z5604 u32 32) u96 96),Z2295,Z2295⟩,⟨(R u57 Z3029 57),Z6432,(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨(R u69 Z4056 69),(R (R (R Z7386 u77 77) u101 101) u116 116),(R u69 Z4056 69),(R u69 Z4056 69)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u69 Z4080 69),(R Z7394 u77 77),(R u1 Z6 1)⟩,⟨(R u28 Z1302 28),(R (R Z5121 u32 32) u96 96),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2313,(R (R Z5609 u32 32) u96 96),Z2313,Z2313⟩,⟨(R u57 Z3034 57),(R Z6460 u85 85),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u76 Z574 76),(R u69 Z4364 69),(R Z7719 u101 101),(R u76 Z574 76)⟩,⟨(R Z1547 u96 96),Z5258,(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨(R Z2477 u64 64),Z5740,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨(R u126 Z3291 126),Z6760,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u1 Z827 1),(R u69 Z4692 69),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1895 u5 5),Z5409,(R Z1895 u5 5),(R Z1895 u5 5)⟩,⟨Z2673,Z5818,Z2673,Z2673⟩,⟨Z3522,(R (R Z6911 u70 70) u101 101),Z3522,Z3522⟩⟩,⟨⟨Z1032,Z5005,Z1032,Z1032⟩,⟨Z2161,Z5506,Z2161,Z2161⟩,⟨(R (R Z2874 u87 87) u103 103),(R Z6036 u70 70),(R (R Z2874 u87 87) u103 103),(R (R Z2874 u87 87) u103 103)⟩,⟨Z3754,(R Z7168 u116 116),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R (R (R Z165 u3 3) u12 12) u36 36),(R u69 Z4148 69),(R Z7499 u116 116),(R (R (R Z165 u3 3) u12 12) u36 36)⟩,⟨(R u28 Z1349 28),Z5158,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u62 Z2364 62),(R (R Z5625 u32 32) u96 96),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨(R Z3118 u116 116),Z6572,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z606,(R (R u69 (R Z4448 u32 32) 69) u96 96),Z7795,Z606⟩,⟨(R u1 Z1663 1),Z5288,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2521 57),Z5758,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3335,Z6789,Z3335,Z3335⟩⟩,⟨⟨Z908,Z4913,Z908,Z908⟩,⟨(R (R Z1972 u70 70) u101 101),(R (R Z5437 u32 32) u96 96),(R (R Z1972 u70 70) u101 101),(R (R Z1972 u70 70) u101 101)⟩,⟨Z2740,Z5841,Z2740,Z2740⟩,⟨Z3585,(R (R Z6944 u70 70) u116 116),Z3585,Z3585⟩⟩,⟨⟨Z1100,Z5025,Z1100,Z1100⟩,⟨Z2200,Z5535,Z2200,Z2200⟩,⟨(R Z2925 u116 116),Z6176,(R Z2925 u116 116),(R Z2925 u116 116)⟩,⟨Z3789,Z7244,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u7 Z337 7),(R u69 Z4216 69),(R Z7603 u116 116),(R u7 Z337 7)⟩,⟨(R u28 Z1403 28),Z5194,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2402,(R (R Z5641 u32 32) u96 96),Z2402,Z2402⟩,⟨(R u62 Z3183 62),(R Z6664 u101 101),(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨Z677,(R u69 Z4556 69),(R Z7849 u116 116),Z677⟩,⟨(R u100 Z1750 100),Z5310,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2585,Z5779,Z2585,Z2585⟩,⟨Z3386,(R Z6820 u85 85),Z3386,Z3386⟩⟩,⟨⟨(R (R Z968 u67 67) u87 87),Z4952,(R (R Z968 u67 67) u87 87),(R (R Z968 u67 67) u87 87)⟩,⟨Z2033,Z5465,Z2033,Z2033⟩,⟨(R u62 Z2787 62),Z5862,(R u62 Z2787 62),(R u62 Z2787 62)⟩,⟨Z3645,(R Z7008 u70 70),Z3645,Z3645⟩⟩,⟨⟨(R u7 Z1145 7),Z5055,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2240,Z5561,Z2240,Z2240⟩,⟨(R u57 Z2948 57),(R Z6276 u77 77),(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨Z3837,(R Z7290 u116 116),Z3837,Z3837⟩⟩⟩,⟨⟨⟨Z460,(R u69 Z4288 69),(R (R Z7654 u85 85) u101 101),Z460⟩,⟨(R (R Z1497 u77 77) u85 85),Z5230,(R (R Z1497 u77 77) u85 85),(R (R Z1497 u77 77) u85 85)⟩,⟨Z2428,Z5713,Z2428,Z2428⟩,⟨(R u126 Z3210 126),(R Z6724 u70 70),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u7 Z722 7),(R u69 Z4628 69),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1851 100),(R (R Z5348 u32 32) u96 96),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2637,Z5796,Z2637,Z2637⟩,⟨Z3451,(R Z6863 u101 101),Z3451,Z3451⟩⟩,⟨⟨(R u28 Z985 28),Z4976,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R u57 Z2089 57),Z5486,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2826,(R Z5956 u70 70),Z2826,Z2826⟩,⟨Z3710,(R Z7067 u77 77),Z3710,Z3710⟩⟩,⟨⟨(R (R (R Z1233 u72 72) u87 87) u96 96),Z5101,(R (R (R Z1233 u72 72) u87 87) u96 96),(R (R (R Z1233 u72 72) u87 87) u96 96)⟩,⟨(R u100 (R u76 Z2277 76) 100),Z5582,(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6360,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,⟨Z3877,(R Z7349 u77 77),Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u69 Z4096 69),(R Z7421 u116 116),(R u1 Z17 1)⟩,⟨Z1331,(R (R Z5125 u32 32) u96 96),Z1331,Z1331⟩,⟨Z2322,(R (R Z5613 u32 32) u96 96),Z2322,Z2322⟩,⟨(R u121 Z3048 121),(R Z6476 u85 85),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 Z581 76),(R u69 Z4396 69),(R Z7728 u116 116),(R u76 Z581 76)⟩,⟨Z1566,Z5264,Z1566,Z1566⟩,⟨Z2487,Z5744,Z2487,Z2487⟩,⟨(R u126 Z3302 126),(R Z6765 u77 77),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z864,(R u69 Z4708 69),Z864,Z864⟩,⟨Z1926,Z5422,Z1926,Z1926⟩,⟨Z2681,Z5825,Z2681,Z2681⟩,⟨Z3545,(R (R Z6919 u70 70) u77 77),Z3545,Z3545⟩⟩,⟨⟨(R Z1047 u5 5),Z5009,(R Z1047 u5 5),(R Z1047 u5 5)⟩,⟨Z2177,(R (R Z5511 u32 32) u96 96),Z2177,Z2177⟩,⟨Z2878,(R Z6052 u70 70),Z2878,Z2878⟩,⟨Z3759,(R Z7185 u77 77),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z267,(R u69 Z4164 69),(R Z7520 u116 116),Z267⟩,⟨Z1378,Z5170,Z1378,Z1378⟩,⟨(R u126 Z2377 126),(R (R Z5629 u32 32) u96 96),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R (R Z3123 u92 92) u116 116),Z6588,(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨(R Z621 u5 5),(R (R u69 (R Z4464 u32 32) 69) u96 96),(R (R Z7821 u101 101) u116 116),(R Z621 u5 5)⟩,⟨(R u1 Z1674 1),Z5297,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 Z2535 121),Z5765,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3352,Z6802,Z3352,Z3352⟩⟩,⟨⟨(R (R Z915 u66 66) u81 81),Z4923,(R (R Z915 u66 66) u81 81),(R (R Z915 u66 66) u81 81)⟩,⟨(R Z1976 u70 70),(R (R Z5441 u32 32) u96 96),(R Z1976 u70 70),(R Z1976 u70 70)⟩,⟨Z2746,Z5848,Z2746,Z2746⟩,⟨Z3594,(R Z6967 u70 70),Z3594,Z3594⟩⟩,⟨⟨Z1115,Z5034,Z1115,Z1115⟩,⟨Z2210,Z5541,Z2210,Z2210⟩,⟨(R Z2929 u116 116),(R Z6212 u101 101),(R Z2929 u116 116),(R Z2929 u116 116)⟩,⟨Z3805,Z7262,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u7 Z341 7),(R u69 Z4232 69),(R (R Z7621 u101 101) u116 116),(R u7 Z341 7)⟩,⟨Z1447,(R (R Z5209 u32 32) u96 96),Z1447,Z1447⟩,⟨Z2407,(R (R Z5645 u32 32) u96 96),Z2407,Z2407⟩,⟨(R (R u62 Z3194 62) u64 64),(R Z6684 u116 116),(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨(R (R Z699 u70 70) u77 77),(R u69 Z4572 69),(R (R Z699 u70 70) u77 77),(R (R Z699 u70 70) u77 77)⟩,⟨Z1765,Z5325,Z1765,Z1765⟩,⟨(R Z2607 u116 116),Z5783,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3422,(R Z6826 u85 85),Z3422,Z3422⟩⟩,⟨⟨(R u28 Z972 28),Z4958,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z2050,Z5469,Z2050,Z2050⟩,⟨(R u126 Z2800 126),Z5866,(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨Z3663,(R (R Z7029 u70 70) u116 116),Z3663,Z3663⟩⟩,⟨⟨Z1182,Z5062,Z1182,Z1182⟩,⟨Z2245,Z5565,Z2245,Z2245⟩,⟨(R u121 Z2954 121),(R (R Z6288 u77 77) u116 116),(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z3858,(R Z7298 u77 77),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u76 Z482 76),(R u69 Z4304 69),(R Z7659 u85 85),(R u76 Z482 76)⟩,⟨(R u62 Z1507 62),Z5234,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R (R Z2449 u79 79) u103 103),Z5719,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨Z3230,(R Z6732 u77 77),Z3230,Z3230⟩⟩,⟨⟨Z762,(R u69 Z4644 69),Z762,Z762⟩,⟨(R u100 Z1862 100),Z5369,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z2658,Z5802,Z2658,Z2658⟩,⟨Z3470,(R Z6871 u101 101),Z3470,Z3470⟩⟩,⟨⟨Z989,(R (R Z4981 u32 32) u96 96),Z989,Z989⟩,⟨(R u57 Z2102 57),Z5492,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2830,(R Z5984 u85 85),Z2830,Z2830⟩,⟨Z3719,(R Z7076 u101 101),Z3719,Z3719⟩⟩,⟨⟨(R u57 Z1242 57),Z5107,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u100 Z2282 100),Z5586,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6395 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨Z3881,(R Z7366 u77 77),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R u69 Z4112 69),Z7458,(R u1 Z40 1)⟩,⟨Z1339,Z5141,Z1339,Z1339⟩,⟨(R (R Z2347 u77 77) u101 101),(R (R Z5617 u32 32) u96 96),(R (R Z2347 u77 77) u101 101),(R (R Z2347 u77 77) u101 101)⟩,⟨(R u121 Z3058 121),(R Z6492 u85 85),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u76 Z590 76),(R u69 Z4412 69),Z7781,(R u76 Z590 76)⟩,⟨Z1572,Z5271,Z1572,Z1572⟩,⟨Z2501,Z5748,Z2501,Z2501⟩,⟨Z3318,(R Z6772 u77 77),Z3318,Z3318⟩⟩,⟨⟨Z879,(R u69 Z4724 69),Z879,Z879⟩,⟨Z1934,Z5426,Z1934,Z1934⟩,⟨Z2720,Z5831,Z2720,Z2720⟩,⟨Z3563,(R (R Z6927 u70 70) u77 77),Z3563,Z3563⟩⟩,⟨⟨Z1078,Z5014,Z1078,Z1078⟩,⟨Z2187,(R (R Z5515 u32 32) u96 96),Z2187,Z2187⟩,⟨Z2897,(R Z6068 u70 70),Z2897,Z2897⟩,⟨Z3775,(R Z7200 u116 116),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R Z271 u5 5),(R u69 Z4180 69),(R Z7571 u85 85),(R Z271 u5 5)⟩,⟨(R Z1388 u92 92),Z5180,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u126 Z2386 126),(R (R Z5633 u32 32) u96 96),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6600,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z654,(R u69 Z4524 69),(R Z7830 u116 116),Z654⟩,⟨Z1717,Z5301,Z1717,Z1717⟩,⟨Z2560,Z5769,Z2560,Z2560⟩,⟨Z3372,Z6809,Z3372,Z3372⟩⟩,⟨⟨(R Z938 u3 3),Z4931,(R Z938 u3 3),(R Z938 u3 3)⟩,⟨(R u7 Z1987 7),Z5456,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z2771 u85 85) u101 101),Z5854,(R (R Z2771 u85 85) u101 101),(R (R Z2771 u85 85) u101 101)⟩,⟨Z3610,(R (R Z6978 u70 70) u85 85),Z3610,Z3610⟩⟩,⟨⟨(R (R Z1126 u70 70) u85 85),Z5039,(R (R Z1126 u70 70) u85 85),(R (R Z1126 u70 70) u85 85)⟩,⟨Z2222,Z5547,Z2222,Z2222⟩,⟨(R u57 Z2939 57),(R Z6236 u77 77),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3824,Z7267,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u1 Z389 1),(R u69 Z4248 69),(R Z7630 u116 116),(R u1 Z389 1)⟩,⟨Z1458,Z5218,Z1458,Z1458⟩,⟨Z2413,(R (R Z5649 u32 32) u96 96),Z2413,Z2413⟩,⟨(R u126 Z3199 126),Z6708,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R (R Z703 u70 70) u77 77),(R u69 Z4596 69),(R (R Z703 u70 70) u77 77),(R (R Z703 u70 70) u77 77)⟩,⟨(R (R Z1790 u3 3) u36 36),Z5338,(R (R Z1790 u3 3) u36 36),(R (R Z1790 u3 3) u36 36)⟩,⟨(R Z2612 u116 116),Z5787,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3428,Z6835,Z3428,Z3428⟩⟩,⟨⟨Z976,Z4964,Z976,Z976⟩,⟨(R Z2055 u36 36),Z5475,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u126 Z2809 126),Z5870,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3675,Z7049,Z3675,Z3675⟩⟩,⟨⟨Z1198,Z5078,Z1198,Z1198⟩,⟨Z2269,Z5573,Z2269,Z2269⟩,⟨(R u121 Z2958 121),Z6308,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨Z3862,(R Z7316 u77 77),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R (R Z514 u3 3) u12 12),(R (R u69 (R Z4320 u32 32) 69) u96 96),(R (R Z7674 u85 85) u101 101),(R (R Z514 u3 3) u12 12)⟩,⟨(R u62 Z1519 62),(R (R Z5239 u32 32) u96 96),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R (R Z2453 u79 79) u103 103),Z5730,(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨(R Z3234 u64 64),(R Z6748 u77 77),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z782 u32 32),(R u69 Z4660 69),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R (R u100 Z1868 100) u116 116),Z5382,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨(R Z2662 u116 116),Z5809,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3481,(R Z6888 u70 70),Z3481,Z3481⟩⟩,⟨⟨Z1002,(R (R Z4985 u32 32) u96 96),Z1002,Z1002⟩,⟨(R (R Z2131 u73 73) u97 97),Z5497,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z2850,Z6003,Z2850,Z2850⟩,⟨Z3733,(R Z7105 u116 116),Z3733,Z3733⟩⟩,⟨⟨(R u121 Z1265 121),Z5112,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u100 (R u76 Z2286 76) 100),(R (R Z5601 u32 32) u96 96),(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,⟨(R u57 Z3020 57),Z6416,(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨Z3885,(R (R Z7381 u77 77) u116 116),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨Z141,(R u69 Z4128 69),(R Z7484 u116 116),Z141⟩,⟨(R u28 Z1344 28),Z5149,(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨(R u62 Z2356 62),(R (R Z5621 u32 32) u96 96),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨(R u28 Z3080 28),Z6516,(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨(R (R u76 Z597 76) u92 92),(R (R u69 (R Z4432 u32 32) 69) u96 96),(R Z7789 u116 116),(R (R u76 Z597 76) u92 92)⟩,⟨(R (R Z1602 u79 79) u96 96),Z5276,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2507,Z5753,Z2507,Z2507⟩,⟨Z3323,(R Z6778 u77 77),Z3323,Z3323⟩⟩,⟨⟨Z887,Z4907,Z887,Z887⟩,⟨Z1948,(R (R Z5433 u32 32) u96 96),Z1948,Z1948⟩,⟨Z2729,Z5835,Z2729,Z2729⟩,⟨Z3575,(R (R Z6934 u70 70) u85 85),Z3575,Z3575⟩⟩,⟨⟨Z1084,Z5018,Z1084,Z1084⟩,⟨Z2191,(R (R Z5519 u32 32) u96 96),Z2191,Z2191⟩,⟨(R Z2904 u64 64),(R Z6092 u70 70),(R Z2904 u64 64),(R Z2904 u64 64)⟩,⟨Z3782,Z7226,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u7 Z316 7),(R u69 Z4196 69),(R Z7586 u116 116),(R u7 Z316 7)⟩,⟨(R Z1392 u92 92),Z5187,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u126 Z2393 126),(R (R Z5637 u32 32) u96 96),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6648 u116 116),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z663,(R u69 Z4540 69),(R (R Z7838 u101 101) u116 116),Z663⟩,⟨Z1730,Z5305,Z1730,Z1730⟩,⟨Z2570,Z5773,Z2570,Z2570⟩,⟨Z3380,Z6814,Z3380,Z3380⟩⟩,⟨⟨Z952,Z4935,Z952,Z952⟩,⟨(R u7 Z1995 7),Z5461,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 Z2780 62),Z5858,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3632,(R (R Z7003 u70 70) u101 101),Z3632,Z3632⟩⟩,⟨⟨(R u7 Z1137 7),Z5048,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2236,Z5552,Z2236,Z2236⟩,⟨(R u57 Z2943 57),(R Z6252 u77 77),(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨Z3829,(R (R Z7281 u101 101) u116 116),Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z447,(R u69 Z4272 69),(R Z7638 u85 85),Z447⟩,⟨Z1469,Z5224,Z1469,Z1469⟩,⟨Z2420,Z5709,Z2420,Z2420⟩,⟨(R u126 Z3205 126),(R (R Z6715 u70 70) u77 77),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z713 7),(R u69 Z4612 69),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u100 Z1845 100),(R (R Z5344 u32 32) u96 96),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2623,Z5792,Z2623,Z2623⟩,⟨Z3445,Z6852,Z3445,Z3445⟩⟩,⟨⟨Z980,Z4971,Z980,Z980⟩,⟨(R u100 Z2073 100),Z5480,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u126 Z2816 126),(R Z5906 u85 85),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3691,(R Z7059 u77 77),Z3691,Z3691⟩⟩,⟨⟨Z1221,Z5093,Z1221,Z1221⟩,⟨(R u100 Z2273 100),Z5578,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u121 Z2962 121),Z6332,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨Z3873,(R (R Z7332 u77 77) u85 85),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R Z519 u3 3),(R u69 Z4340 69),(R (R Z7685 u85 85) u116 116),(R Z519 u3 3)⟩,⟨(R u126 Z1536 126),(R (R Z5243 u32 32) u96 96),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2461,Z5735,Z2461,Z2461⟩,⟨Z3257,Z6756,Z3257,Z3257⟩⟩,⟨⟨(R u1 Z814 1),(R u69 Z4676 69),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1885,Z5396,Z1885,Z1885⟩,⟨Z2667,Z5814,Z2667,Z2667⟩,⟨Z3503,(R Z6897 u70 70),Z3503,Z3503⟩⟩,⟨⟨(R (R Z1020 u92 92) u116 116),(R (R Z4989 u32 32) u96 96),(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨Z2154,Z5502,Z2154,Z2154⟩,⟨Z2856,Z6015,Z2856,Z2856⟩,⟨Z3739,(R Z7156 u116 116),Z3739,Z3739⟩⟩,⟨⟨(R u28 Z1290 28),(R (R Z5117 u32 32) u96 96),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2297,(R (R Z5605 u32 32) u96 96),Z2297,Z2297⟩,⟨(R u57 Z3030 57),Z6440,(R u57 Z3030 57),(R u57 Z3030 57)⟩,⟨(R u69 Z4060 69),(R Z7388 u77 77),(R u69 Z4060 69),(R u69 Z4060 69)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u69 Z4084 69),(R (R Z7395 u77 77) u116 116),(R u1 Z7 1)⟩,⟨Z1305,(R (R Z5122 u32 32) u96 96),Z1305,Z1305⟩,⟨Z2316,(R (R Z5610 u32 32) u96 96),Z2316,Z2316⟩,⟨(R u121 Z3045 121),(R Z6464 u85 85),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u76 Z576 76),(R (R u69 (R Z4372 u32 32) 69) u96 96),(R (R Z7721 u101 101) u116 116),(R u76 Z576 76)⟩,⟨Z1553,Z5260,Z1553,Z1553⟩,⟨(R Z2480 u64 64),Z5741,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨(R u126 Z3292 126),Z6761,(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩,⟨⟨(R u1 Z828 1),(R u69 Z4696 69),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1897 u5 5),Z5413,(R Z1897 u5 5),(R Z1897 u5 5)⟩,⟨Z2675,Z5819,Z2675,Z2675⟩,⟨Z3524,(R Z6912 u70 70),Z3524,Z3524⟩⟩,⟨⟨Z1038,Z5006,Z1038,Z1038⟩,⟨Z2162,Z5507,Z2162,Z2162⟩,⟨(R (R Z2875 u87 87) u103 103),(R (R Z6040 u70 70) u77 77),(R (R Z2875 u87 87) u103 103),(R (R Z2875 u87 87) u103 103)⟩,⟨Z3755,(R Z7173 u77 77),Z3755,Z3755⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u12 12) u36 36),(R u69 Z4152 69),(R Z7508 u85 85),(R (R (R Z166 u3 3) u12 12) u36 36)⟩,⟨(R u28 Z1350 28),Z5163,(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨(R u62 Z2365 62),(R (R Z5626 u32 32) u96 96),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨(R (R Z3119 u92 92) u116 116),Z6576,(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨Z609,(R (R u69 (R Z4452 u32 32) 69) u96 96),(R Z7796 u116 116),Z609⟩,⟨(R u1 Z1666 1),Z5289,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2522 57),Z5759,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3337,Z6793,Z3337,Z3337⟩⟩,⟨⟨(R (R Z911 u66 66) u81 81),Z4914,(R (R Z911 u66 66) u81 81),(R (R Z911 u66 66) u81 81)⟩,⟨(R (R Z1973 u70 70) u101 101),(R (R Z5438 u32 32) u96 96),(R (R Z1973 u70 70) u101 101),(R (R Z1973 u70 70) u101 101)⟩,⟨Z2741,Z5842,Z2741,Z2741⟩,⟨Z3589,(R Z6955 u70 70),Z3589,Z3589⟩⟩,⟨⟨Z1101,Z5027,Z1101,Z1101⟩,⟨Z2206,Z5537,Z2206,Z2206⟩,⟨(R Z2926 u116 116),Z6184,(R Z2926 u116 116),(R Z2926 u116 116)⟩,⟨Z3795,(R Z7246 u116 116),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u7 Z338 7),(R u69 Z4220 69),Z7604,(R u7 Z338 7)⟩,⟨(R u28 Z1409 28),(R (R Z5195 u32 32) u96 96),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2404,(R (R Z5642 u32 32) u96 96),Z2404,Z2404⟩,⟨(R u62 Z3191 62),(R (R Z6668 u101 101) u116 116),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z678,(R u69 Z4560 69),Z7850,Z678⟩,⟨(R u100 Z1752 100),Z5312,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2586,Z5780,Z2586,Z2586⟩,⟨Z3388,(R Z6822 u85 85),Z3388,Z3388⟩⟩,⟨⟨(R (R (R Z969 u67 67) u81 81) u87 87),(R (R Z4953 u32 32) u96 96),(R (R (R Z969 u67 67) u81 81) u87 87),(R (R (R Z969 u67 67) u81 81) u87 87)⟩,⟨Z2038,Z5466,Z2038,Z2038⟩,⟨(R u62 Z2789 62),Z5863,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3647,(R (R Z7020 u70 70) u116 116),Z3647,Z3647⟩⟩,⟨⟨(R u7 Z1146 7),Z5056,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2241,Z5562,Z2241,Z2241⟩,⟨(R u121 Z2950 121),(R Z6277 u77 77),(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨Z3839,(R Z7292 u116 116),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R Z461 u12 12),(R u69 Z4292 69),(R Z7656 u85 85),(R Z461 u12 12)⟩,⟨(R (R Z1498 u77 77) u85 85),Z5231,(R (R Z1498 u77 77) u85 85),(R (R Z1498 u77 77) u85 85)⟩,⟨Z2430,Z5714,Z2430,Z2430⟩,⟨Z3211,(R (R Z6725 u70 70) u101 101),Z3211,Z3211⟩⟩,⟨⟨(R u7 Z723 7),(R u69 Z4632 69),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1855 100),(R (R Z5349 u32 32) u96 96),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2652,Z5797,Z2652,Z2652⟩,⟨Z3456,Z6866,Z3456,Z3456⟩⟩,⟨⟨Z986,Z4977,Z986,Z986⟩,⟨(R u57 Z2093 57),Z5487,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2827,(R Z5968 u77 77),Z2827,Z2827⟩,⟨Z3713,Z7069,Z3713,Z3713⟩⟩,⟨⟨(R (R Z1234 u72 72) u96 96),(R (R Z5102 u32 32) u96 96),(R (R Z1234 u72 72) u96 96),(R (R Z1234 u72 72) u96 96)⟩,⟨(R u76 Z2278 76),Z5583,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6368,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,⟨Z3878,(R (R Z7351 u77 77) u116 116),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R u69 Z4100 69),(R Z7442 u116 116),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R Z1336 u92 92),(R (R Z5126 u32 32) u96 96),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨(R Z2342 u101 101),(R (R Z5614 u32 32) u96 96),(R Z2342 u101 101),(R Z2342 u101 101)⟩,⟨(R u121 Z3055 121),(R Z6480 u85 85),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u76 Z583 76),(R u69 Z4400 69),Z7778,(R u76 Z583 76)⟩,⟨Z1568,Z5265,Z1568,Z1568⟩,⟨Z2489,Z5745,Z2489,Z2489⟩,⟨(R u126 Z3304 126),(R Z6766 u77 77),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z869,(R u69 Z4712 69),Z869,Z869⟩,⟨Z1927,Z5423,Z1927,Z1927⟩,⟨Z2684,Z5828,Z2684,Z2684⟩,⟨Z3547,(R (R (R Z6920 u70 70) u77 77) u85 85),Z3547,Z3547⟩⟩,⟨⟨(R Z1049 u5 5),Z5010,(R Z1049 u5 5),(R Z1049 u5 5)⟩,⟨Z2183,(R (R Z5512 u32 32) u96 96),Z2183,Z2183⟩,⟨Z2884,(R (R Z6056 u70 70) u85 85),Z2884,Z2884⟩,⟨Z3760,(R (R Z7186 u77 77) u116 116),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R Z268 u5 5),(R u69 Z4168 69),Z7535,(R Z268 u5 5)⟩,⟨Z1381,Z5176,Z1381,Z1381⟩,⟨(R u126 Z2380 126),(R (R Z5630 u32 32) u96 96),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3124,Z6592,Z3124,Z3124⟩⟩,⟨⟨(R Z625 u5 5),(R (R u69 (R Z4468 u32 32) 69) u96 96),(R Z7822 u101 101),(R Z625 u5 5)⟩,⟨(R u1 Z1677 1),Z5298,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u121 Z2538 121),Z5766,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3353,(R Z6804 u116 116),Z3353,Z3353⟩⟩,⟨⟨Z917,(R (R Z4924 u32 32) u96 96),Z917,Z917⟩,⟨(R u7 Z1981 7),(R (R Z5442 u32 32) u96 96),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2766 u101 101),Z5849,(R Z2766 u101 101),(R Z2766 u101 101)⟩,⟨Z3595,(R (R Z6971 u70 70) u85 85),Z3595,Z3595⟩⟩,⟨⟨(R (R Z1123 u70 70) u85 85),Z5036,(R (R Z1123 u70 70) u85 85),(R (R Z1123 u70 70) u85 85)⟩,⟨Z2212,Z5542,Z2212,Z2212⟩,⟨(R Z2930 u116 116),Z6216,(R Z2930 u116 116),(R Z2930 u116 116)⟩,⟨Z3806,(R Z7263 u116 116),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u7 Z342 7),(R u69 Z4236 69),(R Z7622 u101 101),(R u7 Z342 7)⟩,⟨Z1449,Z5211,Z1449,Z1449⟩,⟨Z2408,(R (R Z5646 u32 32) u96 96),Z2408,Z2408⟩,⟨(R u126 Z3195 126),Z6688,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R (R Z700 u70 70) u77 77),(R u69 Z4576 69),(R (R Z700 u70 70) u77 77),(R (R Z700 u70 70) u77 77)⟩,⟨Z1779,(R (R Z5327 u32 32) u96 96),Z1779,Z1779⟩,⟨(R Z2608 u116 116),Z5784,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3424,(R Z6828 u85 85),Z3424,Z3424⟩⟩,⟨⟨Z973,Z4959,Z973,Z973⟩,⟨(R Z2052 u36 36),Z5471,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u126 Z2803 126),Z5867,(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z3665,(R (R Z7032 u70 70) u116 116),Z3665,Z3665⟩⟩,⟨⟨Z1186,Z5069,Z1186,Z1186⟩,⟨Z2248,Z5570,Z2248,Z2248⟩,⟨(R u121 Z2955 121),(R Z6292 u77 77),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z3859,(R (R Z7301 u77 77) u101 101),Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z485,(R u69 Z4308 69),(R (R Z7665 u85 85) u116 116),Z485⟩,⟨(R u62 Z1509 62),(R (R Z5236 u32 32) u96 96),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R Z2450 u79 79),Z5723,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3231,Z6733,Z3231,Z3231⟩⟩,⟨⟨Z773,(R u69 Z4648 69),Z773,Z773⟩,⟨(R (R u100 Z1865 100) u116 116),Z5373,(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,⟨Z2659,Z5804,Z2659,Z2659⟩,⟨Z3471,Z6878,Z3471,Z3471⟩⟩,⟨⟨(R u28 Z990 28),(R (R Z4982 u32 32) u96 96),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u121 Z2112 121),Z5494,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2834,Z5988,Z2834,Z2834⟩,⟨Z3722,Z7078,Z3722,Z3722⟩⟩,⟨⟨(R u57 Z1245 57),Z5108,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u100 (R u76 Z2283 76) 100),(R (R Z5598 u32 32) u96 96),(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6404 u85 85),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨Z3882,(R Z7367 u77 77),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R u69 Z4116 69),(R Z7472 u116 116),(R u1 Z41 1)⟩,⟨(R Z1340 u92 92),Z5145,(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨Z2348,(R (R Z5618 u32 32) u96 96),Z2348,Z2348⟩,⟨(R u121 Z3059 121),Z6500,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R u76 Z593 76) u92 92),(R u69 Z4416 69),(R Z7783 u101 101),(R (R u76 Z593 76) u92 92)⟩,⟨(R Z1574 u32 32),Z5273,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2503,Z5750,Z2503,Z2503⟩,⟨Z3319,(R (R Z6773 u77 77) u101 101),Z3319,Z3319⟩⟩,⟨⟨Z880,(R u69 Z4728 69),Z880,Z880⟩,⟨Z1936,Z5428,Z1936,Z1936⟩,⟨Z2722,Z5832,Z2722,Z2722⟩,⟨Z3566,(R (R Z6928 u70 70) u77 77),Z3566,Z3566⟩⟩,⟨⟨Z1079,Z5015,Z1079,Z1079⟩,⟨Z2188,(R (R Z5516 u32 32) u96 96),Z2188,Z2188⟩,⟨(R Z2899 u64 64),(R Z6076 u70 70),(R Z2899 u64 64),(R Z2899 u64 64)⟩,⟨Z3776,Z7223,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u7 Z305 7),(R u69 Z4184 69),(R (R Z7572 u85 85) u101 101),(R u7 Z305 7)⟩,⟨(R Z1389 u92 92),Z5181,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u126 Z2388 126),(R (R Z5634 u32 32) u96 96),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6632 u101 101),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z655,(R u69 Z4528 69),Z7831,Z655⟩,⟨Z1718,Z5302,Z1718,Z1718⟩,⟨Z2561,Z5770,Z2561,Z2561⟩,⟨Z3373,Z6811,Z3373,Z3373⟩⟩,⟨⟨(R Z940 u3 3),Z4932,(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R u7 Z1990 7),Z5458,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2772,Z5855,Z2772,Z2772⟩,⟨Z3611,(R (R (R Z6980 u70 70) u85 85) u116 116),Z3611,Z3611⟩⟩,⟨⟨(R (R Z1127 u70 70) u85 85),Z5040,(R (R Z1127 u70 70) u85 85),(R (R Z1127 u70 70) u85 85)⟩,⟨Z2226,Z5549,Z2226,Z2226⟩,⟨(R u57 Z2940 57),(R Z6240 u77 77),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3826,(R Z7270 u116 116),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u1 Z392 1),(R u69 Z4256 69),Z7631,(R u1 Z392 1)⟩,⟨Z1459,Z5220,Z1459,Z1459⟩,⟨Z2415,(R (R Z5650 u32 32) u96 96),Z2415,Z2415⟩,⟨(R u126 Z3201 126),(R Z6712 u116 116),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z704 u70 70),(R u69 Z4600 69),(R Z704 u70 70),(R Z704 u70 70)⟩,⟨(R Z1791 u3 3),(R (R Z5341 u32 32) u96 96),(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨Z2613,Z5788,Z2613,Z2613⟩,⟨Z3430,(R Z6837 u116 116),Z3430,Z3430⟩⟩,⟨⟨Z977,(R (R Z4966 u32 32) u96 96),Z977,Z977⟩,⟨(R u100 Z2067 100),Z5476,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u126 Z2812 126),Z5871,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3677,(R Z7051 u116 116),Z3677,Z3677⟩⟩,⟨⟨(R Z1203 u32 32),Z5088,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u100 Z2270 100),Z5575,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R u121 Z2959 121),Z6316,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨Z3863,(R Z7323 u77 77),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R (R Z515 u3 3) u12 12),(R u69 Z4328 69),(R (R Z7680 u85 85) u116 116),(R (R Z515 u3 3) u12 12)⟩,⟨(R u62 Z1520 62),(R (R Z5240 u32 32) u96 96),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2454,Z5731,Z2454,Z2454⟩,⟨(R Z3235 u64 64),Z6751,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R Z783 u12 12) u32 32),(R u69 Z4664 69),(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨(R (R u100 Z1869 100) u116 116),Z5388,(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,⟨(R Z2663 u116 116),Z5810,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3491,(R (R Z6889 u70 70) u85 85),Z3491,Z3491⟩⟩,⟨⟨Z1008,(R (R Z4986 u32 32) u96 96),Z1008,Z1008⟩,⟨Z2136,Z5499,Z2136,Z2136⟩,⟨Z2851,Z6004,Z2851,Z2851⟩,⟨Z3735,(R Z7122 u101 101),Z3735,Z3735⟩⟩,⟨⟨(R u121 Z1268 121),Z5113,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u76 Z2287 76),(R (R Z5602 u32 32) u96 96),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u57 Z3021 57),Z6424,(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨Z3886,(R (R Z7383 u77 77) u101 101),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u3 3) u12 12),(R u69 Z4132 69),(R Z7488 u116 116),(R (R Z162 u3 3) u12 12)⟩,⟨(R u28 Z1346 28),Z5150,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u62 Z2358 62),(R (R Z5622 u32 32) u96 96),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨(R u28 Z3081 28),Z6524,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨(R (R u76 Z598 76) u92 92),(R (R u69 (R Z4436 u32 32) 69) u96 96),Z7791,(R (R u76 Z598 76) u92 92)⟩,⟨(R (R (R Z1603 u79 79) u87 87) u96 96),Z5277,(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R (R Z1603 u79 79) u87 87) u96 96)⟩,⟨(R u57 Z2509 57),Z5754,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3326,Z6780,Z3326,Z3326⟩⟩,⟨⟨Z901,(R (R Z4908 u32 32) u96 96),Z901,Z901⟩,⟨Z1949,(R (R Z5434 u32 32) u96 96),Z1949,Z1949⟩,⟨Z2731,Z5836,Z2731,Z2731⟩,⟨Z3581,(R Z6937 u70 70),Z3581,Z3581⟩⟩,⟨⟨Z1087,Z5019,Z1087,Z1087⟩,⟨Z2194,(R (R Z5520 u32 32) u96 96),Z2194,Z2194⟩,⟨Z2912,(R (R Z6095 u70 70) u116 116),Z2912,Z2912⟩,⟨Z3784,(R (R Z7232 u85 85) u101 101),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R u69 Z4200 69),Z7598,(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨Z1393,Z5188,Z1393,Z1393⟩,⟨(R u126 Z2394 126),(R (R Z5638 u32 32) u96 96),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6652,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z664,(R u69 Z4544 69),(R Z7841 u101 101),Z664⟩,⟨(R Z1734 u36 36),Z5306,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2572,Z5775,Z2572,Z2572⟩,⟨Z3382,Z6815,Z3382,Z3382⟩⟩,⟨⟨(R (R (R Z964 u67 67) u81 81) u87 87),Z4938,(R (R (R Z964 u67 67) u81 81) u87 87),(R (R (R Z964 u67 67) u81 81) u87 87)⟩,⟨(R u7 Z1996 7),Z5462,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 Z2781 62),Z5859,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3633,(R Z7005 u70 70),Z3633,Z3633⟩⟩,⟨⟨(R u7 Z1139 7),Z5049,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2237,Z5557,Z2237,Z2237⟩,⟨(R u57 Z2945 57),(R Z6260 u77 77),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z3830,(R Z7285 u116 116),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z450,(R u69 Z4276 69),(R Z7639 u85 85),Z450⟩,⟨Z1470,Z5225,Z1470,Z1470⟩,⟨Z2423,Z5710,Z2423,Z2423⟩,⟨(R u126 Z3207 126),(R Z6716 u70 70),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z716 7),(R u69 Z4616 69),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1846 100),(R (R Z5345 u32 32) u96 96),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2632,Z5793,Z2632,Z2632⟩,⟨Z3446,Z6855,Z3446,Z3446⟩⟩,⟨⟨(R u28 Z981 28),Z4973,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R (R Z2080 u72 72) u103 103),Z5481,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R u126 Z2818 126),Z5918,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3696,(R (R Z7062 u77 77) u101 101),Z3696,Z3696⟩⟩,⟨⟨(R (R (R Z1229 u72 72) u87 87) u96 96),Z5095,(R (R (R Z1229 u72 72) u87 87) u96 96),(R (R (R Z1229 u72 72) u87 87) u96 96)⟩,⟨Z2274,Z5579,Z2274,Z2274⟩,⟨(R u121 Z2963 121),Z6340,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨Z3874,(R (R Z7334 u77 77) u85 85),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u76 Z529 76),(R u69 Z4348 69),Z7701,(R u76 Z529 76)⟩,⟨(R u126 Z1544 126),(R (R Z5244 u32 32) u96 96),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2463,Z5736,Z2463,Z2463⟩,⟨Z3258,Z6757,Z3258,Z3258⟩⟩,⟨⟨(R u1 Z817 1),(R u69 Z4680 69),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1888,Z5404,Z1888,Z1888⟩,⟨Z2668,Z5815,Z2668,Z2668⟩,⟨Z3505,(R Z6900 u70 70),Z3505,Z3505⟩⟩,⟨⟨(R (R Z1021 u92 92) u116 116),(R (R Z4990 u32 32) u96 96),(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨Z2157,Z5503,Z2157,Z2157⟩,⟨Z2862,Z6020,Z2862,Z2862⟩,⟨Z3741,(R (R Z7161 u101 101) u116 116),Z3741,Z3741⟩⟩,⟨⟨(R u28 Z1291 28),(R (R Z5118 u32 32) u96 96),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2304,(R (R Z5606 u32 32) u96 96),Z2304,Z2304⟩,⟨(R u57 Z3031 57),(R Z6444 u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩,⟨(R u69 Z4064 69),(R (R Z7390 u77 77) u116 116),(R u69 Z4064 69),(R u69 Z4064 69)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u69 Z4088 69),(R (R Z7397 u77 77) u116 116),(R u1 Z15 1)⟩,⟨Z1313,(R (R Z5123 u32 32) u96 96),Z1313,Z1313⟩,⟨Z2318,(R (R Z5611 u32 32) u96 96),Z2318,Z2318⟩,⟨(R u121 Z3046 121),(R Z6468 u85 85),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z577 76),(R u69 Z4380 69),(R Z7725 u116 116),(R u76 Z577 76)⟩,⟨Z1564,Z5261,Z1564,Z1564⟩,⟨Z2482,Z5742,Z2482,Z2482⟩,⟨(R u126 Z3293 126),Z6763,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u1 Z830 1),(R u69 Z4700 69),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1924,(R (R Z5418 u32 32) u96 96),Z1924,Z1924⟩,⟨Z2677,Z5821,Z2677,Z2677⟩,⟨Z3527,(R Z6913 u70 70),Z3527,Z3527⟩⟩,⟨⟨(R Z1044 u5 5),Z5007,(R Z1044 u5 5),(R Z1044 u5 5)⟩,⟨Z2166,Z5508,Z2166,Z2166⟩,⟨(R (R Z2876 u87 87) u103 103),(R Z6044 u70 70),(R (R Z2876 u87 87) u103 103),(R (R Z2876 u87 87) u103 103)⟩,⟨Z3756,(R Z7179 u77 77),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z187 76) 100),(R u69 Z4156 69),(R (R Z7510 u85 85) u116 116),(R u100 (R u76 Z187 76) 100)⟩,⟨Z1358,Z5164,Z1358,Z1358⟩,⟨(R u62 Z2367 62),(R (R Z5627 u32 32) u96 96),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨(R Z3120 u92 92),(R Z6580 u101 101),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨Z615,(R (R u69 (R Z4456 u32 32) 69) u96 96),(R (R Z7806 u101 101) u116 116),Z615⟩,⟨(R u1 Z1668 1),Z5294,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u57 Z2524 57),Z5761,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3341,(R Z6794 u85 85),Z3341,Z3341⟩⟩,⟨⟨(R (R Z913 u66 66) u81 81),Z4919,(R (R Z913 u66 66) u81 81),(R (R Z913 u66 66) u81 81)⟩,⟨(R (R Z1974 u70 70) u101 101),(R (R Z5439 u32 32) u96 96),(R (R Z1974 u70 70) u101 101),(R (R Z1974 u70 70) u101 101)⟩,⟨Z2743,Z5845,Z2743,Z2743⟩,⟨Z3591,(R (R Z6957 u70 70) u116 116),Z3591,Z3591⟩⟩,⟨⟨Z1102,Z5029,Z1102,Z1102⟩,⟨Z2207,Z5538,Z2207,Z2207⟩,⟨(R Z2927 u116 116),(R Z6188 u85 85),(R Z2927 u116 116),(R Z2927 u116 116)⟩,⟨Z3801,Z7258,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u7 Z339 7),(R u69 Z4224 69),(R Z7612 u101 101),(R u7 Z339 7)⟩,⟨(R (R u28 (R Z1415 u12 12) 28) u32 32),Z5197,(R (R u28 (R Z1415 u12 12) 28) u32 32),(R (R u28 (R Z1415 u12 12) 28) u32 32)⟩,⟨Z2405,(R (R Z5643 u32 32) u96 96),Z2405,Z2405⟩,⟨(R u62 Z3192 62),(R Z6672 u101 101),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z690,(R u69 Z4564 69),(R Z7851 u116 116),Z690⟩,⟨Z1755,(R (R Z5314 u32 32) u96 96),Z1755,Z1755⟩,⟨Z2596,Z5781,Z2596,Z2596⟩,⟨Z3390,(R (R Z6823 u85 85) u101 101),Z3390,Z3390⟩⟩,⟨⟨Z970,Z4955,Z970,Z970⟩,⟨Z2044,Z5467,Z2044,Z2044⟩,⟨(R u62 Z2790 62),Z5864,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3649,(R (R Z7023 u70 70) u101 101),Z3649,Z3649⟩⟩,⟨⟨(R u7 Z1148 7),Z5059,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2242,Z5563,Z2242,Z2242⟩,⟨(R u121 Z2952 121),(R Z6279 u77 77),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z3840,(R Z7294 u77 77),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u76 Z478 76),(R u69 Z4296 69),(R Z7657 u85 85),(R u76 Z478 76)⟩,⟨(R (R Z1499 u77 77) u85 85),Z5232,(R (R Z1499 u77 77) u85 85),(R (R Z1499 u77 77) u85 85)⟩,⟨Z2433,Z5715,Z2433,Z2433⟩,⟨Z3228,(R Z6727 u70 70),Z3228,Z3228⟩⟩,⟨⟨(R u7 Z725 7),(R u69 Z4636 69),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 Z1857 100),(R (R Z5350 u32 32) u96 96),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2655,Z5799,Z2655,Z2655⟩,⟨Z3458,Z6868,Z3458,Z3458⟩⟩,⟨⟨(R u28 Z987 28),Z4978,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u57 Z2095 57),Z5489,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2828,Z5972,Z2828,Z2828⟩,⟨Z3715,(R Z7070 u85 85),Z3715,Z3715⟩⟩,⟨⟨Z1235,Z5105,Z1235,Z1235⟩,⟨(R u100 Z2279 100),Z5584,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6380 u101 101),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,⟨Z3879,(R Z7363 u77 77),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R u69 Z4104 69),(R Z7455 u101 101),(R u1 Z36 1)⟩,⟨(R Z1337 u92 92),Z5138,(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R (R Z2345 u77 77) u101 101),(R (R Z5615 u32 32) u96 96),(R (R Z2345 u77 77) u101 101),(R (R Z2345 u77 77) u101 101)⟩,⟨(R u121 Z3056 121),(R Z6484 u85 85),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u76 Z585 76),(R u69 Z4404 69),Z7779,(R u76 Z585 76)⟩,⟨Z1569,Z5266,Z1569,Z1569⟩,⟨Z2495,Z5746,Z2495,Z2495⟩,⟨(R Z3315 u96 96),(R (R Z6767 u77 77) u85 85),(R Z3315 u96 96),(R Z3315 u96 96)⟩⟩,⟨⟨Z871,(R u69 Z4716 69),Z871,Z871⟩,⟨Z1928,Z5424,Z1928,Z1928⟩,⟨(R Z2690 u36 36),Z5829,(R Z2690 u36 36),(R Z2690 u36 36)⟩,⟨Z3548,(R (R Z6923 u70 70) u77 77),Z3548,Z3548⟩⟩,⟨⟨Z1076,Z5011,Z1076,Z1076⟩,⟨Z2185,(R (R Z5513 u32 32) u96 96),Z2185,Z2185⟩,⟨Z2885,(R Z6060 u70 70),Z2885,Z2885⟩,⟨Z3762,Z7193,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R Z269 u5 5),(R u69 Z4172 69),Z7538,(R Z269 u5 5)⟩,⟨Z1384,Z5177,Z1384,Z1384⟩,⟨(R u126 Z2382 126),(R (R Z5631 u32 32) u96 96),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6596 u116 116),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z652,(R u69 Z4516 69),(R Z7825 u116 116),Z652⟩,⟨(R u1 Z1678 1),Z5299,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u121 Z2544 121),Z5767,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3355,(R Z6806 u85 85),Z3355,Z3355⟩⟩,⟨⟨Z921,Z4926,Z921,Z921⟩,⟨(R u7 Z1984 7),Z5454,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z2769 u85 85) u101 101),Z5850,(R (R Z2769 u85 85) u101 101),(R (R Z2769 u85 85) u101 101)⟩,⟨Z3596,(R (R Z6973 u70 70) u85 85),Z3596,Z3596⟩⟩,⟨⟨(R Z1124 u85 85),Z5037,(R Z1124 u85 85),(R Z1124 u85 85)⟩,⟨Z2213,Z5543,Z2213,Z2213⟩,⟨(R u57 Z2933 57),Z6224,(R u57 Z2933 57),(R u57 Z2933 57)⟩,⟨Z3821,Z7264,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u7 Z343 7),(R u69 Z4240 69),Z7623,(R u7 Z343 7)⟩,⟨Z1450,Z5212,Z1450,Z1450⟩,⟨Z2409,(R (R Z5647 u32 32) u96 96),Z2409,Z2409⟩,⟨(R u126 Z3197 126),(R Z6695 u116 116),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z701 u77 77),(R u69 Z4580 69),(R Z701 u77 77),(R Z701 u77 77)⟩,⟨(R (R Z1787 u3 3) u36 36),Z5332,(R (R Z1787 u3 3) u36 36),(R (R Z1787 u3 3) u36 36)⟩,⟨(R Z2610 u116 116),Z5785,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3425,Z6830,Z3425,Z3425⟩⟩,⟨⟨Z974,Z4960,Z974,Z974⟩,⟨(R Z2053 u36 36),Z5472,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u126 Z2806 126),Z5868,(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨Z3670,(R (R Z7036 u70 70) u116 116),Z3670,Z3670⟩⟩,⟨⟨Z1189,Z5070,Z1189,Z1189⟩,⟨Z2254,Z5571,Z2254,Z2254⟩,⟨(R u121 Z2956 121),Z6300,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z3860,(R Z7303 u77 77),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R (R Z491 u66 66) u73 73),(R u69 Z4312 69),(R (R Z7671 u85 85) u116 116),(R (R Z491 u66 66) u73 73)⟩,⟨(R u62 Z1510 62),(R (R Z5237 u32 32) u96 96),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R (R Z2451 u79 79) u103 103),Z5725,(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,⟨(R Z3232 u64 64),Z6735,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R Z779 u12 12) u32 32),(R u69 Z4652 69),(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨(R u100 Z1866 100),Z5374,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R Z2660 u116 116),Z5805,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3472,(R Z6879 u116 116),Z3472,Z3472⟩⟩,⟨⟨Z997,(R (R Z4983 u32 32) u96 96),Z997,Z997⟩,⟨(R u121 Z2115 121),Z5495,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2836,Z5996,Z2836,Z2836⟩,⟨Z3725,(R Z7080 u116 116),Z3725,Z3725⟩⟩,⟨⟨(R u57 Z1248 57),Z5109,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u76 Z2284 76),(R (R Z5599 u32 32) u96 96),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6405,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,⟨Z3883,(R Z7369 u77 77),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R u69 Z4120 69),(R (R Z7477 u101 101) u116 116),(R u1 Z42 1)⟩,⟨Z1341,Z5146,Z1341,Z1341⟩,⟨(R u62 Z2351 62),(R (R Z5619 u32 32) u96 96),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R u121 Z3060 121),Z6508,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R (R u76 Z595 76) u92 92),(R u69 Z4420 69),(R (R Z7785 u101 101) u116 116),(R (R u76 Z595 76) u92 92)⟩,⟨Z1592,Z5274,Z1592,Z1592⟩,⟨Z2504,Z5751,Z2504,Z2504⟩,⟨Z3321,(R Z6775 u77 77),Z3321,Z3321⟩⟩,⟨⟨Z881,(R u69 Z4732 69),Z881,Z881⟩,⟨Z1937,Z5429,Z1937,Z1937⟩,⟨Z2723,Z5833,Z2723,Z2723⟩,⟨Z3569,(R (R (R Z6930 u70 70) u77 77) u116 116),Z3569,Z3569⟩⟩,⟨⟨Z1081,Z5016,Z1081,Z1081⟩,⟨Z2189,(R (R Z5517 u32 32) u96 96),Z2189,Z2189⟩,⟨(R Z2900 u64 64),(R (R Z6080 u70 70) u101 101),(R Z2900 u64 64),(R Z2900 u64 64)⟩,⟨Z3778,Z7224,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u7 Z306 7),(R u69 Z4188 69),(R Z7577 u85 85),(R u7 Z306 7)⟩,⟨(R Z1390 u92 92),Z5184,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u126 Z2390 126),(R (R Z5635 u32 32) u96 96),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6636,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z657,(R u69 Z4532 69),(R Z7832 u116 116),Z657⟩,⟨Z1720,Z5303,Z1720,Z1720⟩,⟨Z2563,Z5771,Z2563,Z2563⟩,⟨Z3375,(R Z6812 u101 101),Z3375,Z3375⟩⟩,⟨⟨(R Z942 u3 3),Z4933,(R Z942 u3 3),(R Z942 u3 3)⟩,⟨(R u7 Z1992 7),Z5459,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 Z2774 62),Z5856,(R u62 Z2774 62),(R u62 Z2774 62)⟩,⟨Z3613,(R Z6988 u70 70),Z3613,Z3613⟩⟩,⟨⟨(R u7 Z1132 7),Z5045,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2228,Z5550,Z2228,Z2228⟩,⟨(R u57 Z2941 57),(R Z6244 u77 77),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3827,(R Z7276 u116 116),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u1 Z398 1),(R u69 Z4260 69),(R Z7635 u85 85),(R u1 Z398 1)⟩,⟨Z1461,Z5221,Z1461,Z1461⟩,⟨Z2417,(R (R Z5651 u32 32) u96 96),Z2417,Z2417⟩,⟨(R u126 Z3202 126),(R Z6713 u70 70),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u7 Z707 7),(R u69 Z4604 69),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u100 Z1799 100),(R (R Z5342 u32 32) u96 96),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2619,Z5790,Z2619,Z2619⟩,⟨Z3441,Z6849,Z3441,Z3441⟩⟩,⟨⟨(R u28 Z978 28),Z4968,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u100 Z2068 100),Z5478,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u126 Z2813 126),Z5872,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3689,(R Z7055 u77 77),Z3689,Z3689⟩⟩,⟨⟨Z1205,(R (R Z5089 u32 32) u96 96),Z1205,Z1205⟩,⟨Z2271,Z5576,Z2271,Z2271⟩,⟨(R u121 Z2960 121),Z6324,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨Z3866,(R Z7328 u77 77),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R (R Z517 u3 3) u12 12),(R u69 Z4332 69),(R Z7682 u85 85),(R (R Z517 u3 3) u12 12)⟩,⟨(R u126 Z1533 126),(R (R Z5241 u32 32) u96 96),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2455,Z5733,Z2455,Z2455⟩,⟨Z3245,(R Z6752 u85 85),Z3245,Z3245⟩⟩,⟨⟨(R u76 Z797 76),(R u69 Z4668 69),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R (R u100 Z1870 100) u116 116),Z5389,(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,⟨(R Z2664 u116 116),Z5811,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3498,(R Z6892 u70 70),Z3498,Z3498⟩⟩,⟨⟨(R Z1017 u92 92),(R (R Z4987 u32 32) u96 96),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z2138,Z5500,Z2138,Z2138⟩,⟨Z2852,(R Z6008 u101 101),Z2852,Z2852⟩,⟨Z3737,(R Z7139 u101 101),Z3737,Z3737⟩⟩,⟨⟨(R u121 Z1274 121),Z5114,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u100 (R u76 Z2288 76) 100),(R (R Z5603 u32 32) u96 96),(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,⟨(R u57 Z3022 57),(R Z6428 u101 101),(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨(R u69 Z4052 69),(R (R Z7384 u77 77) u101 101),(R u69 Z4052 69),(R u69 Z4052 69)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u3 3) u12 12) u36 36),(R u69 Z4136 69),Z7490,(R (R (R Z163 u3 3) u12 12) u36 36)⟩,⟨(R u28 Z1347 28),Z5155,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u62 Z2360 62),(R (R Z5623 u32 32) u96 96),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R u28 Z3091 28),(R Z6528 u116 116),(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨Z602,(R (R u69 (R Z4440 u32 32) 69) u96 96),(R Z7792 u116 116),Z602⟩,⟨(R (R (R Z1604 u79 79) u87 87) u96 96),Z5283,(R (R (R Z1604 u79 79) u87 87) u96 96),(R (R (R Z1604 u79 79) u87 87) u96 96)⟩,⟨(R u57 Z2512 57),Z5755,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3328,(R Z6781 u85 85),Z3328,Z3328⟩⟩,⟨⟨Z903,Z4910,Z903,Z903⟩,⟨Z1950,(R (R Z5435 u32 32) u96 96),Z1950,Z1950⟩,⟨Z2735,Z5837,Z2735,Z2735⟩,⟨Z3582,(R (R Z6940 u70 70) u101 101),Z3582,Z3582⟩⟩,⟨⟨Z1088,Z5020,Z1088,Z1088⟩,⟨Z2196,Z5532,Z2196,Z2196⟩,⟨Z2914,(R Z6108 u77 77),Z2914,Z2914⟩,⟨Z3786,(R Z7234 u85 85),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u7 Z335 7),(R (R u69 (R Z4204 u32 32) 69) u96 96),Z7601,(R u7 Z335 7)⟩,⟨(R u28 Z1396 28),Z5190,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2396,(R (R Z5639 u32 32) u96 96),Z2396,Z2396⟩,⟨(R u62 Z3181 62),(R Z6656 u101 101),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z666,(R u69 Z4548 69),(R (R Z7842 u101 101) u116 116),Z666⟩,⟨(R Z1735 u36 36),Z5307,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2581,Z5776,Z2581,Z2581⟩,⟨Z3384,(R Z6816 u116 116),Z3384,Z3384⟩⟩,⟨⟨(R (R (R Z966 u67 67) u81 81) u87 87),(R (R Z4939 u32 32) u96 96),(R (R (R Z966 u67 67) u81 81) u87 87),(R (R (R Z966 u67 67) u81 81) u87 87)⟩,⟨(R u7 Z1997 7),Z5463,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 Z2783 62),Z5860,(R u62 Z2783 62),(R u62 Z2783 62)⟩,⟨Z3642,(R Z7006 u70 70),Z3642,Z3642⟩⟩,⟨⟨(R u7 Z1141 7),Z5050,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2238,Z5559,Z2238,Z2238⟩,⟨(R u57 Z2946 57),(R Z6268 u77 77),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z3833,Z7287,Z3833,Z3833⟩⟩⟩,⟨⟨⟨Z458,(R u69 Z4280 69),(R (R Z7641 u85 85) u116 116),Z458⟩,⟨Z1472,Z5227,Z1472,Z1472⟩,⟨Z2425,Z5711,Z2425,Z2425⟩,⟨(R u126 Z3208 126),(R Z6718 u70 70),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z719 7),(R u69 Z4620 69),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1848 100),(R (R Z5346 u32 32) u96 96),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2634,Z5794,Z2634,Z2634⟩,⟨Z3447,Z6856,Z3447,Z3447⟩⟩,⟨⟨Z982,Z4974,Z982,Z982⟩,⟨Z2083,Z5483,Z2083,Z2083⟩,⟨Z2821,(R Z5930 u101 101),Z2821,Z2821⟩,⟨Z3707,(R Z7064 u77 77),Z3707,Z3707⟩⟩,⟨⟨(R (R Z1231 u72 72) u87 87),Z5097,(R (R Z1231 u72 72) u87 87),(R (R Z1231 u72 72) u87 87)⟩,⟨(R u76 Z2275 76),Z5580,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u121 Z2964 121),Z6348,(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨Z3875,(R (R Z7339 u77 77) u85 85),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R (R (R Z545 u67 67) u73 73) u79 79),(R u69 Z4352 69),(R Z7703 u116 116),(R (R (R Z545 u67 67) u73 73) u79 79)⟩,⟨(R u126 Z1545 126),(R (R Z5245 u32 32) u96 96),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2472,Z5738,Z2472,Z2472⟩,⟨Z3259,(R Z6758 u101 101),Z3259,Z3259⟩⟩,⟨⟨(R u1 Z823 1),(R u69 Z4684 69),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1893 u5 5),Z5406,(R Z1893 u5 5),(R Z1893 u5 5)⟩,⟨Z2670,Z5816,Z2670,Z2670⟩,⟨Z3519,(R (R Z6901 u70 70) u77 77),Z3519,Z3519⟩⟩,⟨⟨(R (R Z1022 u92 92) u116 116),Z5002,(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨Z2159,Z5504,Z2159,Z2159⟩,⟨(R Z2872 u103 103),(R Z6024 u116 116),(R Z2872 u103 103),(R Z2872 u103 103)⟩,⟨Z3752,(R Z7165 u116 116),Z3752,Z3752⟩⟩,⟨⟨(R u28 Z1299 28),(R (R Z5119 u32 32) u96 96),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2306,(R (R Z5607 u32 32) u96 96),Z2306,Z2306⟩,⟨(R u57 Z3032 57),Z6448,(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨(R u69 Z4068 69),(R Z7392 u77 77),(R u69 Z4068 69),(R u69 Z4068 69)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34401 ok34401)
