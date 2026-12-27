import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1
import Mathlib
namespace Q7.Orbit012556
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
def fstPort (b : Bool) : Nat := if b then 0 else 26
def sndPort (b : Bool) : Nat := if b then 36 else 56
def common (b : Bool) : List Nat := if b then [4,32] else [24,58]
def exclL (b : Bool) : List Nat := if b then [1,2,8,16] else [10,18,27,30]
def exclR (b : Bool) : List Nat := if b then [37,38,44,52] else [40,48,57,60]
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
    (degree : ∀ p ∈ [0,26,36,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012556
namespace Q7.Orbit012556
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

end Q7.Orbit012556
namespace Cert012556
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
end Cert012556
namespace Cert012556
open Q7.Orbit012556
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,26,36,56]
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
  if b then [7,11,13,14,19,21,22,25,28,31,35,41,42,47,49,50,55,59,61,62]
  else [3,5,6,9,12,15,17,20,23,29,33,34,39,43,45,46,51,53,54,63]
def which (s t x : Nat) := if x = 4 ∨ x = 24 then s else t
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
end Cert012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 26 36 56 = [0,1,2,5,5,6] := by decide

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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,26,36,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012556
open Q7.Orbit012556 Cert012556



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
private def s37887 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244301) (lf 9530114062) (lf 57349)) (node (lf 125905692565637) (lf 1026916381881040942) (lf 1062970465587003472) (lf 125905692565637)) (node (lf 8523341855) (lf 8264952078723155656732) (lf 8523341855) (lf 8523341855)) (node (lf 8634112179769926238370) (lf 1112511164086730778) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 40134926082057) (lf 3293509) (lf 103365099356196) (lf 40134926082057)) (node (lf 7315234829) (lf 1117002671837872200) (lf 7315234829) (lf 7315234829)) (node (lf 8486466154191170060422) (lf 8412553059507934543912) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1007723) (lf 1062971565098647603) (lf 1007723) (lf 1007723))) (node (node (lf 79724123619464) (lf 3391869) (lf 8191147086930162090010) (lf 79724123619464)) (node (lf 106114751733905) (lf 900805697045331996) (lf 106114751733905) (lf 106114751733905)) (node (lf 12544308438262509879364) (lf 900825486912454720) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2007219) (lf 7231916385199915925512) (lf 2007219) (lf 2007219))) (node (node (lf 120958896808090) (lf 774704907143184412) (lf 9445804912619148918820) (lf 120958896808090)) (node (lf 12953526425) (lf 1026930675867746376) (lf 12953526425) (lf 12953526425)) (node (lf 14967070875) (lf 1112497969007476748) (lf 14967070875) (lf 14967070875)) (node (lf 114852675792886373586534460) (lf 6936669403027247153164) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 1138823) (lf 3277083) (lf 738668409583337486) (lf 1138823)) (node (lf 15503532199) (lf 1026927929504596020) (lf 9445804944504986124382) (lf 15503532199)) (node (lf 4362575921) (lf 9150485866255372320796) (lf 4362575921) (lf 4362575921)) (node (lf 1099008066820260036) (lf 891809487940640816) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 110511187435657) (lf 3342673) (lf 130853695766576) (lf 110511187435657)) (node (lf 130304812884133) (lf 116561319788628) (lf 130304812884133) (lf 130304812884133)) (node (lf 13490495625) (lf 1035920281594282024) (lf 13490495625) (lf 13490495625)) (node (lf 130307833233580) (lf 630578719991365640) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 10268893319) (lf 92368641548328) (lf 990876586591518746) (lf 10268893319)) (node (lf 1482805) (lf 1008893187614048286) (lf 1482805) (lf 1482805)) (node (lf 12618104419007622332438) (lf 1117009264142909524) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8389566565) (lf 9445615746041636225032) (lf 8389566565) (lf 8389566565))) (node (node (lf 122608365592719) (lf 1116978478823964700) (lf 8707854091473201627184) (lf 122608365592719)) (node (lf 1126004372998078618) (lf 1144037460319125600) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1008927827197329564) (lf 846754799298174990) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 9408965512754617893054) (lf 8781388846397831544844) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 4630618117) (lf 3244331) (lf 8117450176030667472910) (lf 4630618117)) (node (lf 89462576903014139050622984) (lf 1035935129162006586) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1153027620231151792) (lf 6346436652957855711262) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1108016365720846534) (lf 990899676335603763) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1206988891270258692) (lf 3277151) (lf 140750642741316) (lf 1206988891270258692)) (node (lf 131403519221927) (lf 1117015862219309152) (lf 131403519221927) (lf 131403519221927)) (node (lf 1695823) (lf 9371810775139363586092) (lf 1695823) (lf 1695823)) (node (lf 1076488969238724782) (lf 8781289765007005958152) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 50031738724379) (lf 123158389719136) (lf 8781442902787499622436) (lf 50031738724379)) (node (lf 417815) (lf 92368641425448) (lf 417815) (lf 417815)) (node (lf 16711868617) (lf 9127780360) (lf 16711868617) (lf 16711868617)) (node (lf 2040055) (lf 8781650052977196253192) (lf 2040055) (lf 2040055))) (node (node (lf 6510092313) (lf 107212987924510) (lf 8781541999571487998020) (lf 6510092313)) (node (lf 68723839311917) (lf 6420223628153316507676) (lf 68723839311917) (lf 68723839311917)) (node (lf 140202699612319) (lf 12616958003) (lf 140202699612319) (lf 140202699612319)) (node (lf 70926889394241) (lf 8117450174931155845132) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 4764852231) (lf 3522871) (lf 8781650056275731136526) (lf 4764852231)) (node (lf 7181131821) (lf 1116999922857476160) (lf 7181131821) (lf 7181131821)) (node (lf 125908377215173) (lf 954849990743326750) (lf 125908377215173) (lf 125908377215173)) (node (lf 827465) (lf 120952453726259) (lf 827465) (lf 827465))) (node (node (lf 96216999387271) (lf 3359091) (lf 129757271130206) (lf 96216999387271)) (node (lf 3288719401) (lf 1144040762276560998) (lf 3288719401) (lf 3288719401)) (node (lf 16040714383) (lf 1035923580129165358) (lf 16040714383) (lf 16040714383)) (node (lf 892977) (lf 7231817306008113594376) (lf 892977) (lf 892977))) (node (node (lf 1946378253) (lf 900827138058944536) (lf 8781541981979301953572) (lf 1946378253)) (node (lf 9076653869361316282518) (lf 864790094165835828) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1117015867253129368) (lf 999897532694511624) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 17114816747) (lf 8781289767206029213708) (lf 17114816747) (lf 17114816747))) (node (node (lf 88253503491431971867082756) (lf 107213659013160) (lf 9445804930211334963268) (lf 88253503491431971867082756)) (node (lf 106115557073053) (lf 7822194192156302082076) (lf 106115557073053) (lf 106115557073053)) (node (lf 6510321745) (lf 15838576691) (lf 6510321745) (lf 6510321745)) (node (lf 3227907) (lf 8191345237617185357836) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 155655) (lf 3162383) (lf 130851414065166) (lf 155655)) (node (lf 8412490009117514285188) (lf 107214061666350) (lf 1071978764487606352) (lf 8412490009117514285188)) (node (lf 17114341567) (lf 8264979100320919928860) (lf 17114341567) (lf 17114341567)) (node (lf 7315693605) (lf 846766893926080548) (lf 7315693605) (lf 7315693605))) (node (node (lf 9740205152083657170950) (lf 3227975) (lf 120957285662756) (lf 9740205152083657170950)) (node (lf 59926672416781) (lf 1144024264971190339) (lf 59926672416781) (lf 59926672416781)) (node (lf 4899528773) (lf 8412616109902717845544) (lf 4899528773) (lf 4899528773)) (node (lf 16040943843) (lf 1071986465699643500) (lf 16040943843) (lf 16040943843))) (node (node (lf 96766755176584) (lf 3539325) (lf 8781496940485470027802) (lf 96766755176584)) (node (lf 864788446912544912) (lf 1026906486611935260) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14832804051) (lf 1144019866925105216) (lf 14832804051) (lf 14832804051)) (node (lf 2023603) (lf 8191147077034557440008) (lf 2023603) (lf 2023603))) (node (node (lf 1302559) (lf 878300893853155356) (lf 8191237171017337569328) (lf 1302559)) (node (lf 16711622809) (lf 1144024266179592264) (lf 16711622809) (lf 16711622809)) (node (lf 1810525) (lf 1112510063635562508) (lf 1810525) (lf 1810525)) (node (lf 115457138711704186634616894) (lf 8191048000041778364428) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 1204363) (lf 3211553) (lf 8781388847497343172622) (lf 1204363)) (node (lf 15503581351) (lf 98965375647796) (lf 15503581351) (lf 15503581351)) (node (lf 8657575985) (lf 954848891231698972) (lf 8657575985) (lf 8657575985)) (node (lf 9003074083391570215076) (lf 999895880608145456) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 7379382255801213173892) (lf 3490133) (lf 12617121852) (lf 7379382255801213173892)) (node (lf 1062952877965025444) (lf 1026938372113596502) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 876635) (lf 7084333445201925619756) (lf 876635) (lf 876635)) (node (lf 1957999) (lf 8781280757807751200776) (lf 1957999) (lf 1957999))) (node (node (lf 14429708439) (lf 95667175841838) (lf 1153006175592775706) (lf 14429708439)) (node (lf 11363716797751741530148) (lf 774711504548495400) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 14967038151) (lf 1117019159747559526) (lf 14967038151) (lf 14967038151)) (node (lf 7852433461) (lf 8707754990291166740488) (lf 7852433461) (lf 7852433461))) (node (node (lf 999903581552459918) (lf 774706006654812190) (lf 7305793462074738245692) (lf 999903581552459918)) (node (lf 35738222026781) (lf 126453501886566) (lf 35738222026781) (lf 35738222026781)) (node (lf 1826911) (lf 990869989521514510) (lf 1826911) (lf 1826911)) (node (lf 70927023841377) (lf 792710505600253964) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 13221568645) (lf 3408175) (lf 9445615749340171108366) (lf 13221568645)) (node (lf 101716705222821) (lf 900825487919087680) (lf 101716705222821) (lf 101716705222821)) (node (lf 581699) (lf 6420241643651337650206) (lf 581699) (lf 581699)) (node (lf 9076870067985174806694) (lf 999906877402497092) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 6346382602072256233604) (lf 3309923) (lf 129755660517446) (lf 6346382602072256233604)) (node (lf 131403384938639) (lf 1144037459983581280) (lf 131403384938639) (lf 131403384938639)) (node (lf 5436465167) (lf 9150539918246993887276) (lf 5436465167) (lf 5436465167)) (node (lf 909421) (lf 96766150443016) (lf 909421) (lf 909421))) (node (node (lf 10404369013426366930962) (lf 136349106659448) (lf 9445579732637779984420) (lf 10404369013426366930962)) (node (lf 1515687) (lf 864785696119324716) (lf 1515687) (lf 1515687)) (node (lf 16711950549) (lf 1112479277041090568) (lf 16711950549) (lf 16711950549)) (node (lf 13872528070710259515448) (lf 9445804897225986129928) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1297089473536049180) (lf 878304193193394216) (lf 1062957271447371844) (lf 1297089473536049180)) (node (lf 68723570810909) (lf 7379454319987958022172) (lf 68723570810909) (lf 68723570810909)) (node (lf 9371954918371161194654) (lf 13288128563) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 141304358969569) (lf 9445615748240659480588) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 9597689991) (lf 3522875) (lf 90170288537626) (lf 9597689991)) (node (lf 1342130966965354530) (lf 1144021520621748288) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 8412670170696942895236) (lf 7379472340983537303592) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6778593321) (lf 122057803939920) (lf 6778593321) (lf 6778593321))) (node (node (lf 96217938911367) (lf 3539315) (lf 140753327095916) (lf 96217938911367)) (node (lf 4362477613) (lf 1144050657881211000) (lf 4362477613) (lf 4362477613)) (node (lf 5839167571) (lf 7379562419573154644020) (lf 5839167571) (lf 5839167571)) (node (lf 1056849) (lf 8781343808202534502408) (lf 1056849) (lf 1056849))) (node (node (lf 51129237069837) (lf 1008913529116033048) (lf 1062939679261327396) (lf 51129237069837)) (node (lf 3825639449) (lf 864793392700719162) (lf 3825639449) (lf 3825639449)) (node (lf 6241869907) (lf 1112519958971924488) (lf 6241869907) (lf 6241869907)) (node (lf 16846119099) (lf 96766418878476) (lf 16846119099) (lf 16846119099))) (node (node (lf 88255274414894044026257412) (lf 878307491996762156) (lf 1071965570347958342) (lf 88255274414894044026257412)) (node (lf 864795044787617948) (lf 774704906136551452) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 141302345490653) (lf 15973376110) (lf 141302345490653) (lf 141302345490653)) (node (lf 3449251) (lf 8707863078881247084556) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 548883) (lf 3293455) (lf 6936669404126758780942) (lf 548883)) (node (lf 1368103) (lf 878307492533633076) (lf 1153052355081388112) (lf 1368103)) (node (lf 12819226783) (lf 7379562406379015110684) (lf 12819226783) (lf 12819226783)) (node (lf 59930162274341) (lf 90167940087844) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 92919001325703) (lf 3195211) (lf 140748495257636) (lf 92919001325703)) (node (lf 59927477723149) (lf 1008922874092453972) (lf 59927477723149) (lf 59927477723149)) (node (lf 4899528713) (lf 9371846801737359360040) (lf 4899528713) (lf 4899528713)) (node (lf 8389501035) (lf 5239505895649074839560) (lf 8389501035) (lf 8389501035))) (node (node (lf 10403111059) (lf 3441023) (lf 8117450182627737239578) (lf 10403111059)) (node (lf 434227) (lf 756691608480841758) (lf 434227) (lf 434227)) (node (lf 16443482325) (lf 9371954905720602493000) (lf 16443482325) (lf 16443482325)) (node (lf 1859795) (lf 7305757404690416893960) (lf 1859795) (lf 1859795))) (node (node (lf 4228112399) (lf 878307490923020316) (lf 8117459201921619902512) (lf 4228112399)) (node (lf 8254873627) (lf 1144030863249358932) (lf 8254873627) (lf 8254873627)) (node (lf 68725987057693) (lf 1071955127001006092) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304358887647) (lf 6493992581253686394892) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1597587) (lf 3195173) (lf 792711605111881742) (lf 1597587)) (node (lf 2751782921) (lf 878307492936286266) (lf 2751782921) (lf 2751782921)) (node (lf 141300197744817) (lf 1008892086760243228) (lf 141300197744817) (lf 141300197744817)) (node (lf 6913024071) (lf 1071960072789655603) (lf 6913024071) (lf 6913024071))) (node (node (lf 7379454317793767399556) (lf 3539287) (lf 130854501072956) (lf 7379454317793767399556)) (node (lf 1433647) (lf 1117010368419266646) (lf 1433647) (lf 1433647)) (node (lf 1925327) (lf 810742499248603180) (lf 1925327) (lf 1925327)) (node (lf 8523735087) (lf 6051171642093026263048) (lf 8523735087) (lf 8523735087))) (node (node (lf 1677910025) (lf 102264246198330) (lf 8781713113267584204826) (lf 1677910025)) (node (lf 846777897163571364) (lf 864783497096069160) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 9076798001593970114710) (lf 16576544819) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16443547861) (lf 999873890375827464) (lf 16443547861) (lf 16443547861))) (node (node (lf 4362330141) (lf 864777999202385950) (lf 8781541995173441486908) (lf 4362330141)) (node (lf 68723570860085) (lf 9150395792063801491480) (lf 68723570860085) (lf 68723570860085)) (node (lf 69825364451359) (lf 10335182874) (lf 69825364451359) (lf 69825364451359)) (node (lf 8658083937) (lf 8781442889593360089100) (lf 8658083937) (lf 8658083937)))) (node (node (node (lf 882795696314450053) (lf 3375413) (lf 8707754993589701623822) (lf 882795696314450053)) (node (lf 6789194545579406164104) (lf 963875882702389312) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1728707) (lf 8264916051025648255006) (lf 1728707) (lf 1728707)) (node (lf 6913040425) (lf 1112519962998456388) (lf 6913040425) (lf 6913040425))) (node (node (lf 774704907278172292) (lf 3244397) (lf 14898937936) (lf 774704907278172292)) (node (lf 1071953480082833550) (lf 1117018061242564708) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 7449862223) (lf 1008900882853265452) (lf 7449862223) (lf 7449862223)) (node (lf 1056879) (lf 9127460872) (lf 1056879) (lf 1056879))) (node (node (lf 120407194837147) (lf 139647641542782) (lf 8191237164420267802660) (lf 120407194837147)) (node (lf 1466535) (lf 1008900884195442732) (lf 1466535) (lf 1466535)) (node (lf 16711852185) (lf 882803942382665736) (lf 16711852185) (lf 16711852185)) (node (lf 1153058410315284664) (lf 6493893502061884063756) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 11208532131) (lf 963877533915988008) (lf 8707854102468317904964) (lf 11208532131)) (node (lf 95509714816837451367415836) (lf 8486258964412544385052) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1843297) (lf 974928) (lf 1843297) (lf 1843297)) (node (lf 141304291852512) (lf 8707754992490189996044) (lf 141304291852512) (lf 141304291852512)))) (node (node (node (lf 10134610055) (lf 3408193) (lf 108861986488346) (lf 10134610055)) (node (lf 4094042157) (lf 963880284506996808) (lf 4094042157) (lf 4094042157)) (node (lf 98530627489893313900199942) (lf 6862972514117985091624) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8120770601) (lf 130849266335795) (lf 8120770601) (lf 8120770601))) (node (node (lf 7600842263877932630150) (lf 3424633) (lf 7305649328194964455450) (lf 7600842263877932630150)) (node (lf 106114751783085) (lf 1026904287588679704) (lf 106114751783085) (lf 106114751783085)) (node (lf 14295916691) (lf 8412616116499787612212) (lf 14295916691) (lf 14295916691)) (node (lf 958515) (lf 7231862342004387381256) (lf 958515) (lf 958515))) (node (node (lf 6241624093) (lf 1035935126880305176) (lf 8707854084876131860516) (lf 6241624093)) (node (lf 8120705081) (lf 1116994971833925690) (lf 8120705081) (lf 8120705081)) (node (lf 8255168603) (lf 806222408020246540) (lf 8255168603) (lf 8255168603)) (node (lf 70926889492541) (lf 9395896332) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 99517413499043) (lf 1026915282369413164) (lf 8781641079862801956934) (lf 99517413499043)) (node (lf 4362592303) (lf 8264925057125391384604) (lf 4362592303) (lf 4362592303)) (node (lf 1859683) (lf 792718200235491354) (lf 1859683) (lf 1859683)) (node (lf 3424519) (lf 9445795892225754628108) (lf 3424519) (lf 3424519))))) (node (node (node (node (lf 1138821) (lf 3490073) (lf 9445426598155821203470) (lf 1138821)) (node (lf 88859811084653856798556166) (lf 963869285632622644) (lf 8781713149551467921500) (lf 88859811084653856798556166)) (node (lf 1581121) (lf 9371810766343270563868) (lf 1581121) (lf 1581121)) (node (lf 134706081079493) (lf 1071946878650048548) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 92919001325701) (lf 3211601) (lf 11811815472) (lf 92919001325701)) (node (lf 103915728511117) (lf 1035944475614822484) (lf 103915728511117) (lf 103915728511117)) (node (lf 5436416009) (lf 9371900844932887904296) (lf 5436416009) (lf 5436416009)) (node (lf 68726792429613) (lf 6493884492663606050824) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 5838675991) (lf 85771571781660) (lf 891797393983979546) (lf 5838675991)) (node (lf 1482931) (lf 837756401773658142) (lf 1482931) (lf 1482931)) (node (lf 1761367) (lf 9150620998433449492552) (lf 1761367) (lf 1761367)) (node (lf 2007157) (lf 8117450172732132589576) (lf 2007157) (lf 2007157))) (node (node (lf 87421577519247) (lf 1008892087766876188) (lf 990888681219424304) (lf 87421577519247)) (node (lf 855787295844221082) (lf 1026943870007279712) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 12839492372788973043740) (lf 9529876494) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 9445881521099734106334) (lf 738667310071709708) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 872488965) (lf 3227943) (lf 7231970431693979353102) (lf 872488965)) (node (lf 3825541157) (lf 963872584167505978) (lf 3825541157) (lf 3825541157)) (node (lf 141300197695665) (lf 1035913684524515356) (lf 141300197695665) (lf 141300197695665)) (node (lf 61029808136231) (lf 107757508788275) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1155085) (lf 3293533) (lf 120959433146436) (lf 1155085)) (node (lf 4228243471) (lf 1144031966183538774) (lf 4228243471) (lf 4228243471)) (node (lf 1925339) (lf 837764097012875308) (lf 1925339) (lf 1925339)) (node (lf 131407411994799) (lf 7305550239107557474312) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 12416393353) (lf 109960827592776) (lf 792723699739787300) (lf 12416393353)) (node (lf 1098981675319574692) (lf 1008898685172187176) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 14430150809) (lf 806222407751811080) (lf 14430150809) (lf 14430150809)) (node (lf 991351) (lf 8707854069482969071624) (lf 991351) (lf 991351))) (node (node (lf 6510092319) (lf 1026907585788018718) (lf 891820483728162884) (lf 6510092319)) (node (lf 35738221977645) (lf 7895918118056491204636) (lf 35738221977645) (lf 35738221977645)) (node (lf 105785658228184424664121374) (lf 12013830180) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 70926889590881) (lf 8781496932788888633356) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 2617319431) (lf 3522869) (lf 8191345238716696985614) (lf 2617319431)) (node (lf 828759099802173576) (lf 1026926277485690944) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 11953940565910847266882) (lf 783713204902936606) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 8121016393) (lf 135802974240838) (lf 8121016393) (lf 8121016393))) (node (node (lf 1216014783430647814) (lf 3211631) (lf 122060555403356) (lf 1216014783430647814)) (node (lf 1450033) (lf 1144039659006836836) (lf 1450033) (lf 1450033)) (node (lf 16040714439) (lf 9372062976718496792620) (lf 16040714439) (lf 16040714439)) (node (lf 8657952817) (lf 130851011411976) (lf 8657952817) (lf 8657952817))) (node (node (lf 8043618172539944263818) (lf 810731505138958360) (lf 891802891542118436) (lf 8043618172539944263818)) (node (lf 2023615) (lf 1144008873016803372) (lf 2023615) (lf 2023615)) (node (lf 16711753881) (lf 98415418146824) (lf 16711753881) (lf 16711753881)) (node (lf 8389615675) (lf 639588118269378572) (lf 8389615675) (lf 8389615675))) (node (node (lf 29140078370853) (lf 1035935127954047016) (lf 8781650085962545086532) (lf 29140078370853)) (node (lf 103916399665325) (lf 6641602571436743295004) (lf 103916399665325) (lf 103916399665325)) (node (lf 70925010329681) (lf 16577691740) (lf 70925010329681) (lf 70925010329681)) (node (lf 1157564758855778496) (lf 999876089399083020) (lf 1157564758855778496) (lf 1157564758855778496)))) (node (node (node (lf 13356032135) (lf 3178821) (lf 129752707727386) (lf 13356032135)) (node (lf 3020201997) (lf 1026930679290298440) (lf 3020201997) (lf 3020201997)) (node (lf 127007083520135) (lf 7084360464600666636328) (lf 127007083520135) (lf 127007083520135)) (node (lf 8255283307) (lf 1071977664975962163) (lf 8255283307) (lf 8255283307))) (node (node (lf 97316511015053) (lf 3539321) (lf 7231916395095520575514) (lf 97316511015053)) (node (lf 106114751783057) (lf 783712106733486108) (lf 106114751783057) (lf 106114751783057)) (node (lf 8043744303020015894674) (lf 9150539925943575281722) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2023669) (lf 8191093033839028895752) (lf 2023669) (lf 2023669))) (node (node (lf 121508719730843) (lf 107212585271320) (lf 8781650068370359042084) (lf 121508719730843)) (node (lf 12416622761) (lf 1116998270368809024) (lf 12416622761) (lf 12416622761)) (node (lf 16846135515) (lf 16577036300) (lf 16846135515) (lf 16846135515)) (node (lf 114852675792889672658419772) (lf 130851279847436) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 125905692598437) (lf 107213927448620) (lf 8781713137456840015942) (lf 125905692598437)) (node (lf 4228341791) (lf 9371729701549977747484) (lf 4228341791) (lf 4228341791)) (node (lf 15772459235) (lf 84667764465690) (lf 15772459235) (lf 15772459235)) (node (lf 3260681) (lf 96766553096206) (lf 3260681) (lf 3260681)))))) (node (node (node (node (node (lf 155653) (lf 3260685) (lf 120955809267726) (lf 155653)) (node (lf 125906229436549) (lf 1026927929101942830) (lf 1071977664975962192) (lf 125906229436549)) (node (lf 12953575611) (lf 810733703155580956) (lf 12953575611) (lf 12953575611)) (node (lf 1876069) (lf 1071941381091909658) (lf 1876069) (lf 1876069))) (node (node (lf 9740205143286557491204) (lf 3342661) (lf 107763145932836) (lf 9740205143286557491204)) (node (lf 33538393350181) (lf 109960491925576) (lf 33538393350181) (lf 33538393350181)) (node (lf 8486466157489704943750) (lf 9150422822457658785832) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040960235) (lf 1062971565836959838) (lf 16040960235) (lf 16040960235))) (node (node (lf 792713258540826760) (lf 3416479) (lf 7231970438291049119770) (lf 792713258540826760)) (node (lf 7084346957107568115856) (lf 954848892573876252) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 1531287651155091538) (lf 9371846814931498893376) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 2056439) (lf 7305703361494888349704) (lf 2056439) (lf 2056439))) (node (node (lf 990895282651873420) (lf 783712106397941788) (lf 7305793455477668479024) (lf 990895282651873420)) (node (lf 16711688377) (lf 1035937875122503752) (lf 16711688377) (lf 16711688377)) (node (lf 14698569883) (lf 98415686582284) (lf 14698569883) (lf 14698569883)) (node (lf 2089087) (lf 7231817308207136849932) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1204359) (lf 3293467) (lf 8117306060842591354894) (lf 1204359)) (node (lf 11745419427) (lf 1035926879670681652) (lf 9445804952201567518828) (lf 11745419427)) (node (lf 70922862567473) (lf 900805695703154716) (lf 70922862567473) (lf 70922862567473)) (node (lf 1099008066820260004) (lf 1112497971423395888) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 110512261177481) (lf 3375445) (lf 140749300564016) (lf 110512261177481)) (node (lf 130303739076749) (lf 1144030866671910996) (lf 130303739076749) (lf 130303739076749)) (node (lf 110514207752328) (lf 1116985074887098408) (lf 110514207752328) (lf 110514207752328)) (node (lf 15906717868) (lf 8117197971152999383048) (lf 15906717868) (lf 15906717868))) (node (node (lf 10671546515) (lf 107213659177000) (lf 999883785980477466) (lf 10671546515)) (node (lf 33538930286629) (lf 1116979578671136798) (lf 33538930286629) (lf 33538930286629)) (node (lf 14967038163) (lf 9372062998708729348180) (lf 14967038163) (lf 14967038163)) (node (lf 8389566549) (lf 891787498379329544) (lf 8389566549) (lf 8389566549))) (node (node (lf 855771350710796430) (lf 1116999920441557020) (lf 8781641067768174051376) (lf 855771350710796430)) (node (lf 1548349) (lf 1117018061578109028) (lf 1548349) (lf 1548349)) (node (lf 123160135155868) (lf 1112496869630050318) (lf 123160135155868) (lf 123160135155868)) (node (lf 2105473) (lf 9445471633052583362572) (lf 2105473) (lf 2105473)))) (node (node (node (lf 4630814725) (lf 3260715) (lf 8191237152325639897102) (lf 4630814725)) (node (lf 97318121824421) (lf 1116994971498381370) (lf 97318121824421) (lf 97318121824421)) (node (lf 1153027620231119024) (lf 6862945487022662680606) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1108016365720846502) (lf 990899682174271556) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 95117487743109) (lf 3318163) (lf 13288210502) (lf 95117487743109)) (node (lf 105015240155279) (lf 1117015865977405536) (lf 105015240155279) (lf 105015240155279)) (node (lf 5436465223) (lf 900814491796176940) (lf 5436465223) (lf 5436465223)) (node (lf 1144045712696787118) (lf 9445372551661757775880) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 10404224882845128286226) (lf 125353990381668) (lf 7231970443788607258660) (lf 10404224882845128286226)) (node (lf 93696104730989123072213014) (lf 1144006673993547816) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14430052505) (lf 806229004821676040) (lf 14430052505) (lf 14430052505)) (node (lf 2089207) (lf 9445732839631948070920) (lf 2089207) (lf 2089207))) (node (node (lf 1297071879068287000) (lf 878296496611885096) (lf 9445624786226239815748) (lf 1297071879068287000)) (node (lf 68723839311901) (lf 6641584557038233780252) (lf 68723839311901) (lf 68723839311901)) (node (lf 140202699579551) (lf 12617932860) (lf 140202699579551) (lf 140202699579551)) (node (lf 8658034785) (lf 8191237151226128269324) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 4764917767) (lf 3359035) (lf 8781713106670514438158) (lf 4764917767)) (node (lf 1342104577880981538) (lf 105562445414464) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 1026937276696404162) (lf 1035914784036143134) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 827433) (lf 120954265763920) (lf 827433) (lf 827433))) (node (node (lf 96217938927759) (lf 3391859) (lf 130856782774366) (lf 96217938927759)) (node (lf 4362477615) (lf 136348770992248) (lf 4362477615) (lf 4362477615)) (node (lf 5436465225) (lf 1116988373421981742) (lf 5436465225) (lf 5436465225)) (node (lf 8657936465) (lf 7305604282303086018568) (lf 8657936465) (lf 8657936465))) (node (node (lf 4093878299) (lf 954846693215076376) (lf 9445624768634053771300) (lf 4093878299)) (node (lf 1515577) (lf 900818891184865332) (lf 1515577) (lf 1515577)) (node (lf 1117015867118911640) (lf 1062947927477813256) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 17114816731) (lf 9445372553860781031436) (lf 17114816731) (lf 17114816731))) (node (node (lf 88255274414894044227608610) (lf 1144021519011135528) (lf 990900775847329862) (lf 88255274414894044227608610)) (node (lf 103915996946589) (lf 8264916049926136627228) (lf 103915996946589) (lf 103915996946589)) (node (lf 8657838173) (lf 15839158380) (lf 8657838173) (lf 8657838173)) (node (lf 3252619) (lf 8707854071681992327180) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 286727) (lf 3211535) (lf 140747018862606) (lf 286727)) (node (lf 8412526037914533249156) (lf 1144021519413788718) (lf 1153043558988234832) (lf 8412526037914533249156)) (node (lf 12819325103) (lf 8486340029205837201436) (lf 12819325103) (lf 12819325103)) (node (lf 7852564549) (lf 1112497970618089508) (lf 7852564549) (lf 7852564549))) (node (node (lf 9740205152083657170948) (lf 3293511) (lf 122056797306916) (lf 9740205152083657170948)) (node (lf 33538124849165) (lf 1144024269602144328) (lf 33538124849165) (lf 33538124849165)) (node (lf 40136939708425) (lf 8486403086197690269736) (lf 40136939708425) (lf 40136939708425)) (node (lf 16846282987) (lf 1112519965682810988) (lf 16846282987) (lf 16846282987))) (node (node (lf 1204243) (lf 3359103) (lf 9445579727140221845530) (lf 1204243)) (node (lf 864788446912512144) (lf 1035913685866692636) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 14295916741) (lf 954873080487510088) (lf 14295916741) (lf 14295916741)) (node (lf 2056419) (lf 8707655911099364409352) (lf 2056419) (lf 2056419))) (node (node (lf 2080595983) (lf 837755301926486044) (lf 8707746005082144538672) (lf 2080595983)) (node (lf 1531963) (lf 1008922874427998292) (lf 1531963) (lf 1531963)) (node (lf 53332555817045) (lf 1112511163147206668) (lf 53332555817045) (lf 53332555817045)) (node (lf 141304358985967) (lf 8707556834106585333772) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 1335435) (lf 3277089) (lf 9445471634152094990350) (lf 1335435)) (node (lf 15503515783) (lf 107214464319540) (lf 15503515783) (lf 15503515783)) (node (lf 96718788228421268288241712) (lf 8265105201110486532124) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1099008066820014244) (lf 891816092325429308) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 7379454313395251101828) (lf 3359063) (lf 120958896275516) (lf 7379454313395251101828)) (node (lf 1062946280693858444) (lf 1035945571368353878) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1486246157188972610) (lf 9150368781461153497132) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 8523735147) (lf 9445363544462503018504) (lf 8523735147) (lf 8523735147))) (node (node (lf 14429642887) (lf 107214061830190) (lf 8191345245313766752282) (lf 14429642887)) (node (lf 11363716799950764785700) (lf 783718703803252776) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 14967038103) (lf 1144050653250683000) (lf 14967038103) (lf 14967038103)) (node (lf 16712114405) (lf 8781541966586139164680) (lf 16712114405) (lf 16712114405))) (node (node (lf 999903581552427150) (lf 878296495940796446) (lf 8117450201319434911804) (lf 999903581552427150)) (node (lf 68723839311931) (lf 136349106536568) (lf 68723839311931) (lf 68723839311931)) (node (lf 69825498701911) (lf 1112518859862933518) (lf 69825498701911) (lf 69825498701911)) (node (lf 70927023841345) (lf 8117360102938608271372) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 11074117765) (lf 3440943) (lf 891790796914212878) (lf 11074117765)) (node (lf 97318121808009) (lf 900827140743299136) (lf 97318121808009) (lf 97318121808009)) (node (lf 811075) (lf 6862963501421172195358) (lf 811075) (lf 811075)) (node (lf 843877) (lf 1062957276212330564) (lf 843877) (lf 843877))) (node (node (lf 702640716170477700) (lf 3309929) (lf 130855172161606) (lf 702640716170477700)) (node (lf 131404458745999) (lf 1144037463741677664) (lf 131404458745999) (lf 131404458745999)) (node (lf 6375989319) (lf 954857687324721196) (lf 6375989319) (lf 6375989319)) (node (lf 8657952877) (lf 103363220307976) (lf 8657952877) (lf 8657952877))) (node (node (lf 10404369013426501148690) (lf 136352529252472) (lf 7305793448880598712356) (lf 10404369013426501148690)) (node (lf 1515671) (lf 900814493138354220) (lf 1515671) (lf 1515671)) (node (lf 15101239449) (lf 1112485874110955528) (lf 15101239449) (lf 15101239449)) (node (lf 17249018101) (lf 78074720927756) (lf 17249018101) (lf 17249018101))) (node (node (lf 1297089473536032792) (lf 878307491728326696) (lf 1071964470836330564) (lf 1297089473536032792)) (node (lf 68723570745373) (lf 7822176177757792567324) (lf 68723570745373) (lf 68723570745373)) (node (lf 9371954918371161129118) (lf 13289021510) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 141304358969537) (lf 891789697402585100) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 10134560903) (lf 3309885) (lf 96767358402586) (lf 10134560903)) (node (lf 1342130966965370914) (lf 954873081494143048) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 1026937276495052932) (lf 7822194198753371848744) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 991305) (lf 135804584968272) (lf 991305) (lf 991305))) (node (node (lf 113811198828687) (lf 3252619) (lf 140753461313646) (lf 113811198828687)) (node (lf 4362477609) (lf 139651063988348) (lf 4362477609) (lf 4362477609)) (node (lf 6107603027) (lf 9150449850652492824628) (lf 6107603027) (lf 6107603027)) (node (lf 1056817) (lf 9445426594857286320136) (lf 1056817) (lf 1056817))) (node (node (lf 51131384569883) (lf 1026904287253135384) (lf 1071946878650286116) (lf 51131384569883)) (node (lf 8120639541) (lf 900822189719748666) (lf 8120639541) (lf 8120639541)) (node (lf 8255152219) (lf 1152996279987888136) (lf 8255152219) (lf 8255152219)) (node (lf 1144052309766652090) (lf 103363488743436) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 88255274414894044227608580) (lf 900827139401121836) (lf 1153030364848586822) (lf 88255274414894044227608580)) (node (lf 851282596235411612) (lf 9371720694350722990108) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 17248821471) (lf 15972884590) (lf 17248821471) (lf 17248821471)) (node (lf 3514795) (lf 8781650055176219508748) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 548899) (lf 3326223) (lf 7231817309306648477710) (lf 548899)) (node (lf 3154452519) (lf 900818890849321012) (lf 8707863122861712195676) (lf 3154452519)) (node (lf 17114325167) (lf 8265006121918684200988) (lf 17114325167) (lf 17114325167)) (node (lf 130307497681093) (lf 990882084149420068) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 110511187370119) (lf 3244363) (lf 103365904662576) (lf 110511187370119)) (node (lf 103915728511141) (lf 1008922877850550356) (lf 103915728511141) (lf 103915728511141)) (node (lf 5436416069) (lf 8486457129393218813992) (lf 5436416069) (lf 5436416069)) (node (lf 8389501029) (lf 76974940848136) (lf 8389501029) (lf 8389501029))) (node (node (lf 14161240211) (lf 3539327) (lf 8191237158922709663770) (lf 14161240211)) (node (lf 483379) (lf 774706006990356510) (lf 483379) (lf 483379)) (node (lf 16443416773) (lf 8486529204579442917448) (lf 16443416773) (lf 16443416773)) (node (lf 1859763) (lf 8117414143935113560072) (lf 1859763) (lf 1859763))) (node (node (lf 6375596047) (lf 900805696709787676) (lf 8191246178216592326704) (lf 6375596047)) (node (lf 94905178124558541550665754) (lf 1008923973939626070) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725718556701) (lf 1112519959240359948) (lf 68725718556701) (lf 68725718556701)) (node (lf 141304358887615) (lf 6936714439023520940044) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1597603) (lf 3227941) (lf 8117360104038119899150) (lf 1597603)) (node (lf 26940786647049) (lf 900822189384204346) (lf 26940786647049) (lf 26940786647049)) (node (lf 106115557171377) (lf 9371954881531346681884) (lf 106115557171377) (lf 106115557171377)) (node (lf 7449927751) (lf 891820483057057843) (lf 7449927751) (lf 7449927751))) (node (node (lf 1155211) (lf 3178845) (lf 140750105870396) (lf 1155211)) (node (lf 3288719375) (lf 117657073320022) (lf 3288719375) (lf 3288719375)) (node (lf 1695883) (lf 9371756731943835041836) (lf 1695883) (lf 1695883)) (node (lf 69826438291503) (lf 6493893499862860808200) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 3825410057) (lf 107214867136570) (lf 9445795899922336022554) (lf 3825410057)) (node (lf 9002857885867424759972) (lf 900812294115098664) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15101255893) (lf 135805658841139) (lf 15101255893) (lf 15101255893)) (node (lf 16443547829) (lf 1062924286098538504) (lf 16443547829) (lf 16443547829))) (node (node (lf 6509813789) (lf 954849991749959710) (lf 8707854098070271393852) (lf 6509813789)) (node (lf 33539064438813) (lf 9371846792941266337816) (lf 33539064438813) (lf 33539064438813)) (node (lf 69825364418591) (lf 12013748250) (lf 69825364418591) (lf 69825364418591)) (node (lf 8658083905) (lf 7231970430594467725324) (lf 8658083905) (lf 8658083905)))) (node (node (node (lf 1105927) (lf 3391797) (lf 8781541969884674048014) (lf 1105927)) (node (lf 828759099802173604) (lf 963877535526600768) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1859779) (lf 9150359766565317345310) (lf 1859779) (lf 1859779)) (node (lf 991335) (lf 1153029268759904324) (lf 991335) (lf 991335))) (node (node (lf 1171471) (lf 3260781) (lf 15838576720) (lf 1171471)) (node (lf 1071961176731410574) (lf 1117018065000661092) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 6375989263) (lf 9371954890327439704108) (lf 6375989263) (lf 6375989263)) (node (lf 909393) (lf 120955406614536) (lf 909393) (lf 909393))) (node (node (lf 120407194820755) (lf 139651064135806) (lf 8707745998485074772004) (lf 120407194820755)) (node (lf 1466519) (lf 1026915282704957484) (lf 1466519) (lf 1466519)) (node (lf 16711950537) (lf 891811141637423112) (lf 16711950537) (lf 16711950537)) (node (lf 2056315) (lf 6936615359831718608908) (lf 2056315) (lf 2056315))) (node (node (lf 15235063971) (lf 1008898684836642856) (lf 8781641078763290329156) (lf 15235063971)) (node (lf 106115557187765) (lf 9150341751067296202780) (lf 106115557187765) (lf 106115557187765)) (node (lf 53332690051153) (lf 2023504) (lf 53332690051153) (lf 53332690051153)) (node (lf 141304291852480) (lf 8781541968785162420236) (lf 141304291852480) (lf 141304291852480)))) (node (node (node (lf 11208351879) (lf 3440961) (lf 10335420442) (lf 11208351879)) (node (lf 3288702989) (lf 1008916277022687304) (lf 3288702989) (lf 3288702989)) (node (lf 98531217785703672605851654) (lf 7822203205952626606120) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13282196221107966115880) (lf 135805658841168) (lf 13282196221107966115880) (lf 13282196221107966115880))) (node (node (lf 7600842271574581174410) (lf 3449251) (lf 738675006653104154) (lf 7600842271574581174410)) (node (lf 97318524526737) (lf 711654512695427100) (lf 97318524526737) (lf 97318524526737)) (node (lf 14698602707) (lf 9371846808334429126708) (lf 14698602707) (lf 14698602707)) (node (lf 1007699) (lf 7305649318299359805448) (lf 1007699) (lf 1007699))) (node (node (lf 51131384569869) (lf 1116976279800709144) (lf 8781641061171104284708) (lf 51131384569869)) (node (lf 8120639529) (lf 102264246075450) (lf 8120639529) (lf 8120639529)) (node (lf 6376087579) (lf 639588120886624268) (lf 6376087579) (lf 6376087579)) (node (lf 70926889361469) (lf 120955675049996) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 125905692565667) (lf 1026927928967725100) (lf 8707863110767084290118) (lf 125905692565667)) (node (lf 4362592287) (lf 8486285986010308657180) (lf 4362592287) (lf 4362592287)) (node (lf 7181475939) (lf 846761396367941658) (lf 7181475939) (lf 7181475939)) (node (lf 3178761) (lf 9445804899425009385484) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1204357) (lf 3162395) (lf 6493992582353198022670) (lf 1204357)) (node (lf 11342766243) (lf 1008905281906409524) (lf 9445795936206219739228) (lf 11342766243)) (node (lf 4362592305) (lf 8265042150715703230492) (lf 4362592305) (lf 4362592305)) (node (lf 134706081079461) (lf 1112519960850972708) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 110511187370117) (lf 3244369) (lf 120958090969136) (lf 110511187370117)) (node (lf 130304812916909) (lf 1117009265149542484) (lf 130304812916909) (lf 130304812916909)) (node (lf 13490512069) (lf 8486529186987256873000) (lf 13490512069) (lf 13490512069)) (node (lf 13429788191944845590572) (lf 6936606350433440595976) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 5838725143) (lf 107212853870620) (lf 8117459189826991996954) (lf 5838725143)) (node (lf 1532083) (lf 864777999537930270) (lf 1532083) (lf 1532083)) (node (lf 52232641470535) (lf 9371981927318366765128) (lf 52232641470535) (lf 52232641470535)) (node (lf 8389599349) (lf 8191237149027105013768) (lf 8389599349) (lf 8389599349))) (node (node (lf 105014032031887) (lf 1008913529384468508) (lf 1062946276331094064) (lf 105014032031887)) (node (lf 1126004373065261234) (lf 1035951069262037088) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 12839492374438441811996) (lf 12013649934) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 9445881521099734106302) (lf 8117306059743079727116) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 2483101701) (lf 3457321) (lf 7305757407988951777294) (lf 2483101701)) (node (lf 2751766537) (lf 1008908580441292858) (lf 2751766537) (lf 2751766537)) (node (lf 869299194305118384) (lf 1116978477817331740) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 131407143526599) (lf 107764152664132) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 147336437276676) (lf 3342685) (lf 122058944790596) (lf 147336437276676)) (node (lf 7449468943) (lf 1026943869671735392) (lf 7449468943) (lf 7449468943)) (node (lf 1794187) (lf 9371783753541599313964) (lf 1794187) (lf 1794187)) (node (lf 140203773452463) (lf 639585919246123016) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 101165338640520) (lf 109964250185800) (lf 8117360116132747804708) (lf 101165338640520)) (node (lf 466967) (lf 1026913083681701928) (lf 466967) (lf 466967)) (node (lf 15101255881) (lf 1112467182413004808) (lf 15101255881) (lf 15101255881)) (node (lf 1040503) (lf 8781641045777941495816) (lf 1040503) (lf 1040503))) (node (node (lf 4362313753) (lf 1035914785042776094) (lf 8117459212916736180292) (lf 4362313753)) (node (lf 35738221977629) (lf 8264852999531353325596) (lf 35738221977629) (lf 35738221977629)) (node (lf 105785658223678075989245982) (lf 11811577904) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 70926889590849) (lf 9445579719443640451084) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 4764803079) (lf 3359031) (lf 8707854072781503954958) (lf 4764803079)) (node (lf 828759099802157192) (lf 1026927930309902400) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 11953868501719538221060) (lf 6862999530218191224862) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 8121016361) (lf 1112510067527876678) (lf 8121016361) (lf 8121016361))) (node (node (lf 1216014783430770703) (lf 3285391) (lf 129757136912476) (lf 1216014783430770703)) (node (lf 26941189365801) (lf 1144039662764933220) (lf 26941189365801) (lf 26941189365801)) (node (lf 13893165199) (lf 1144008871808827436) (lf 13893165199) (lf 13893165199)) (node (lf 7449747505) (lf 140746616209416) (lf 7449747505) (lf 7449747505))) (node (node (lf 8043618171440365453450) (lf 864774700667502616) (lf 8117459195324550135844) (lf 8043618171440365453450)) (node (lf 1368215) (lf 864786795630952494) (lf 1368215) (lf 1368215)) (node (lf 1117015867253227720) (lf 135798813491208) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 8523833435) (lf 8117206980551277395980) (lf 8523833435) (lf 8523833435))) (node (node (lf 55528357437477) (lf 1116985075893731368) (lf 9445732872617296904260) (lf 55528357437477)) (node (lf 103916399599773) (lf 6862963500321660567580) (lf 103916399599773) (lf 103916399599773)) (node (lf 6510338129) (lf 14898937907) (lf 6510338129) (lf 6510338129)) (node (lf 141303889002688) (lf 1062926485121794060) (lf 141303889002688) (lf 141303889002688)))) (node (node (node (lf 7305658333200028598407) (lf 3195205) (lf 130852219371546) (lf 7305658333200028598407)) (node (lf 7315234853) (lf 1035937874786959432) (lf 7315234853) (lf 7315234853)) (node (lf 8486466157489772093634) (lf 7379508369780556333096) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 893035) (lf 1112519964609069148) (lf 893035) (lf 893035))) (node (node (lf 97316511015049) (lf 3187075) (lf 7305703371390492999706) (lf 97316511015049)) (node (lf 106114751766697) (lf 810733704497758236) (lf 106114751766697) (lf 106114751766697)) (node (lf 1744981) (lf 954865383906115642) (lf 1744981) (lf 1744981)) (node (lf 2056437) (lf 8707601867903835865096) (lf 2056437) (lf 2056437))) (node (node (lf 121508719730829) (lf 1144021517937393688) (lf 9445732855025110859812) (lf 121508719730829)) (node (lf 12416622745) (lf 105562780958784) (lf 12416622745) (lf 12416622745)) (node (lf 14832853147) (lf 1112479277309526028) (lf 14832853147) (lf 14832853147)) (node (lf 114852675792889672658288700) (lf 140746884644876) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 125906229469349) (lf 878307492130979886) (lf 9445795924111591833670) (lf 125906229469349)) (node (lf 8523341883) (lf 6862999529118679597084) (lf 8523341883) (lf 8523341883)) (node (lf 15772475619) (lf 98416626106394) (lf 15772475619) (lf 15772475619)) (node (lf 3326217) (lf 103363622961166) (lf 3326217) (lf 3326217)))))) (node (node (node (node (node (lf 286725) (lf 3293453) (lf 122055320911886) (lf 286725)) (node (lf 6641602578041397330052) (lf 1035935128356700206) (lf 1153042459476590672) (lf 6641602578041397330052)) (node (lf 12953575599) (lf 7084387479601361141788) (lf 12953575599) (lf 12953575599)) (node (lf 6778806341) (lf 806241101328810020) (lf 6778806341) (lf 6778806341))) (node (node (lf 9740205152082650513412) (lf 3162439) (lf 108862657576996) (lf 9740205152082650513412)) (node (lf 26941055082509) (lf 109964250021960) (lf 26941055082509) (lf 26941055082509)) (node (lf 1646665) (lf 837761897989619752) (lf 1646665) (lf 1646665)) (node (lf 15906726115) (lf 1071978764487606323) (lf 15906726115) (lf 15906726115))) (node (node (lf 96766755192972) (lf 3441021) (lf 8117414153830718210074) (lf 96766755192972)) (node (lf 864788446912544936) (lf 963856091828633628) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1531287650685304900) (lf 1116998269026631744) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 2023651) (lf 792708306576998408) (lf 2023651) (lf 2023651))) (node (node (lf 990895282651873420) (lf 878297595318222876) (lf 882802289357127728) (lf 990895282651873420)) (node (lf 12416524441) (lf 1117002668415320136) (lf 12416524441) (lf 12416524441)) (node (lf 16846119067) (lf 135799081926668) (lf 16846119067) (lf 16846119067)) (node (lf 70927023726687) (lf 693631313797922828) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 1335431) (lf 3326235) (lf 8191093037137563779086) (lf 1335431)) (node (lf 15503515811) (lf 1116991672963498036) (lf 15503515811) (lf 15503515811)) (node (lf 8657575997) (lf 9371846795140289593372) (lf 8657575997) (lf 8657575997)) (node (lf 1062975421309026468) (lf 96762392371248) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 110512261243017) (lf 3391829) (lf 107764756545596) (lf 110512261243017)) (node (lf 130304812884109) (lf 1008923973604081750) (lf 130304812884109) (lf 130304812884109)) (node (lf 745551) (lf 9372062974519473537064) (lf 745551) (lf 745551)) (node (lf 130307833233580) (lf 8190984947447971807240) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 14429642899) (lf 94567664803884) (lf 1062934181703188506) (lf 14429642899)) (node (lf 93091568025198314593337380) (lf 86871083286558) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430134471) (lf 1144030862041382996) (lf 14430134471) (lf 14430134471)) (node (lf 8389566517) (lf 8117459179931387346952) (lf 8389566517) (lf 8389566517))) (node (node (lf 999886538786652302) (lf 107212853706780) (lf 8781650074967428808752) (lf 999886538786652302)) (node (lf 35738222026805) (lf 125353990258788) (lf 35738222026805) (lf 35738222026805)) (node (lf 121510666338460) (lf 78070694699022) (lf 121510666338460) (lf 121510666338460)) (node (lf 70927023841401) (lf 7231916387398939181068) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 9463472261) (lf 3309867) (lf 8707745986390446866446) (lf 9463472261)) (node (lf 92919941079177) (lf 1116999922454822970) (lf 92919941079177) (lf 92919941079177)) (node (lf 1153027620096901296) (lf 7379454321087469649950) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1108012517094375590) (lf 999906875724562483) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 95118293082253) (lf 3342687) (lf 120959567364166) (lf 95118293082253)) (node (lf 131404458762415) (lf 123154631458912) (lf 131404458762415) (lf 131404458762415)) (node (lf 6376005711) (lf 9371846803936382615596) (lf 6376005711) (lf 6376005711)) (node (lf 1144045712428351662) (lf 84671522357256) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 10404368998033204142098) (lf 125357412974692) (lf 7305757420083579682852) (lf 10404368998033204142098)) (node (lf 1515699) (lf 810742500590780460) (lf 1515699) (lf 1515699)) (node (lf 16711868569) (lf 1112473779482869768) (lf 16711868569) (lf 16711868569)) (node (lf 2023655) (lf 8781713103371979554824) (lf 2023655) (lf 2023655))) (node (node (lf 1297089471254331416) (lf 878297596123529256) (lf 990899676335702084) (lf 1297089471254331416)) (node (lf 33538661785629) (lf 6862945485923151052828) (lf 33538661785629) (lf 33538661785629)) (node (lf 9371954918371161194702) (lf 16577429564) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 8658034753) (lf 8707745985290935238668) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 4765048839) (lf 3391803) (lf 9445795893325266255886) (lf 4765048839)) (node (lf 1342130966160048162) (lf 107215269625920) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 954873085387358340) (lf 1144001175227432990) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 8121000009) (lf 135804450734160) (lf 8121000009) (lf 8121000009))) (node (node (lf 113810124972175) (lf 3424627) (lf 140752387571806) (lf 113810124972175)) (node (lf 35737416605737) (lf 136352529088632) (lf 35737416605737) (lf 35737416605737)) (node (lf 6510223433) (lf 7084387492795500675124) (lf 6510223433) (lf 6510223433)) (node (lf 8657936433) (lf 693629114774667272) (lf 8657936433) (lf 8657936433))) (node (node (lf 6241361947) (lf 963853892469833752) (lf 990882084149657636) (lf 6241361947)) (node (lf 4362543157) (lf 1008905282241953844) (lf 4362543157) (lf 4362543157)) (node (lf 1794139) (lf 1071931485487259656) (lf 1794139) (lf 1794139)) (node (lf 17114816699) (lf 84671790792716) (lf 17114816699) (lf 17114816699))) (node (node (lf 88255274378863047984037892) (lf 878300894926897196) (lf 999907975236288582) (lf 88255274378863047984037892)) (node (lf 864795044787683500) (lf 8486276978811053899804) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 8657838161) (lf 16577822828) (lf 8657838161) (lf 8657838161)) (node (lf 3318163) (lf 8781641047976964751372) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 548871) (lf 3244303) (lf 6051225688587089690638) (lf 548871)) (node (lf 8412526040113556504708) (lf 878304193998700596) (lf 1071986461069115472) (lf 8412526040113556504708)) (node (lf 12819325087) (lf 9150422815860589019164) (lf 12819325087) (lf 12819325087)) (node (lf 7852564517) (lf 90165322604580) (lf 7852564517) (lf 7852564517))) (node (node (lf 84122371432583) (lf 3342663) (lf 129753378816036) (lf 84122371432583)) (node (lf 59927477723173) (lf 963886877818667092) (lf 59927477723173) (lf 59927477723173)) (node (lf 5436416071) (lf 9150485872852442087464) (lf 5436416071) (lf 5436416071)) (node (lf 1126030764565946594) (lf 1153057310131617900) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 1812127763) (lf 3383707) (lf 7305793443383040573466) (lf 1812127763)) (node (lf 864788446778294416) (lf 1116978479159509020) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 121510330785989) (lf 9371900862525073948744) (lf 121510330785989) (lf 121510330785989)) (node (lf 2056403) (lf 8781442887394336833544) (lf 2056403) (lf 2056403))) (node (node (lf 6375596059) (lf 878304192388087836) (lf 8781532981377116962864) (lf 6375596059)) (node (lf 4094124059) (lf 1117009265485086804) (lf 4094124059) (lf 4094124059)) (node (lf 68725987057749) (lf 1062947927746248716) (lf 68725987057749) (lf 68725987057749)) (node (lf 141304358985951) (lf 8781343810401557757964) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 1597579) (lf 3326241) (lf 7231916388498450808846) (lf 1597579)) (node (lf 8486285992611741450374) (lf 1144021519816441908) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 106115691421873) (lf 9371909845535072895004) (lf 106115691421873) (lf 106115691421873)) (node (lf 1892455) (lf 990895278289027123) (lf 1892455) (lf 1892455))) (node (node (lf 7379454317793297612932) (lf 3408215) (lf 122058407919676) (lf 7379454317793297612932)) (node (lf 1062952877965025420) (lf 1035945575126450262) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1695939) (lf 6862999537914772619308) (lf 1695939) (lf 1695939)) (node (lf 8523735143) (lf 78074452492296) (lf 8523735143) (lf 8523735143))) (node (node (lf 7895918115861830975622) (lf 98965711314996) (lf 8707854079378573721626) (lf 7895918115861830975622)) (node (lf 103916265447589) (lf 810740301567524904) (lf 103916265447589) (lf 103916265447589)) (node (lf 14430036119) (lf 135798813253640) (lf 14430036119) (lf 14430036119)) (node (lf 16712114389) (lf 9445624753240890982408) (lf 16712114389) (lf 16712114389))) (node (node (lf 8191210140077751713934) (lf 783713205909569566) (lf 8117459208518689669180) (lf 8191210140077751713934)) (node (lf 33539064504365) (lf 1144050654458658936) (lf 33539064504365) (lf 33539064504365)) (node (lf 53332690001951) (lf 1071955127135223822) (lf 53332690001951) (lf 53332690001951)) (node (lf 8658083961) (lf 8191147079233580695564) (lf 8658083961) (lf 8658083961)))) (node (node (node (lf 13221601413) (lf 3178801) (lf 8117459183229922230286) (lf 13221601413)) (node (lf 101716168319113) (lf 954868683447631936) (lf 101716168319113) (lf 101716168319113)) (node (lf 1614019) (lf 7379472335485979164702) (lf 1614019) (lf 1614019)) (node (lf 8121016421) (lf 1071964470836232243) (lf 8121016421) (lf 8121016421))) (node (node (lf 774698310208405636) (lf 3178861) (lf 140750776959046) (lf 774698310208405636)) (node (lf 855780697969049742) (lf 1035953267949748324) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 7449731143) (lf 8265105209906579554348) (lf 7449731143) (lf 7449731143)) (node (lf 7449976913) (lf 107761266884616) (lf 7449976913) (lf 7449976913))) (node (node (lf 87421711769747) (lf 9664815228) (lf 882795692287361060) (lf 87421711769747)) (node (lf 2023609) (lf 954857688666898476) (lf 2023609) (lf 2023609)) (node (lf 16711852233) (lf 846751500763291656) (lf 16711852233) (lf 16711852233)) (node (lf 16712114361) (lf 5682236762817187397644) (lf 16712114361) (lf 16712114361))) (node (node (lf 303139) (lf 900827139132686376) (lf 1153029265336959044) (lf 303139)) (node (lf 95507501207548606221221916) (lf 8264898035527627112476) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 9371954918370892693662) (lf 655411) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 141304358772929) (lf 8117459182130410602508) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 11208302727) (lf 3350935) (lf 103364428267546) (lf 11208302727)) (node (lf 1417261) (lf 954873085252239432) (lf 1417261) (lf 1417261)) (node (lf 1630279) (lf 774711503206318120) (lf 1630279) (lf 1630279)) (node (lf 991273) (lf 129754385449040) (lf 991273) (lf 991273))) (node (node (lf 6420178585566483398790) (lf 3375481) (lf 6493992588950267789338) (lf 6420178585566483398790)) (node (lf 11215908654132681343016) (lf 702645114417414168) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14430150867) (lf 864790092823658548) (lf 14430150867) (lf 14430150867)) (node (lf 663601) (lf 6493992579054663139336) (lf 663601) (lf 663601))) (node (node (lf 4093878285) (lf 1026927927625547800) (lf 1153011673150914596) (lf 4093878285)) (node (lf 4362543145) (lf 954865385248292922) (lf 4362543145) (lf 4362543145)) (node (lf 6241869851) (lf 1153019920025387016) (lf 6241869851) (lf 6241869851)) (node (lf 70926889607261) (lf 107761535320076) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 99517145063587) (lf 954870334929666092) (lf 8191345269503022563398) (lf 99517145063587)) (node (lf 864795044384964764) (lf 7084333436405832597532) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 17248821469) (lf 16577839214) (lf 17248821469) (lf 17248821469)) (node (lf 3547567) (lf 9445732841830971326476) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 9518817198302440767492) (lf 3375385) (lf 693632413309550606) (lf 9518817198302440767492)) (node (lf 6912548903) (lf 900827139937992756) (lf 8781650099156684619868) (lf 6912548903)) (node (lf 17114325151) (lf 9150449837458353291292) (lf 17114325151) (lf 17114325151)) (node (lf 130307497681061) (lf 1112510065246175268) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 84122371432581) (lf 3342667) (lf 107763951239216) (lf 84122371432581)) (node (lf 97318390243469) (lf 1026937272601968724) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535120437257) (lf 9150539916047970631720) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315693613) (lf 5682227753418909384712) (lf 7315693613) (lf 7315693613))) (node (node (lf 945853788618670227) (lf 83572548526104) (lf 8707745992987516633114) (lf 945853788618670227)) (node (lf 417827) (lf 783713206245113886) (lf 417827) (lf 417827)) (node (lf 134705007206597) (lf 9150611991234194735176) (lf 134705007206597) (lf 134705007206597)) (node (lf 1728691) (lf 7305793433487435923464) (lf 1728691) (lf 1728691))) (node (node (lf 52228882915343) (lf 900827138327379996) (lf 8707755012281399296048) (lf 52228882915343)) (node (lf 105016045559963) (lf 1117010364996714582) (lf 105016045559963) (lf 105016045559963)) (node (lf 12839366271999406669852) (lf 1153019920293822476) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 140204578824415) (lf 7231862344203410636812) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 7158066364012550996100) (lf 3309861) (lf 8191147080333092323342) (lf 7158066364012550996100)) (node (lf 3288670245) (lf 900827140340645946) (lf 3288670245) (lf 3288670245)) (node (lf 141300197728441) (lf 9150611967044938924060) (lf 141300197728441) (lf 141300197728441)) (node (lf 7449927719) (lf 891820490371940420) (lf 7449927719) (lf 7449927719))) (node (node (lf 1171595) (lf 3195229) (lf 108864805060676) (lf 1171595)) (node (lf 7449485359) (lf 117660831416406) (lf 7449485359) (lf 7449485359)) (node (lf 1794243) (lf 7084387488397454164012) (lf 1794243) (lf 1794243)) (node (lf 110621361574202983892762670) (lf 6936615357632695353352) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1261038683667218440) (lf 105562781081664) (lf 7231916400593078714404) (lf 1261038683667218440)) (node (lf 1098981675520925874) (lf 954855489643642920) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 14430150857) (lf 806221308240166920) (lf 14430150857) (lf 14430150857)) (node (lf 16443416757) (lf 1152996279988125704) (lf 16443416757) (lf 16443416757))) (node (node (lf 4362330137) (lf 963857191004717086) (lf 8781641074365243818044) (lf 4362330137)) (node (lf 68723570860077) (lf 6346391615862070296604) (lf 68723570860077) (lf 68723570860077)) (node (lf 105784551419033653416149022) (lf 16577151002) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 70927023611969) (lf 7305757406889440149516) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 1006706695) (lf 3424565) (lf 990869989521752078) (lf 1006706695)) (node (lf 792726454291169416) (lf 1008911878976176192) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1613893) (lf 9371720695450234617886) (lf 1613893) (lf 1613893)) (node (lf 843849) (lf 108857020432435) (lf 843849) (lf 843849))) (node (node (lf 1215997190170861574) (lf 3309933) (lf 15972810832) (lf 1215997190170861574)) (node (lf 8781505959783715618958) (lf 125353654714468) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 7449731087) (lf 9150620983040286703660) (lf 7449731087) (lf 7449731087)) (node (lf 909361) (lf 122054918258696) (lf 909361) (lf 909361))) (node (node (lf 6862900449933387776138) (lf 711652313336627224) (lf 8781532974780047196196) (lf 6862900449933387776138)) (node (lf 1564839) (lf 1116987275252531244) (lf 1564839) (lf 1564839)) (node (lf 15101141145) (lf 1112497968739041288) (lf 15101141145) (lf 15101141145)) (node (lf 8523849851) (lf 7231763265011608305676) (lf 8523849851) (lf 8523849851))) (node (node (lf 1017911383462019235) (lf 1026913083346157608) (lf 9445723865418042146884) (lf 1017911383462019235)) (node (lf 106115557187757) (lf 756690507627036700) (lf 106115557187757) (lf 106115557187757)) (node (lf 70925010329693) (lf 14764703795) (lf 70925010329693) (lf 70925010329693)) (node (lf 1157564758855778496) (lf 9445624755439914237964) (lf 1157564758855778496) (lf 1157564758855778496)))) (node (node (node (lf 13355835527) (lf 3522881) (lf 120956614574106) (lf 13355835527)) (node (lf 7315267629) (lf 1008916280780783688) (lf 7315267629) (lf 7315267629)) (node (lf 98531217821732469624815622) (lf 9150368779262130241576) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925227) (lf 140754065293392) (lf 1925227) (lf 1925227))) (node (node (lf 7600842271574514024582) (lf 3473785) (lf 8191093043734633545754) (lf 7600842271574514024582)) (node (lf 106114751783081) (lf 756690508969213980) (lf 106114751783081) (lf 106114751783081)) (node (lf 14430134419) (lf 8412616119798322495546) (lf 14430134419) (lf 14430134419)) (node (lf 1007667) (lf 738665111048454152) (lf 1007667) (lf 1007667))) (node (node (lf 103914386186381) (lf 1116999920173121560) (lf 9445723847825856102436) (lf 103914386186381)) (node (lf 8120639513) (lf 900825488254632000) (lf 8120639513) (lf 8120639513)) (node (lf 14967087323) (lf 1112467182681440268) (lf 14967087323) (lf 14967087323)) (node (lf 68726792364093) (lf 122055186694156) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 125906229436579) (lf 1116987274916986924) (lf 8781650087062056714310) (lf 125906229436579)) (node (lf 8523358271) (lf 9150368772665060474908) (lf 8523358271) (lf 8523358271)) (node (lf 106993846205060452603936802) (lf 882803943590625306) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3211529) (lf 84671925010446) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1335429) (lf 3195163) (lf 7231862345302922264590) (lf 1335429)) (node (lf 11745435815) (lf 1008913530995081268) (lf 9445804943405474496604) (lf 11745435815)) (node (lf 8657575999) (lf 8412616103305648078876) (lf 8657575999) (lf 8657575999)) (node (lf 130307497435301) (lf 846773490995847216) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 110512261111941) (lf 3260753) (lf 122057602613296) (lf 110512261111941)) (node (lf 130304007577741) (lf 1117009268907638868) (lf 130304007577741) (lf 130304007577741)) (node (lf 110514274869385) (lf 9150611973642008690728) (lf 110514274869385) (lf 110514274869385)) (node (lf 130307900350637) (lf 7231754255613330292744) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 10268893331) (lf 86871083409438) (lf 8707755000186771390490) (lf 10268893331)) (node (lf 1466531) (lf 900806796556959774) (lf 1466531) (lf 1466531)) (node (lf 52232641372183) (lf 1144024264971616328) (lf 52232641372183) (lf 52232641372183)) (node (lf 8121131093) (lf 8707745983091911983112) (lf 8121131093) (lf 8121131093))) (node (node (lf 122606218076303) (lf 1026906486276390940) (lf 1071953475720052784) (lf 122606218076303)) (node (lf 9224227824150620029082) (lf 1117015862554853472) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123709890928797) (lf 738668407637180430) (lf 123709890928797) (lf 123709890928797)) (node (lf 9445881521099733975230) (lf 8191093036038052151308) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 4630585349) (lf 3162411) (lf 7305793436785970806798) (lf 4630585349)) (node (lf 3288670217) (lf 1008913531397734458) (lf 3288670217) (lf 3288670217)) (node (lf 9445602264933595545776) (lf 9372062967922403770396) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 127008828350631) (lf 107760126132292) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 147337511018500) (lf 3162463) (lf 129755526299716) (lf 147337511018500)) (node (lf 91277957943850287122137102) (lf 1026943873429831776) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1925259) (lf 9150449846254446313516) (lf 1925259) (lf 1925259)) (node (lf 1144045712696983758) (lf 8117206978352254140424) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1269787) (lf 116561319952468) (lf 8191147092427720228900) (lf 1269787)) (node (lf 516147) (lf 1035920282936459304) (lf 516147) (lf 516147)) (node (lf 16711950551) (lf 9127223304) (lf 16711950551) (lf 16711950551)) (node (lf 974951) (lf 9445723832432693313544) (lf 974951) (lf 974951))) (node (node (lf 6509797401) (lf 1116979578335592478) (lf 8191246189211708604484) (lf 6509797401)) (node (lf 68723839311925) (lf 9371657643955939688476) (lf 68723839311925) (lf 68723839311925)) (node (lf 123710025195679) (lf 12013928496) (lf 123710025195679) (lf 123710025195679)) (node (lf 8658067553) (lf 7305793435686459179020) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1543626759) (lf 3408183) (lf 8781641049076476379150) (lf 1543626759)) (node (lf 3959808045) (lf 1035935129564659776) (lf 3959808045) (lf 3959808045)) (node (lf 11953940559313576148996) (lf 8264979101420431556638) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 6912811049) (lf 1071965570347876403) (lf 6912811049) (lf 6912811049))) (node (node (lf 9961593105864873598982) (lf 3309935) (lf 130856648556636) (lf 9961593105864873598982)) (node (lf 3288719405) (lf 1117019164512288870) (lf 3288719405) (lf 3288719405)) (node (lf 16040845519) (lf 9371846805035894243374) (lf 16040845519) (lf 16040845519)) (node (lf 1056877) (lf 6051225685288554807304) (lf 1056877) (lf 1056877))) (node (node (lf 8043618172539877081226) (lf 878307490654584856) (lf 8191246171619522560036) (lf 8043618172539877081226)) (node (lf 2023591) (lf 900815592649981998) (lf 2023591) (lf 2023591)) (node (lf 1008923978503880856) (lf 990890333439754248) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 8523833403) (lf 8190993956846249820172) (lf 8523833403) (lf 8523833403))) (node (node (lf 55528894308389) (lf 1116999921246863400) (lf 8781713136357328388164) (lf 55528894308389)) (node (lf 106115557138605) (lf 7084324429206577840156) (lf 106115557138605) (lf 106115557138605)) (node (lf 8657838175) (lf 14899634270) (lf 8657838175) (lf 8657838175)) (node (lf 3162371) (lf 1071933684510752780) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1122313) (lf 3227973) (lf 140747824168986) (lf 1122313)) (node (lf 4094009357) (lf 1035937878545055816) (lf 4094009357) (lf 4094009357)) (node (lf 7896134315035445444742) (lf 7379535391378320605224) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 909419) (lf 1153042459476590643) (lf 909419) (lf 909419))) (node (node (lf 97316510998665) (lf 3219847) (lf 792718202181648410) (lf 97316510998665)) (node (lf 97318390276241) (lf 837755302262030364) (lf 97318390276241) (lf 97318390276241)) (node (lf 51132995625029) (lf 1116994970491748410) (lf 51132995625029) (lf 51132995625029)) (node (lf 2007267) (lf 8781388844198808289288) (lf 2007267) (lf 2007267))) (node (node (lf 103364630364300) (lf 756690508633669660) (lf 8781713118765142343716) (lf 103364630364300)) (node (lf 16711622837) (lf 1144019868133081152) (lf 16711622837) (lf 16711622837)) (node (lf 14967070931) (lf 846775145632071692) (lf 14967070931) (lf 14967070931)) (node (lf 114852675792889672121417788) (lf 6051225687487578062860) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 125905424130181) (lf 900827139535339566) (lf 9445804931310846591046) (lf 125905424130181)) (node (lf 4228243487) (lf 7084360458003596869660) (lf 4228243487) (lf 4228243487)) (node (lf 15504007331) (lf 135800021450778) (lf 15504007331) (lf 15504007331)) (node (lf 3178765) (lf 107761669537806) (lf 3178765) (lf 3178765)))))) (node (node (node (node (node (lf 548869) (lf 3326221) (lf 129751902421006) (lf 548869)) (node (lf 8412526040113757855906) (lf 1116999921649516590) (lf 1062971565098647632) (lf 8412526040113757855906)) (node (lf 12953575583) (lf 7379535384781250838556) (lf 12953575583) (lf 12953575583)) (node (lf 7315693637) (lf 1112485875990003748) (lf 7315693637) (lf 7315693637))) (node (node (lf 79791760605869319544422404) (lf 3211591) (lf 11006509092) (lf 79791760605869319544422404)) (node (lf 33538393350157) (lf 1144024265844047944) (lf 33538393350157) (lf 33538393350157)) (node (lf 44535120453701) (lf 7379562412976084877352) (lf 44535120453701) (lf 44535120453701)) (node (lf 16846266603) (lf 1153057309192093790) (lf 16846266603) (lf 16846266603))) (node (node (lf 96766755192968) (lf 3506557) (lf 8707709964190497603610) (lf 96766755192968)) (node (lf 797232803100295312) (lf 1008892088102420508) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1531287651155091524) (lf 9372062987713613070400) (lf 1531287651155091524) (lf 1531287651155091524)) (node (lf 2023635) (lf 8117360100739585015816) (lf 2023635) (lf 2023635))) (node (node (lf 120958896808076) (lf 810733704162213916) (lf 8117450194722365145136) (lf 120958896808076)) (node (lf 16711622825) (lf 109960827469896) (lf 16711622825) (lf 16711622825)) (node (lf 9224371956933029675162) (lf 990890333708189708) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 115457138711704186634747966) (lf 8117261023746805940236) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 1597575) (lf 3178785) (lf 8707601871202370748430) (lf 1597575)) (node (lf 11745419399) (lf 1116999922052169780) (lf 11745419399) (lf 11745419399)) (node (lf 4362543153) (lf 9150539909450900865052) (lf 4362543153) (lf 4362543153)) (node (lf 1099004218327990436) (lf 990888681219186736) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 6198790635083801870468) (lf 3424597) (lf 108864268189756) (lf 6198790635083801870468)) (node (lf 846773498580074636) (lf 1008923977362178134) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 876623) (lf 1144006672785571880) (lf 876623) (lf 876623)) (node (lf 15906668716) (lf 8707493781512778776584) (lf 15906668716) (lf 15906668716))) (node (node (lf 10671546503) (lf 95667176431662) (lf 1071941381092147226) (lf 10671546503)) (node (lf 11363716799950966136882) (lf 1144001176435408926) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14430134423) (lf 9150621013826612281444) (lf 14430134423) (lf 14430134423)) (node (lf 7852564565) (lf 8191246156226359771144) (lf 7852564565) (lf 7852564565))) (node (node (lf 999903581552459926) (lf 1144021518205829148) (lf 8781713125362212110384) (lf 999903581552459926)) (node (lf 35738222026797) (lf 1117019161089736806) (lf 35738222026797) (lf 35738222026797)) (node (lf 123160135106716) (lf 98415820800014) (lf 123160135106716) (lf 123160135106716)) (node (lf 8658083965) (lf 7305703363693911605260) (lf 8658083965) (lf 8658083965)))) (node (node (node (lf 11074084997) (lf 3326251) (lf 8781532962685419290638) (lf 11074084997)) (node (lf 97318121824393) (lf 107214866972730) (lf 97318121824393) (lf 97318121824393)) (node (lf 565315) (lf 9150341752166807830558) (lf 565315) (lf 565315)) (node (lf 1108016365720617126) (lf 999906881429028932) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 95118293049477) (lf 3514795) (lf 122059079008326) (lf 95118293049477)) (node (lf 131403519221903) (lf 123158389555296) (lf 131403519221903) (lf 131403519221903)) (node (lf 7449747535) (lf 8265096202707324796972) (lf 7449747535) (lf 7449747535)) (node (lf 9372022478413690945710) (lf 90169080578056) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10404369013426501156891) (lf 126456924602470) (lf 8707709969688055742500) (lf 10404369013426501156891)) (node (lf 1564857) (lf 837764098355052588) (lf 1564857) (lf 1564857)) (node (lf 15101239497) (lf 738665109102297096) (lf 15101239497) (lf 15101239497)) (node (lf 2023639) (lf 9445795890026731372552) (lf 2023639) (lf 2023639))) (node (node (lf 10625756967207314882584) (lf 878300894658461736) (lf 999906875724660804) (lf 10625756967207314882584)) (node (lf 68723570810925) (lf 7084306414808068325404) (lf 68723570810925) (lf 68723570810925)) (node (lf 8265145767599913156766) (lf 13154803780) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 8657838145) (lf 8781532961585907662860) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 79187223900077411688054791) (lf 3440955) (lf 9445804900524521013262) (lf 79187223900077411688054791)) (node (lf 1342130966965370924) (lf 1144019867797536832) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1026930679425286276) (lf 6862963506918730334248) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8120999977) (lf 122052099571763) (lf 8120999977) (lf 8120999977))) (node (node (lf 113811198713999) (lf 3506547) (lf 130857722298476) (lf 113811198713999)) (node (lf 3288703017) (lf 1144050654123114616) (lf 3288703017) (lf 3288703017)) (node (lf 1513262256791076936) (lf 837768495059386420) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 7315529777) (lf 8191047997842755108872) (lf 7315529777) (lf 7315529777))) (node (node (lf 33537051025421) (lf 1008889888743620632) (lf 999889283538616356) (lf 33537051025421)) (node (lf 3825639465) (lf 98965711192116) (lf 3825639465) (lf 3825639465)) (node (lf 6376104027) (lf 1071955126732570632) (lf 6376104027) (lf 6376104027)) (node (lf 16846250171) (lf 90169349013516) (lf 16846250171) (lf 16846250171))) (node (node (lf 88255274414891845003001860) (lf 878304193461829676) (lf 1062958370958999622) (lf 88255274414891845003001860)) (node (lf 864795044787683484) (lf 9150359765465805717532) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 15101321437) (lf 15972810803) (lf 15101321437) (lf 15101321437)) (node (lf 3416479) (lf 9445723834631716569100) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 286739) (lf 3260687) (lf 6493947546356924235790) (lf 286739)) (node (lf 8412526040113757855876) (lf 864790093830291508) (lf 1153051255569743952) (lf 8412526040113757855876)) (node (lf 17114325179) (lf 837755300919853084) (lf 17114325179) (lf 17114325179)) (node (lf 6778560549) (lf 98417297195044) (lf 6778560549) (lf 6778560549))) (node (node (lf 110510650499207) (lf 3162443) (lf 130852890460196) (lf 110510650499207)) (node (lf 59926403915789) (lf 963886881576763476) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535120453641) (lf 900812292772921384) (lf 44535120453641) (lf 44535120453641)) (node (lf 1941613) (lf 1153052355081388083) (lf 1941613) (lf 1941613))) (node (node (lf 5570256915) (lf 3408255) (lf 882790194729222170) (lf 5570256915)) (node (lf 1466419) (lf 85771571658780) (lf 1466419) (lf 1466419)) (node (lf 14832804037) (lf 9371909869724328706120) (lf 14832804037) (lf 14832804037)) (node (lf 2056371) (lf 7231970428395444469768) (lf 2056371) (lf 2056371))) (node (node (lf 2080563215) (lf 864776899690758172) (lf 891809488611885104) (lf 2080563215)) (node (lf 4228341787) (lf 116557897236564) (lf 4228341787) (lf 4228341787)) (node (lf 53332555767837) (lf 1112518859728715788) (lf 53332555767837) (lf 53332555767837)) (node (lf 141304358985919) (lf 9445426597056309575692) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 1335443) (lf 3178789) (lf 7305703364793423233038) (lf 1335443)) (node (lf 1384489) (lf 864793392365174842) (lf 1384489) (lf 1384489)) (node (lf 141300197744829) (lf 9150593952646429409308) (lf 141300197744829) (lf 141300197744829)) (node (lf 7449927779) (lf 999902483382517820) (lf 7449927779) (lf 7449927779))) (node (node (lf 7379454317793767399558) (lf 3424599) (lf 129754989428796) (lf 7379454317793767399558)) (node (lf 1062952877763625100) (lf 1117010364661170262) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1794255) (lf 7084360466799689891884) (lf 1794255) (lf 1794255)) (node (lf 7449927727) (lf 5682236760618164142088) (lf 7449927727) (lf 7449927727))) (node (node (lf 1253401) (lf 107214464483380) (lf 8707863086577828479002) (lf 1253401)) (node (lf 134702859460773) (lf 837761899331797032) (lf 134702859460773) (lf 134702859460773)) (node (lf 122609976631495) (lf 135802974158899) (lf 122609976631495) (lf 122609976631495)) (node (lf 16712114357) (lf 990866690986868744) (lf 16712114357) (lf 16712114357))) (node (node (lf 2080612377) (lf 837756401438113822) (lf 8707755018878469062716) (lf 2080612377)) (node (lf 33539064504349) (lf 139647641436284) (lf 33539064504349) (lf 33539064504349)) (node (lf 69825498701855) (lf 1112519959374577678) (lf 69825498701855) (lf 69825498701855)) (node (lf 70927023808577) (lf 8707655913298387664908) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 13221798021) (lf 3309873) (lf 8191246159524894654478) (lf 13221798021)) (node (lf 101716705222793) (lf 954870336271843392) (lf 101716705222793) (lf 101716705222793)) (node (lf 1630403) (lf 7895981169550786134046) (lf 1630403) (lf 1630403)) (node (lf 6913040457) (lf 1071964475467087940) (lf 6913040457) (lf 6913040457))) (node (node (lf 774704907479523466) (lf 3195245) (lf 14764703824) (lf 774704907479523466)) (node (lf 1071961176731410598) (lf 1035953271707844708) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 5302181903) (lf 9371909854331165917228) (lf 5302181903) (lf 5302181903)) (node (lf 7449976881) (lf 108860778528776) (lf 7449976881) (lf 7449976881))) (node (node (lf 102815008792731) (lf 13087408252) (lf 8117450188125295378468) (lf 102815008792731)) (node (lf 1564851) (lf 963864887921655852) (lf 1564851) (lf 1564851)) (node (lf 14295834777) (lf 846775145363636232) (lf 14295834777) (lf 14295834777)) (node (lf 17249018041) (lf 6051171644292049518604) (lf 17249018041) (lf 17249018041))) (node (node (lf 811043) (lf 954870334661230632) (lf 8191345268403510935620) (lf 811043)) (node (lf 95509714830349899919622172) (lf 8412471988117571960860) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 9371950412022486253726) (lf 1466448) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 141303956119745) (lf 8191246158425383026700) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 13355786375) (lf 3375425) (lf 107762474844186) (lf 13355786375)) (node (lf 3288703013) (lf 963880280748900424) (lf 3288703013) (lf 3288703013)) (node (lf 56630687899719) (lf 9371720700947792756776) (lf 56630687899719) (lf 56630687899719)) (node (lf 598057) (lf 135805524607056) (lf 598057) (lf 598057))) (node (node (lf 7600770206283894702214) (lf 3408249) (lf 7231862351899992031258) (lf 7600770206283894702214)) (node (lf 97318524526761) (lf 810731505474502680) (lf 97318524526761) (lf 97318524526761)) (node (lf 14698586323) (lf 9371810779537410097204) (lf 14698586323) (lf 14698586323)) (node (lf 1007733) (lf 6936714436824497684488) (lf 1007733) (lf 1007733))) (node (node (lf 6241361933) (lf 1035911486507892760) (lf 8191345250811324891172) (lf 6241361933)) (node (lf 4362543129) (lf 1008908580776837178) (lf 4362543129) (lf 4362543129)) (node (lf 6376087635) (lf 639588116323221516) (lf 6376087635) (lf 6376087635)) (node (lf 70926889492573) (lf 108861046964236) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 125905424130211) (lf 1008913530458210348) (lf 8707854103567829532742) (lf 125905424130211)) (node (lf 4362592315) (lf 7379481341585722294300) (lf 4362592315) (lf 4362592315)) (node (lf 140752589668572) (lf 738675004706947098) (lf 140752589668572) (lf 140752589668572)) (node (lf 3383707) (lf 8781713105571002810380) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1106053) (lf 3408153) (lf 8707556835206096961550) (lf 1106053)) (node (lf 6912598055) (lf 954870335466537012) (lf 9445732885811436437596) (lf 6912598055)) (node (lf 9371810785588751483038) (lf 864776898684125212) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 125909316706469) (lf 999889285216452644) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 110510650499205) (lf 3178833) (lf 108863462883376) (lf 110510650499205)) (node (lf 130304007577765) (lf 1026937276360065108) (lf 130304007577765) (lf 130304007577765)) (node (lf 4899512329) (lf 954855488301465640) (lf 4899512329) (lf 4899512329)) (node (lf 8389500973) (lf 6051162634893771505672) (lf 8389500973) (lf 8389500973))) (node (node (lf 2080579607) (lf 107212585435160) (lf 9445615755937240875034) (lf 2080579607)) (node (lf 417811) (lf 810734804009386014) (lf 417811) (lf 417811)) (node (lf 1098999269653364932) (lf 9371972920119112007752) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9224480056518695862450) (lf 882780299124572168) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 52231030431771) (lf 954870333855924252) (lf 8781541988576371720240) (lf 52231030431771)) (node (lf 138001394393243) (lf 1144031962760986710) (lf 138001394393243) (lf 138001394393243)) (node (lf 12839492374438441861148) (lf 1153057303689166860) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 140203773386943) (lf 7305649320498383061004) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1089541) (lf 3326245) (lf 8781442890692871716878) (lf 1089541)) (node (lf 31338833158153) (lf 954870335869190202) (lf 31338833158153) (lf 31338833158153)) (node (lf 141300197728433) (lf 9150620974244193681436) (lf 141300197728433) (lf 141300197728433)) (node (lf 6912794663) (lf 1112497972765573188) (lf 6912794663) (lf 6912794663))) (node (node (lf 1269899) (lf 3277149) (lf 13153992772) (lf 1269899)) (node (lf 61026184060943) (lf 1144031962425442390) (lf 61026184060943) (lf 61026184060943)) (node (lf 1925315) (lf 9150422824656682041388) (lf 1925315) (lf 1925315)) (node (lf 140203773485287) (lf 7231763262812585050120) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 10268893321) (lf 107215269789760) (lf 7305703376888051138596) (lf 10268893321)) (node (lf 1098979476296319140) (lf 963862688898400296) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 16711868629) (lf 1112466082901360648) (lf 16711868629) (lf 16711868629)) (node (lf 1117027413064843444) (lf 8191345235418162102280) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 6509813785) (lf 1008893187278503966) (lf 8707863105269526151228) (lf 6509813785)) (node (lf 68723570860061) (lf 6862900449926877265948) (lf 68723570860061) (lf 68723570860061)) (node (lf 105785658228184424664186910) (lf 11006271524) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (node (lf 8658067577) (lf 8117414146134136815628) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1543577607) (lf 3506485) (lf 999877188910710798) (lf 1543577607)) (node (lf 828755251310133384) (lf 1008913531800387648) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 55531042054213) (lf 8264925058224903012382) (lf 55531042054213) (lf 55531042054213)) (node (lf 843817) (lf 108863664291910) (lf 843817) (lf 843817))) (node (node (lf 1216014782356905990) (lf 3342701) (lf 17180917840) (lf 1216014782356905990)) (node (lf 1071961176664227982) (lf 125357412810852) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14966972615) (lf 1116987273910353964) (lf 14966972615) (lf 14966972615)) (node (lf 8657952849) (lf 129751499767816) (lf 8657952849) (lf 8657952849))) (node (node (lf 8043492070650799079562) (lf 878294296514854936) (lf 9445615761434799013924) (lf 8043492070650799079562)) (node (lf 1564823) (lf 94567664681004) (lf 1564823) (lf 1564823)) (node (lf 16711950489) (lf 74772159815688) (lf 16711950489) (lf 16711950489)) (node (lf 8389615723) (lf 7305550241306580729868) (lf 8389615723) (lf 8389615723))) (node (node (lf 1351717) (lf 1026927928699289640) (lf 8707863109667572662340) (lf 1351717)) (node (lf 106115557187741) (lf 9371702679952213475356) (lf 106115557187741) (lf 106115557187741)) (node (lf 6510338141) (lf 14765416540) (lf 6510338141) (lf 6510338141)) (node (lf 141304291655872) (lf 990868890010124300) (lf 141304291655872) (lf 141304291655872)))) (node (node (node (lf 13355901063) (lf 3547567) (lf 122056126218266) (lf 13355901063)) (node (lf 4094009381) (lf 1026930675532202056) (lf 4094009381) (lf 4094009381)) (node (lf 98531217821735768159698950) (lf 783718702461075496) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449976939) (lf 999920069864292403) (lf 7449976939) (lf 7449976939))) (node (node (lf 79724190736521) (lf 3506553) (lf 9445471640749164757018) (lf 79724190736521)) (node (lf 97318524493969) (lf 774704907478728732) (lf 97318524493969) (lf 97318524493969)) (node (lf 14698569875) (lf 9371846811632964010042) (lf 14698569875) (lf 14698569875)) (node (lf 111830139851395718072385586) (lf 8117306057544056471560) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 121506572230797) (lf 83572212858904) (lf 8707863092075386617892) (lf 121506572230797)) (node (lf 12953526453) (lf 1026926277821235264) (lf 12953526453) (lf 12953526453)) (node (lf 14832853203) (lf 12013633548) (lf 14832853203) (lf 14832853203)) (node (lf 114852675792889672658419804) (lf 129751768203276) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 99517413531813) (lf 1116999921515298860) (lf 9445732873716808532038) (lf 99517413531813)) (node (lf 4228341807) (lf 783712105391308828) (lf 4228341807) (lf 4228341807)) (node (lf 15504023779) (lf 891797393312735258) (lf 15504023779) (lf 15504023779)) (node (lf 3227913) (lf 90169483231246) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1597573) (lf 3244315) (lf 7305649321597894688782) (lf 1597573)) (node (lf 11342766215) (lf 1026919680415924276) (lf 8781713150650979549278) (lf 11342766215)) (node (lf 4362575929) (lf 8486403079600620503068) (lf 4362575929) (lf 4362575929)) (node (lf 134705543946405) (lf 1112496871911751728) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 92919001391241) (lf 3293521) (lf 129754184122416) (lf 92919001391241)) (node (lf 103915460010125) (lf 116557561692244) (lf 103915460010125) (lf 103915460010125)) (node (lf 13490512009) (lf 9150620980841263448104) (lf 13490512009) (lf 13490512009)) (node (lf 15906717924) (lf 7305541231908302716936) (lf 15906717924) (lf 15906717924))) (node (node (lf 10671562903) (lf 107212988088350) (lf 9445624763136495632410) (lf 10671562903)) (node (lf 1466515) (lf 963857191340261406) (lf 1466515) (lf 1466515)) (node (lf 12618104422856248672278) (lf 9150621005030519259220) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8121131061) (lf 8781532959386884407304) (lf 8121131061) (lf 8121131061))) (node (node (lf 122606218043535) (lf 1026927927893983260) (lf 8191345257408394657840) (lf 122606218043535)) (node (lf 1126003273486450842) (lf 123154967003232) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 123160135155924) (lf 792711603165724686) (lf 123160135155924) (lf 123160135155924)) (node (lf 9445881518900173848766) (lf 8707601870102859120652) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 2483134469) (lf 3195179) (lf 882783597659455502) (lf 2483134469)) (node (lf 3825541129) (lf 1026922978950807610) (lf 3825541129) (lf 3825541129)) (node (lf 1153027620231151800) (lf 1144000075715805212) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 131407143297191) (lf 135802840023108) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 147337511141389) (lf 3211615) (lf 130855037943876) (lf 147337511141389)) (node (lf 97318524477583) (lf 1035951072684589152) (lf 97318524477583) (lf 97318524477583)) (node (lf 1053962173398139018) (lf 864785694777147436) (lf 1053962173398139018) (lf 1053962173398139018)) (node (lf 1144045712696983726) (lf 8707502788712033533960) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 32437673631771) (lf 123154967126112) (lf 8707655926492527198244) (lf 32437673631771)) (node (lf 417831) (lf 1116985076229275688) (lf 417831) (lf 417831)) (node (lf 15101255833) (lf 12013600776) (lf 15101255833) (lf 15101255833)) (node (lf 974935) (lf 8707863076682223829000) (lf 974935) (lf 974935))) (node (node (lf 6510092317) (lf 1116999920575774750) (lf 8707755023276515573828) (lf 6510092317)) (node (lf 35738221912093) (lf 6346436651858344083484) (lf 35738221912093) (lf 35738221912093)) (node (lf 140202833862815) (lf 16577331248) (lf 140202833862815) (lf 140202833862815)) (node (lf 8658067521) (lf 882782498147827724) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 2617368583) (lf 3424567) (lf 8707863079980758712334) (lf 2617368583)) (node (lf 7181033517) (lf 1116998270033264704) (lf 7181033517) (lf 7181033517)) (node (lf 11953940565910645915652) (lf 9371846796239801221150) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 991333) (lf 1112519963132674118) (lf 991333) (lf 991333))) (node (node (lf 87420906365063) (lf 3482023) (lf 140752253354076) (lf 87420906365063)) (node (lf 35737416622121) (lf 126456924438630) (lf 35737416622121) (lf 35737416622121)) (node (lf 14966972559) (lf 9150539919346505515054) (lf 14966972559) (lf 14966972559)) (node (lf 893009) (lf 6493947543058389352456) (lf 893009) (lf 893009))) (node (node (lf 1286173) (lf 900803497686532120) (lf 8707755005684329529380) (lf 1286173)) (node (lf 2023575) (lf 837768496401563700) (lf 2023575) (lf 2023575)) (node (lf 1117010369560772760) (lf 999873890375589896) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 8255266875) (lf 8707502790911056789516) (lf 8255266875) (lf 8255266875))) (node (node (lf 55528894341157) (lf 92368305881128) (lf 9445795923012080205892) (lf 55528894341157)) (node (lf 106115557138589) (lf 7379472334386467536924) (lf 106115557138589) (lf 106115557138589)) (node (lf 70925010313297) (lf 16577708126) (lf 70925010313297) (lf 70925010313297)) (node (lf 3195139) (lf 1152998479011381260) (lf 3195139) (lf 3195139)))) (node (node (node (lf 40133852209159) (lf 3260741) (lf 96768029491236) (lf 40133852209159)) (node (lf 7315365933) (lf 1117002668079775816) (lf 7315365933) (lf 7315365933)) (node (lf 8486430125394151096454) (lf 7822257249148155150376) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 876643) (lf 1153057309057876060) (lf 876643) (lf 876643))) (node (node (lf 792713258540826760) (lf 3375485) (lf 8117360110635189665818) (lf 792713258540826760)) (node (lf 106114751766673) (lf 864776900026302492) (lf 106114751766673) (lf 106114751766673)) (node (lf 64327672045637) (lf 8412616123096857378880) (lf 64327672045637) (lf 64327672045637)) (node (lf 2007251) (lf 9445471630853560107016) (lf 2007251) (lf 2007251))) (node (node (lf 120956816408716) (lf 878294296783290396) (lf 9445795905419894161444) (lf 120956816408716)) (node (lf 12953526441) (lf 1008916277358231624) (lf 12953526441) (lf 12953526441)) (node (lf 16846151899) (lf 891811141905858572) (lf 16846151899) (lf 16846151899)) (node (lf 114852565098911132447113276) (lf 6493947545257412608012) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 125906229502117) (lf 963865987097739310) (lf 999920069864292432) (lf 125906229502117)) (node (lf 8523341871) (lf 7379508363183486566428) (lf 8523341871) (lf 8523341871)) (node (lf 15772442787) (lf 990876586591281178) (lf 15772442787) (lf 15772442787)) (node (lf 3195149) (lf 108861181181966) (lf 3195149) (lf 3195149)))))))
set_option maxRecDepth 524288 in
private def p37887 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd1c1a2873f255a04640e08a910e5227fc38589db14764abc55b49db8e521cfc4ed49ff816e0e8451d89db87de1ed2470c7ef11c21bda4ddc8ab246d2596952881492b30b4c42d854d0aa60e241c189d306ce2594956834706ce256408c83110e7e02dc2748729026a205440b87ef0fce22ac42988a5246e0c9c28183a3074a17543158a3a92cb1cfc5268a5512b613a43948119026a205440b87ef0fce22ac45292370baa140a42dc3890706274c42d8549255a19bc4b249b58bee19124b2ca49038229ca42dc2d3004200641c480ad13a6216c4b249b390e225be481885292cb02d405992bc92c70d2c1a380b7016a068a42dc019005a119442d495f8eca1e724acc34b068e02dc05a81b5034626ca42dc51909660084016847d259e4b1449c47b586ce0c4411d823124a60ca216bc7ef10b60d0a169c74113a612cc016802100320b4c3a8838905ae152429e855308ca259423e8a6f015a4b3a16bc74105a61d441c4838305ae15043da42d78e820b4c3a882d707120e0c4e98021003202b44ac853714a21f1c55249598e821d441c4834b068e02dc05a802d00321574232895f12ce29cc08b80811d9a25644db495f8e821d441c4855d003200b423287410ea20e241c1834b068e02dc05a87c712b6292408b808112be26c24acc9590359257e0d68ecd12b314a496642d393a61cac39782d31432287c2a0866914250b4e015872f00321cac105872d13a612ec01089590a8214f42a280ad0b3e0b4c4af8a950cd229aa4afc95f03ba25ac56a8a770b1a0204769495f92c625ac334895e92c74224763858d01022a0a4acc9d3156625643de8aa492b31cac55481dd00561cbc00c820b0042155c2a98965015a29bc0408ec685af0e0c1c482d70a6e15243daca5112ca070455242d78f6a0e241c182d712c62a34526853d03822a423dac37d07120e0c4ac8a0f143214f40e08a1a85af00641c4838313a6008416b8a7b0f6a150429e80ad1a82020452487c714e51ed61a58347016e02d452881b5034626d216bc38306920d1c4e980b50f6a25bc5288a3913b6084c4ff82d70d7626ea4b7c9d3070615044b7866f149125be00c802107121504056853d13a61ed453d834b06920d1c3a084b3016e02d40168aab0e16191446581ad038229cc95c89b68f6b1ed41c4834b068e02dc05a8a33035a25ba555c53d14f62aac0e08ab78f662b22555c347068a006401083890a8202b429e837d0e9a1d044e9802b0f3a148c38b85f704161f1c1694a7b87120e0c4ad89650a7a1f1c4b347b5842a4b2c4ed87b514730d1c1a280b714720e843b289bb956e1eac559496f804200644b78aab137615040568a7b2573020495c4a3380320e240168021146625bc55585410a5202b42328a7b259f020476692cd89123b3a519c2152596276c3da834b068e0d1425d84b3016e02d451c83a10eca068c2e747b5868e0d1405b85410a7a19745398a330f6a0e843b28a86a5970e0c52885410cba29224edc72906220d8c1f783a50686216c3f78851064d274e4ed802100324b2c4e985570aa6248405692c4a5971ef44ef52c9a5861e72963c70f06c14b1605a80b302014b0e25d84b3016e02d4016802b004200642e3928903454b060808948a57f1ccc19b52bd8202245295dc0b7016605fa95cc0b7016a3ab476a81951d890b4e00c802d08ce259c5488abb143629cc22b81dd05a54ade2438d52825b04b41b052b582de3d92959c16102ca3dca958c46f219520663f58818a55f0c6c3a187650e2d0cce18c8332866f0c6419b52ad92ce25dc3e0895aa55709e413d8faea55344fc1408f90a54f02d40598104a54b243445542d381023bc2168c2d106aa0b4a951c1d104594a862bd815686630c641984c7986e20dac63c529f8e16188a315c31b073118963a282250bfa190a222c6250dfa18aa220c445068e110294ec34706aa095a94dc7310c414a661c28258a52f10e42188360919714a423e47e58fca232a94ac0b30546012c066529391a221f6475887ca5230134233528f857a0d0c42588f310bd11fe227847ea51b02cc02680cca5170a54066425b8442191a12ac2550692096a944c11f023a171c25d8034a50f02d40785285845217dc3215283816a03bc07880ab015204a42088385246549862489260a50323ec41e527f82be169293ec4470c0e00f422e47e3817a20043f1887d08b949ee401927991b622da93bc4470c22117293ac4470c22010c22e52738c1208ec0f25271807608ec04248458fca2112937c683097d49b6021844708ba07a4935c881106b230c41a52698afa1c5a41fc8fd107d499e922882ea47f48fc41f52658b0212fa91ec03f247a02f2931c0430466122c930c05b0109497e33e82b504c9497602182350c1e079292dc38504a549661c08442a4af147c37b88ad11c7240c471488591f6221292ac83111fa1fd2929c34310a2243442d5251849602aa927c83d11f61ff2926c06101b1492e06c9249894e0992923c7fd248b23ec404524391f6206a920c81d247f23f4405523d83ca48ee400883391d620ca91cc58d0e461dea91bc4e90a3d48d626e86c4a4671d141108360873b103c3b2839ca463138407a41fd83de07f401a522f8e861aec1148648a45b192c3318c9ea45708843215229818a061a913c077090548961b283a508552ec61b2836f1761) (ReplayFast.packedGroup 6 0x23de4d98326902f205c52a89b712cd205e40b895512b5205e0e08816915722ac05b80b3016a041449f88f71216254448a81b714e6258c203843b03460f841eb835b124a24c4166825d124d25464a8890b11ee22ac05984bb016e28e429c8a0e947312ec25992c3081217124a8c0b7016a069454d490b816a02cc08288ab097624642d1895091ef22ac05a80b3020a24fc25d80b7096624d43e08a3b1472070485187d5034a24542a285c4915702cc05a88ab154a2a3454888f71216179c05980b5020a4aec48c490b816602d40d78105122923de47b84bb151a2a44259890b153e110c204853f0b9d2a7e48590a306fe06a2546c8f714e5242e45580b3016a242c5524951816e02cc54f8f7f121b05bc87f490b8f9e1f343d188f7016e02cc05a810514e625444a48a8d15221cec20087550e3617a43c4890b121e243448188ff10ca2abc0c187eb123224c41db8393862604fc1c94aaf87461dec3bc8697124a0f841ea891912620594555c313072523de05b80b5034a17ac05a88ab016623dc552c105126929be1a58347034523de05b80b514dd22ae05980b5154a428c3d588f7115604144a848f791ee29ca552c8f7016e02d453985eb03492a7e0b081651f552a1e486890a91ef2a1c20c80b7016602d40c4810511ed2a1e2f38a8715372a44539c0b3016a29ca548c0b7016a2a34880818b20692a3605b80b5031a064c8074a87816e02cc05a88ab034a17a408290a30f562542541c573032a051253fc357088529ee52f80bc90f723f443d4a73820a2472537c40708860d2c0d14a6b8ffa02ea533d2430ff9298e05d845b14bf201c436888294a32224475880c949b22f447d88969493133c03080bf1487491c06b487590ea21dc4844a3b816e00b40158019004212cc05a8a39034a170c20a81a3251224fc0e08914947324740dc893e90ab23cc42a4863921a218a4aac1b912a926de0da81c1136d28ce10e82cd068e094a512c411059923de0bf891911ee24724c1c983131609744c049ff844219124e9c40513a527d650c891893bf046c274852093a7087417a82cc937b14a42e349b58a121c5a4d8c1df1b7125de20986c092e70d541a382588ea31d041c3875092b31d043a84859805600643f3833707ba0822429c40f10a51fb63f68858864f0c4419348f7836224d247ac90311491fbe3f7813491e31d144da48df929a1eec49a48ab816e02d42df81a490a702dc18d8765074106a60d488530f6e277a429c66d035120ee439881991e623c240bc1b713611fbe40c88f686730c6419c47eb816e0c6c4bb47e99076237c47a47e786320ddc19a469982c241b2169c96f11dd06a605b80b3005600644e982d3102e2894188836713fe16240d487eb0fce2b043f7850f02fa2b8c1d187250f82297c1f083d713ea081452181d90eb20c9442a87e9120a1dfc3478699088a2b423f7c4bb0b3d1f9e4b98a25062202dc05a80b30bce069457189bd0e4a05f408b83a3064e1f9c42947eb835202dc059817d13fe0b4c40b8a2515c61c944e98367062212ec1d18a3313ea0764192885110ae1fbc3f588ab115228e44ac859e9473162405b80b50bce152c2aa853f034a2a6c53f8aaf137a1cfc274811b0a4212242804a3383520f841698ae30f7e297a517c11f144710540d14a13816e02cc0be49598a9e25620d4c2d3134227fc4e980b7016a06a42878a13158206f40d981bf12e626f452f811f080e068a509c4b3005a008400c854b0a8e14cc4b980ad14fe11f496741a9934212ec05b80b50b42179c0d289bd035e25cc2aa8958834b06941ab81a893ff0b4c05b80b302fe28644d0485b91fa20a240bc2d3016e02cc51189a102fe0b4c51189a113fe29fc42d80b7016605f450983df0aaa179c5718a5f12e61eac5738a2f016e02d420a81a88fcf1f9c40b813500fa4b02517c1b5137928a63f688749447057c42d8a1b8976169450cca1b016e02cc50c4a1b816e02cc95992b494334acc83a4a13897602dc0598a0f8b3e05fa4ffc66f13a526ee2fb862092ef100c1cc485b90b6274c169854712b319bc53f485b85a62b043de8ae2883b0c6419a42d3883a0b4c4e9885b0eda286c3de8a2890b71db428c84b3005a00842a9847d1426197451187b50cd2287a3dac7410e5626d41a487508edb1d04397837d0ea1107616985190e82274c259802d0042006442d87510e561cb4235841d0aae154c056847d0cc625ac9678a76883b00ac19080190e82216c3a8872b04161cb438c89d305a61db420e87bd153d10764e982d30e82216c3a887190e561cb401583210032082c3b6841d0df61ed43de8ad48f6b12ec2cf85190e8219a43da855915061ea4543840925911ed60ee83670f6a1ef44bb47b586221cfc08c8329211221442ea87ef13751db625d859f005a0064235836706221cfc5488abb158a13a40ee83292112420c428876d0c0a238220ec36706221cfc4ac89ff15762b140ee83bd064a214c3f388170cd229cc2ac92ad023204d420e87b493ff25643e08ad503824ab42ac86691505276e481881692b312ec2cf8a4d14aa296453181dd0b1a422242dc9d305a61cfc1a2834707061d341c4885b0aa615344ac89db14aa256c08c89ff145e29343948a55097602dc2cf8a630b1a41d41c787b493ff02dc1d0876514c61ea453349db8a3200b401484bb09f2)) (q (ReplayFast.packedGroup 6 0xd2999c56d028d244e4348912a66312a42cb532f8c2e187c38b532d8e5617dc311532b809201bc24e80aaa6530d0c4885327a48615b40a480110fbd4c963198472a647011c12580a6a64300e405d52f18cf61f7a977c05501ad4bb616380f2a587136423e528b80aa0aec06c528380aa036291bc4db00ea03d2912c765081e0e6a573c2b72499277e0ca8a8313b7002406b4903848e093c1b0490189b601d407748fd81b2002c13248fb85664932479c2b301b123ae034928291d31c0c976485986ee2162473c4e125dd239639f89de919709bc95548c989ae232a463c0b32515116e223845a88bf111c22f4459888e116222ec44708b9147e39f851e91871cfc91b47498e721d22290c73f0a411e2639d87888f0f1cec3c34477889211da23ac44908e911ce224847286570c44195432586220c92194c311065111c62248470917b0fbc91248a7914e4b0a454c4df25e1229e26189da90ef1374573486990ee21a241cc8f310710d0e479834280cf23cc033486d91e6229a423c86d108d20de4368836904b21b4412481390da204a3f8c8fd0fe1005647e8014906323f44184893918e22a2448c9031201219648188648beb230c2fa486b918621aa10cc8eb04311f8647587e0911323ac44447df91f61f7a3eec8fb0fb9223e47d88bc8def23a437b485f91ce1bda41cc8e50ded17d646485f48957224c25547f1912212aa3efc88f09550d0e42f8342843320e410c40678fe2019a00ac7df00291f863f080148fbb1f7400a531f816e02d40d2524d899e493298cc04908cd28ee2268a3a94730ffc51c49ff8e8a27fa950c0b7254131e61b98c78a50b1d14942425b8e8a096a0acc0b702b1055605b815482b702dc0ad415d816e057293ec49724f9120e227848288f7113c23d40ed816a03b2918c0b5246103d605a80f4a44f113c91347998e861e625d8c37117610e8618d83a0873f0c6c1cf47a18e861e823cdc7430f35055e05b815689f3114427c40cf8166033a068c0b301a1032605980c888cb1134232479f8e861e7a08ac31f022919163a286448c931d1432446418e8a1902915c7452455190e3a286428c8f1d143234481889e120223ec44f08f91806229860088c71134231446b889a11aa234c44d08d1119e226846683ab0c740ea40f3816a03ca077c0b501dd033605980cc819702cc06545318e8e14c255bc44d263103c627080f08e131c2455b41a98f4606a2948c44d2521236e27d85a09183236c460531d893e02a298dc87b0fe94c6602785150c3e11aa98bc4d9097d4c062bc93008fc7111c3f149bd89ae26f298ac2bf25454c4e15f836091bb230c46e5311889a143c235530f89c20b1c360530d8092113428784a108c91f8e14087e2a61301ac984530b850202f2984c06d06c14c1e14080c08fff226447e87ff15491fee43687fa8163226497d80ba815f02bc00b80b0a60b1134287804f08c9485e3ba859691c7016c557485d86861bdc471885c841f129490b4207841e007410340f1816a01cc16480f0a60706641b053018aee1c5a970c03102264b32961d2c30996133490448b582da4b82430c845104520ae1a1887710c1207647e881c8ff31fe4415485b8396216c45a52f1816a16040ce92f09f034c047c081651f6d4c060b0816f22094bfe11e8088a5fb1fd497dc8fd0ffd4be60fc8254a5ef1ffc47e87f525e54bd6226804f08cd4bce01c92e8873b0c6c1ce48b7916e236c43f52f182ae008c07752d78ec61e7240dc039103520f696b883ca5df1e4c16586c29f0f05b40b181711f0d4bb6385868b0c8a1b1a975c4ed0e2d4ba611e9260a5cf058c0b89120a5cb0e3477252e3804a0822970c1631f094b7e0b190728ff3236c3fc47e38082181c3f1408b89f61692044c08b000202221abc35708754b6e22692db0b3d4b7620a879c8e6f1cdc38b52db8a2a143496652d98fae1f441c1843aa5af23ec43c48af91e622ba96ac21d059d0e6e18d839a87130e241b052d380d203dc94352538f22494a968c069008a03dc05552cf8bda168a416c86d10594b3625f92cb8d161a2438b52c98842072290bd217071a210c4108146a58b113402484a108cd4b0e4ed91e909a247924edc4c7098a47d2452c9db11494b0601884bea57b1e4436152bb88a61c5a95cc3810875485e2539216a56b4a0446652b3847a3a7a403c86d100d4ab646d882aa51323f445a52538bd6172a90bc38d04cd41b62ba85ca9a8301a40844ae78aea1e442f485ca95c702cc03480f701dd2b2601c80bc958b1d1c3a185ce95831d1c3a185c4956f0d443898642903702ec3fe87ff11f623f440d87f5028a00240424ab38bca485a557c03901092a9614080be9043236c4104a9f8a52171254dc04901592a46037849d08fd2a3616686c694e70c7c18e8034909f230c4274a638082298a46ac029003603422e6c8c311a917262e684af0b91295625884b90b8d257e3a1840f12bd1e763a1879c94770124250846894731d5439d87a70d621e1a19ac31906f60cd2507c0b707330c6c1cc49b7839a48f2404c80911f61fca4d9c60f03d1225644a84aa935b21ec44c49a98082259e05e895b89ce2556403886d11410e662068398887b102421e4915922a26b24a8c0850fef23ac3fb4931859a08a435e48ab91564a9c4a64915935209744d7490ba54e2462467c8fd119d) (q (ReplayFast.packedGroup 6 0x53c625c869ea9df0ac407954ed831221daa75c6870d0a14542868716a48f491c94554e9a6be225aa73c5e103161324a7084e6a9cb204c45054e38ada1f7c44b54e1912e491497754df8316035a46bc5e109cd20de41b88d6a9bb1fec45054db8f221722a61d4c308e5536613c9080a997130ca6549b784f226daa6bc23b29ab09e491e54d38c3a0a5c23594d1a7061a82a64c8050ffa20d444284730cae192c0f253eb898600e49f594c8a99f222444d53d38d060b1c27080f127a61a82a64c05b0fea221ca6454cd89be171aa65c05b284e02eaa64c473298f195c47154c58ada1fc2a61c65124c12136922884ca98317a42d154bf89a6064c06d52cd889e4b3293bc043107a49da935c1cd0086183c92e926b08b952f601180aca97716040d554b98d061b0aa5bc4d30ae6504c4098894a9271ccca4954b5839a0792a56c23b295952ce22e8881110620d43fd81e500160212a58c0f926d950ee158943aa95f4f642da54ad80761824a039255a4aa0792a55c603252152a693581e487ef0fdc94754a7845e0c1a9eac4cd27a952963fd8084a9474c4ca50c19f01dd527e2fb8716a907207441f9483028952762bf857d28c9526e2e7853b0b95526603084cf01ad12ae44484aaa92f21ec93e54958bae0722a49c1ff06655246571841125a5523e2da851908f94b3626c92cca91b0adc06d548b8566098aa44c67b04c9521e24f88eaa8ff51fc22d48eb89b601bc23f88eb08f95216037844f093e2322a41c00f04c952060bb80caa8ff22dc9be547d856e49344068889264951ee15d924ca8f315d42949477097e17ec24154778a52190c2415443a8864a82a3ad243028951ce2ba85290bce120c35b85c4881f1d94207879aa8e3137c0ce8ae2a8df22443bc546d81fa51ae14e80cc838f10640e347f98ff20712a0fc1930bae507aa34c5850b065192a33c689270150fe22680b301f206742c080ef01e612fc01182c3287e0572a32c6130c321c5a976c0f925d9518e3f98885264951869be9413102622eaa2fc18b25dd5176287849b08c9516e11285fd03a951662f3859ea8af15942ca54558c0648f2a22c049089a4c642328613270651149c05453827204dc1b054518aea179c2d1544f89a21f7a989c0ef26264a1aa26c40b07350b2616482cb06c1512e03480fb264551260cf81a106c14c4e2089312a88f011c03480fb24a14df62eb937ca88b161425f54438336510625f815b287f1d9c1cd543d8fea4bec990543b831203d2297c52f09f150e6400887d24f950de0fa8034a86b08ec0445433868e069aa18c18d285f15cc0a2542d8bda167aa15c67d04c94c0e038807306c122b60cd930290bf224c42f451f89d2147c28188f5115915a641588b10a3e230c2b48594a6bb15b40c5935d028950a6099882b1161509e01c87fd100222143fb942588e6195c9305423a47e036a9ffc44f27fd50860c981c4a83f504c0e2941da55a203aa0dd2452825506602380a9015a092c08254178cde48f2a0ac07906c1504e269819301ad504629184f8a81f0184267818b02c2503606b92470175502e3419265816e4992a04c61d276d501e11d9260a80b01540415403a7da02ea925c2b3039a492a1c7c38f07222172a00c2a3009603429ffc683262d4ff614280bca7f7134c0ca80daa7f307b401a53f7850a4fd611a89b6a7e7010414293f18c1e4fbe05e93ed94be11729f5d2fb01794fa634386850e2d4f1602082b3278a49329f3c73306714f9623982b10c5a1b029f1c279267719f40e6933aa7c309cc33e8ac9100e22529efd3010e2e1a1c25f53dd8cca2f4a9edc60308b94f663f888bea7af113425f53d58cfa1fc29b9c4cd26e54f4e47886c0a7a3149427c53cf892e4efa9d9c4d327654f360178208a5eb187497a53cb899e18cc15d93c988e6294492653c795924bf455753c590164bec9e1c27301794f06005923ca77f00e411d937726362aba9ddc61b0c2a4eea9dec5830e2d4eee98085a2a7734ed497953b78d060a5c3505263850a498c9dad2fd15914ece0ca80d6a763013c30e9310a75f138457153ad88ce119425f86130c3213bc2bf8716a75712249d1536980924da29d4c00b08e523f640287fd108a491447e53a7893a187498c53a5a49e497a9d1c60f08b94e8616286c2a73f23ec40592fb017d4e763c59380a7370a749465399a5024e5e3fe80c0a72b013c30e846aa7274e042315391881e1d943d05385a70a11729c7c5f70c8549269249282a51713549455325899a4c929c6c4b10d414e2e9278264a71320cc40080c0a70f1a0c35053858c061a829c1c6870d0a4e0628585130e2d4dfe2b68148a6fb159c2ca537b91064de640380baa6e7183c2449372a6ef183c24b845ca6eb076c22e537388ba18cc43c9371910a11ca9b7c49f01554db6025829501914dae2788114a6d3127403780a8a6cf2114132536589364a429b1c7910b894d86091812700694d7e92280d6a6bb208440780d6a6b7037491f8264a6b301349885357839a0992932c4dd24c94d5615880d8a6a711949a8c7310c454d3e2508464a69b13ec235534b80de00d29a4c52908f54d1e30181e4a68b19ec3f85343a6361172423c84704c94d0698480a6908f211c44a533f809a032a41cc7891072244299ec6610cc6021299dc2bb04c94ce62b38894a66f0ac407a533583a2) (ReplayFast.packedGroup 6 0x58de2b69614ac6b12dc01a5633858e54b2b18c279018158be02e818f01ad58b63978334a6bf4d7c0415543858e550ab15c017019157fe01c95fea5c7005c9715629804a189423f54078076501ab13c06f08fd58962fb8640ac47231440980d6ac43201442293e2ac3f226497d961aac3b00fcb0dc279017958661f8928ea8c71c2c3cd526180b61244a3192609047208cb0bc84504d158561c6816b029105160bb95ca81ab062c0e48829104e207492280db01aa12940048144ac2705c49645611848a0744102527ba4f602fab07c61b0c2a1c5aa86c4c32a1911a60248468ac1b0c4c1fc882aac17064c656560989c201d431d847ea58300f444c8897113621ec44287f72986117241cc0b70b0a0e5c960475b899e555a2d8c6832a424b5c25f44018eb610042d88838a7cb0184922888527ca0362b03c209040e074c1978716ac0b0a9406756038ada05940a2534f808a4d3ab00c1710bae159c90b55ff82da0302a77d2432502051c131818929dd57f601e849508b555ce020845aa91f159c44792450bae504c0c98053291d555e442924500c2555c06b85192ae54efe24b8055277d57ee02d847291b7057c46d43f787ee4352afcc16f26f3165c9bc88baabef044c27c48c9889e126c46455f394ce02eaaf6c07509c7113c46443f789c61314af68de91bda57cc7bc83f704da1b7c37490e721d609e484786a70c06187485f94030bd6057c0b793bb21b957d62198249061957ce26190cb0992402403a84c52bda1304af992870a52120c94286df0dda439c850829d0d4d57ce264900901f21bb485043f787ee57cc76c556daada02fa1fbc4c3219613248048075089e1314af684a7007202f44028801108a1fdc43e88c9090a126c85f83f708b937ae2ba942c87ef379c6f586ed267a198c005805700b20224099826507ee09a2af9c4c321961314a4295ecabe30b8c0e455ef8dbe1b2486a55eda1a2131c87155eb8236230a283c58d0e46141aaf4c36b0e91505603b94148b4305dc2d055e786b60962af2c09f070a04eaaf1c9df0ff957862ba84d70b89577e0b389deabbb013423554f9a9f2020aaedc2fd055957663079402abaf13a428155d5880e0e02ae9c89d09cd574620381a7069610fa98bc44f262d573e0b09548ab9b01d426d847c87030e0421f52c1a582056aae5c0450195572624d8462ab8f1254273432985a60ca2ae2d28104c5570e0508c88ab830bfc22055bf900221f49bbc04326ed56f61d38b60ab77133caab55b98992139aadbc19525dd56d614580c0ab031c743a44ce5882a1e7a65cccb9203a181c8134cb98c1e18248224bdd82f603425edd32f009e11aa1dfc3bf078a0ecc6724bd997b632bc5ec83a517b932be5ed83a9075e32ba646d581191a194c6454cb5852e548a656c05526be02125edcbdb195a0eec65a4cb1ab6a32fc65883a5197156d6ada8cb5076232baadac3ab077a32b228fc5ad0a3d56ce22e89ad09cd56c624a803d010556be02080bcab5b132406c55ab892612646a855a98cda2ceaad3d5752b123c5a4efd243248a134c4ef55a590422272ad1c49308b95686419881eab3f028c12a54038082500aacec1250069566e31d8482ab331cd419b5597824600d2acac05501a9564e3aa952b0ef6224448755918b56230aac7c4c901b5403e9f9900eab1b018426780dcab1718ec9135589892e12448dc55758926123424c8f149803300460483b118613226aba8c88ab0f1c941e483270f0256163f68908ab07218c47f55818cda195c68c557f8caa19ac3378c9eaafb010453d845aaaf71d143a186bcaaf30154042557780ee11fa920d3fb1507490454155758cd619bc3308c9c99133224331866d1a293226646865f1911290e02a8a42aae706242e3557193b60512ab7c1690ada0512ab6d27b0b2955ae2969232aad3159c26287f0aacf14dc23e556590024bec43e889908b6139c27d85d10b4d558e0308472aac31044167555f8aea14a49b15551a5f64914aa880baaabb0104a7d555b815202ac10e925aa8db0114a36555982f60a64067555780c211c2aaac049093a23aa45bc45b116e1652aa9c48711ad554600080d6aa9f19ec134554d80b611c2aa5c1692a93010405d55478af605dc2d15545815202ac08f8902aa87138494352d389c24b4aaa0c49f015a151423e553f8452190aa9ec21d04a554ee2c08158844700d4539822306c154e607181aaaa6f0ffc3c35535890e139aa99c75d155554c639185930ef554be1ef843eaa5b01d426d9286aa571d543c355298e460dbc1de8326aa4f01bc23e853f015120ee38e87af10761d22a92d525191a322c3268c88aa4b5494333865b1a25549668c86511a29548e34186a2aa4315d426e84beaa3f4c042cf551d807e546e14780bcaa33000405d52358f2248d2a8bc29501a102c60b780b111ad545620a87a0aa2719d435148c78096231aa88c4b12a1f29542e284150f35543602d803d088e1fd44438899010611c427381310bb606f405d8a631002147c43e872708b9542e25c86a08b4315ec2d0550989721682a83c071252d20ee41d842aaa0b17a49b155038a1214449f45501a9fa53fe4aa88d6a9fb00e4a7dc16f017553e6a6e84e6a9ef0e2ca7ac57b02b54d8e26e9362a6bf4d7c3f94141907e4bec33d82810fe202fc05e8141000a09a2a79c7e11001)))) (q (q (ReplayFast.packedGroup 6 0x574e07e88c6ab6301340685591893a4c62a70c313062205b4a70551b8af25192a70c4210799522e18983152915535e02d95b0a953130c24795faa94f52940d394598aea5162a52c57b02f21692a3ec2a50199510e3078489280550e6030947ca4a3011c928541ba8a602b299ac04127854c76037931ca577135c25f52b1895e03ba419c833108148e626285d309cd4526331943c92c713144b1510b80aa504a7ddc5670b2d3e1e0e6860f29ad3e0647088ff0ef52b6622892ba95ab00f4140943901792b4600d801f28852b3615186a4957703e4aa14aa9817a506c3fe4a9580ea232253bc2b1294d2966247828127d528fe3198b82945f11242b384cb0fbd287e36086bf082a1a2c509c5bf0f39283ea0d88969403165426292792ba527c624c84e693ab134ca4749d38092127423249b98992538446b499da95211724b5c23304de015401d886f0109258e2ed84e69287013428784649263064c26985d70ace588a439c4c911ad21be3f992450fea20fc925486da94a220a42cc567289d20ee2469324902f124499246c580d203ecaa146bf8d8a12c435f47eb889e01e499a479f8f3e257c20483e88f131d643bd46b38e421d64349877889673e1c7c043f58b5a57aa1f1c58f2bad0e4639a833486771cd442c42ad855a2b52195c3752b010ab61c887a3055a0cac52c87cb0f9a2b4455d871b07c60cec482881910da1d241ba866b12d629dc2a78543152a2aa42c695d687c70ab44298a3f07460edc509899c86770ab41c8832b14b21f2c568871b0f9a2aec4298a3f0eb21e8c05b80b30ef61de42c485910d2e26744f883e103050cae1958abb067607044b5433b86562aec15680b7016a06e451789b886570ab44298a3f07de0eac1c887a30f9212cc1958ad110e61c6c16fc8190e910ab61568a5905be280419d83a307563eea19dc2ad07221f5c16f8a0115b20ab452c83f50eaa0e443d180b50bd612cc98f89b9065621bc54387870f121aa42d982d115520b64299853d152a20ec568432b872212cc3d180b3016a1aca16fcad9055a29641fa83910f4602cc05a82df07c60cec259832b0d6710ac16c896289670dc41b78ad10aae25aa1f1c3c1096627c219dc391055a1f5455d8a5915b21d543d183e306760dbc4b585510a8a2a5455492392b224a9447f43e395760b7c1568a5907c60b644a180b3016a070407f809f12d512ce1d183bd2cae287a1f1c391055a1f5455d8ad914b20fd43d183e3152a1acc21581b909651ace56c82ad14b20fd43aa83910f4621bc4388a8711221e2491c85af09670e8c1d589b9141e28fa1f1c4bb096614dc2a885c5102d0b7e4ea86b3133a0ab452c82df06da2b641fa83910f46284c1d183e28d670ab452c82df06da2b641fa83910f460f0c1f1c42b065721bc5438a38855b0cac1568a008657101419582f912850cae25e84b3016a24c416842ad95b212f4059869f1472243c4b783e30d6622ac16e894313e2598c15682ab143e0e8c0eb872506551ace1c882fb086e27c43f5968287c70e444ea82e1115610dc3f58a3f04ba0f8a0d6c12903590e4625e8021096602d41c881a915aa442c56c87ab0f4a1ea452c8ad11576274c1bf85530a7a28044ac8a77155211f437e89ff159a1b1c35992b0a2170e440d4910b06fe102422183910352442c1808942a2170e4456a87bf14b13eeeb298a3e87230e4405980b512c704144a14391ad0227c41c8829712860bf4b4295da87230e444b18a592cf2287c1d1968113e2595cb424963ad020f8e1f189f087235a044f8839114b20f8e17f894287230e441f783f52cf90e46b4089f101665a2450f8391133a0f8c7dd9149007e0734b3643d9906a201405e4391a2165a2450f968113e202cca8d887111220e440b08fba87230f6456a8a3f072204fc4dc9531152a258cacc551bacfe250a885d6892d0227c405b80b3221643dc7c7829b007e073489981e9106a2014a8d568985b20d94215887310aa59cc56a523ba47652d2b43d24f29115a164ea866d0eda2b42b40c26d097a1a84b4090e8ad07097451f568181660a047bd566381660bfcb31567f85b20bf4215836d13a959f651f885315b159ee38f8324acf30ef456a55e98e3e57a2b3bc24b0411594e05b96528f131eac3aa8788aceb102c36156738e4a0c9aaedc02b0032576c149820cabb702cc0158019041a576c10556718992290e521932084cf4a04921826704c612a40078148acdf2244477542389aa508c99d566d817a48ec0f4566b8b4a180c27d845eacd31d743c4543d80720154a1e8084accf0de439981fb066d5996248875aacc70f7415656618c06500ab2fc66328055976203843ea4931ff49228805108a492240bd31f102d596e1be841cacb30df43978332a7cb133c9f25657897a02cc1bc81f7055e0ccc399869eacab24843368948aca7102c315539f801a03624a0c273273d24fe4a0893f006910f61c187cb087959463958750ac47588c2da564f87c21102b26c16f017d592e0bd829eac9305dc0685647839a497ab22c03f27f9166619387290e4a1662b21c07500695856296863f06c156de26995b6853f012c14f54ef8ada0e34b0a800f29dd0a7e14f80d0870b0e141285641821254b2b1fc37b066158f60c49602a693135c9a455e18a525782b1dc061264958e616380f92a594c9e1c6867d264d) (q (ReplayFast.packedGroup 6 0x1fc04586a7250a0b0c15f82b10312180c05a8da50f3e34b418684331cfa34c42418199249e37da696c31103f609244978d311083048c0fe479f808221046b240e79a5a34cc9308d2e81170b1c2708683261e550c183830901e6049c1bf842d246501fe3cf952300fe022c353861b01ce34f415883052d2a03d400b80250fce081269ecda90da639c2073c6a70c06022c03f95231b4a111c17b923701ce34f4011805329e6057c0b681611be5039e22a96a72d4255d4a01408b80fe548c6d28313062a379c353860301ce1a8c258867509724ff40458053266e09aa073c603008211542238dd5017653cca018805090a21140739237060a397421b953d1aad039e0298313062a0ac4073928504d611fc33e8e5c9c0730343368bc49bcf01fc3cf844705ee0c0435381fb1a7a014ca79815f07d934f6b4a80f480ff548c6d2818901c601fc6f3830508321a9c3018e1902da34f26f3d52301c6037c742879f0492090c701819b033234c203fc0e32a46037c74281890f3e369418786a70c06186c30a8e0303360664a458305083210cc21b8d3106ba01fc351817926024fa46b5c5090b4901fe02084471bce375405d94f32806200c9568d5700fe070a6abcd6b1aad34c618783611a661b4c698548b860207ec73c4e03a916380a73ec74702520d8270cc3130622010422380bb29e6500c402880310d64ab40e1807f1a9a09f41e6479f9b4a3864a918d650f3e48dc709c6d31caa355c11d8e0c8f3f3694a918d651b82386406f8e850d4e180ca458e7d060a10dc3cf81790af6384a73ece192a46037c7428da51aca3704353948b0602599c73c4e5580821b4c6ab92611ca91e7e020879f0176201497d884511325aacb564e7987ca053c1f64e199b4a010415880e7058e03846b286a70c064a14420c67d0da621026b2cd651f0e38626e0c0411b8139de1bb965c9b83382413e80bd2d3620146e08e189c130c4c18a80411c62382433e82792c2d37ce9508df29cbb397402d8d649c27022c02085a30b4a174427d845f110621f4403889b017a588cb5684c72b8e35aa3cfc15f2d4605bc0ce8e791cc2384c73e8e770f3e17bc13c85e51bff1e146694df7862e0c4c02096a301761ff497d92431132050c6ff8df92aa637dab56ce0d04f25a42b55c4c71ad61254ae395010bca39f26b5c6d71ad537560b78dd49d0b0c5c189804102c202ec3fe9243028650c40c480f509be3a143698e66ad530c1c184837f04ad5a9e0b6816f1c595a9640280baad4705bc0b08dfea7334a5c1824e7186260c5402090a91ce219f4135827d02da4e62acbc069016a240c04e9596ad4301048548e711cc209f4b44816f27312106189831504d6210443e845d090a122423f8e549d1f39c43748e8ea49f0c4c18a86a30d4e19d425c8603011609aa6d4c313062a0104718827d017a493c1314da59b520f6435195230d4e12e4301808b27fa014cb508de70da63692b50c6a30cea12c4189831501f64a1c158826aad3b226497d955c9b535a746d4569f945e225ab4ed69d1b3126b64d692389b330f646cc569dad2a55fa6d4c3d91b521b1473c86d31cc15a6e6db960b8c061a9aabfc313062a01a407d957f250e19f4158826b108a2014aae558982de500aabfc6c51bcd2676021899ca64f05ac993535d82ca4d72437c26f10dd0f8e39483e2a8470aeca114caf89a6582a1dfc3bf195d554e2619552aa8301bcaa054cb8072532aa93c49f2a4d4dce0219372a8ef135ca3b547389ae51caa1fc4df287d54f624c9588991b55fc64653eb89224faaa97c3772a5d54e61c3953ca7571044a9c45f580864eaa225c44b0be959ee1b5967aac23011cb085563899e558ab34c3fb2cd1566e26c959aab171364ac5553387f654caa08c57d28214bb627092ecad33137c0d0841301e95a5e0268464ab330decacc569589621a8a045c0411082211443e880508be55240af808aad270a6c351569186260c54b47c67d04d14ff60208447062e0c543ee94f310f2057c045845e975f183c02093fc96fb2eb45be87bb175d5a3620e8206ad17389c143c287017a201443594e0ad1319f46d8567d8af64c5a992c4892649585e05e95dba49e09a2a45c6d31bf137864d6845c9bb7201433e96169b93183c6db4dc18cfa21146d84db780820a2caed80bc9b630c4c18a827d04d134f66f386d321511f86249956487b33734249967d1baa5a2469e83d91b921f8444c8963290a376a3f0c04125f621ecaa4845b02da058427d8dc1294a36c21ecc041088e0c5c18a80610fc221044068de107b236dca45947b2d1636ea6f0cde1050201041898315017a20144d9c8452a9d0f660208315062209e44d9804107b14ff69fe82852bb7201441a95daad1301042238317062a01543ee87fd15925a2413c8db6ad135a246dd844700820c5c18a80550fba1ff456487e1101a5a341408de0ad1b4a2cb45ccb51bcd5a262238041062e0c5402a87e11082522ab42c5670b69293652685b8ad07115c9be56818fc22032a70c28729c159fe3998620acfb3734b3cc4932cef05bcaa492fb2cf1552e0b4954b14ce59dab3cc89910e559de18b831326fd53ce18b8315008253ccaa4497792ee1af2b36c0472ced598e2fb922aacaf1ff4aae562384f23862aedc315062200fc0f4548b84e6522a46dd57311b65522531c44714c5) (ReplayFast.packedGroup 6 0x14a4241485f89d2217caeb5617913221eca9e55f18f2a1daaa39d4732a41576e274885cab4717b43ed544fab2e568c84c5277a4ee513aad1c6e12b2e434a935c26f24d5565e36f94f2aaff20fca44557586320c7410555618aaa153c2cf554b898e130c8fc553d80864e8a8d3c6d3234d53ce376909e9f5f1bb47d754e1849a09141b054af92c63eb2a51c67b0de152863c187d2a917047c1b053bd831a4ef2a27c67b04f64d5aa1bc2d32bd150ae20582cea7fb170c3ea53cd805e08129dec16325914e2616592369b63136c6d853378926122472c4d3389be0674699815c9c4b124c71245958ada165241bc67b296a20dc34d459582ca165299ac02302ee4a8406f80caa58322ccb00525f82f2493e2f685a69d1f04440ae4e8582ee15ec2d242a982ea0aa2738c18d0ae616d2733c57b02b1397629985a49cab159c2eb94ae9c6317b47104e2d92025584a964e29880e10ea713c489092e3c8a712c4891f9538862d185a70a224c0270ec16d039138662f18e13884a0722706c0b500d2011c5394e09858603cc20383089bf305840b790749bef080ca1b4df380364f3234cc16d0d3137c630790869bdf01c4a504de784f2383a6edc56d02d2165a6eac60f22d5372622784a31275370625c86a29b7701cc9894db7858603ca6d8c7450e8e01d42414da982da42aa6d2c1671d89297e0608a5f08b536860208167071a376c0604d9f813a02ba6cec4c7098a48526ccc29b0d4d35963078d5f839a2672475c7450905027607d952d0586240426d86c500d2093c475809d08fe11f43848129246523ae12780fb2a5a0b0c15f890109b6113c3628069016a29cc4758e7d09061d1431295969aaf0734a154d4d82de4df26a3c69f0972167a69ed22129e250b25d7c4c31567016c960484b89be0b1c34192bc909337844b1484184f2421a37ac4c50de315cc3ef43d98ace19f4a2743d180b64c92074c24901d10f36a258139067d0d062b6856722450cfe26f806901f6528a19ec573031a051a199c5970b36129422b84e6861f0c6418d83ea850f0c7c18d815a8293131c1fb407f8bb62aca033c14900ce01fc13683d9062a010414380bd1b422014150883524ba36720a4c3d900ce01fc6cf82971b3a0a6c6e48da080cf052403386ed10810af62ec84e680cf01fc1368041017a0c54402886b108a0524187858907b20cfc19e83130d1e09a41319691094e0af442588491122019c37a86f106260c44854816d07a20f34212877680cf010405e92fb1132111c18a83170ffa1f741a0833f01720ccc27d80670ba21f862cf85a70af605f2033c4e72b8e121c0334333892655f20a4cd3d061e01fc150826d062e0c4c02080bd0ffa490c19984a90cea1f840a48d47175e37ba3f0c07f04da010405e830f1a7a0ccc33a84a702be351c3f081611bf1351e03f826d008202f4400887d294a13ec22f879f8c061a7a187c79f1a8e0c3c420c28721510c3e16c830f2d4e01042238315062e01fc13680bd0ffa1f740298803255a2014435884529c20c4c18a8263108217840c495f09a8f1e7c03f82a10dda2ebc706479f80fe09b41ec8341062e0cfc19e8313062a010422380bd100a1ff497d88450fba22646a3879f05360a5c6ab8d4d2a9636c4b4482631bf2129c15e95530bc2571c033884a9a8f01fc1368041017a4bec44c880507b202e469e8d571a8e389470e95531c42357c03e8495021248e4480819d1c51357e0208447062a0c5c3fe87dd100a211403f826d07b20d0419f833d0626019c4259689057a098a6a3cd3d07b201fc1368041017a20146ab96a7088e0c5418b87fd0fba014c97d8899100649e4400887d111e21ac422831306220a5c6a683d11abe351cb508e671b620b1c270868324621b0c2b385d7094e06243c185b89a8f5a9c6b28d469abf137c0ce80ef05e603d26a3cd47092a57f42c684e7094e36c26a3cd471abe36dcb4192389acb55fc260849311ad353602080bd25f62264402884506260c548548e090bc209a436284a72b8e35326abc86b108a09b437a833f067a1bc4189831506221a3c716816d07a20f34b448263084a0af43bb8891109134f603f829b1b750a1e02082869a67008c0774d31849a029a697c041050a4e2492e4d2d8b0a4ef2577c04115de117258bc041294a13ec22f8aef94be4f0a03fc6a71b9a180c03f80411b764cd4400887d2b452106189831524be098c71882b124611e7e6f8954b1c4d0cce1898315008209ccaed93c2861f0104b458e2c80ff01fc6cc4127803e00cc102411d89be03d2074c32d040d039e399833281171bec385862680ff022c187807f01d202d46d28313062201046e086a71a7a0ac4a968307061208bc12181fb0492039c5af84030f3e0d8403880ec81d30b1c2708683261e550c3618307061203cc093841506fe48ca045c30f00fe022c6d2804101d22404420811d060e0c24076822f0492090c216807101ce0d8208ec2b100fe03a448086a7061e022c6d28313062a0104420811d061a10dc747867d249e09ac6ea88452d49047616182bf120202d41878311045e0bd40fd824901ce24bc5b08b1706c206d40388aef023a07f2420ce131ac903a6353830f00fe022c05a8da5008203a4a968307061208bc1bf842d01ce1e7c72a8d648f3f0c3c188824303f60d844978127108103a607480eb061e))) (q (ReplayFast.packedGroup 6 0x2e0e5ae8d9f01f62e0c020960d01795acea2987450df21c143a086272a49555e6e98dcf28a52e0e1778b4a907b48348b4883d2aad2d7607d952d288e367c36296b304b62d745c18279211e18cc8424b5d81f654b436296b304b608bc034928709be1304a238d9f0082357c5ae80bd13522e0c40085db0d5e21f4a9e91789abf421c6f88d5ead6703ecb5980fb00d202ac00d928709be12bc26094471b3e0104362968f017a26a440085db10fa54f4845568f8082111c84390d52a7a073433e888110f2220cb648845100e5a3c060838b2e0d5ace1368306ac1b200443e845d0cc62ccaaabd53d22d14b1e86996b321c1367e96382c3057e1224249848500d203ec3628d9f21854b1e244849301f654b48614d9f9b62136c6cf847f23671c24a2951af85025ca203fc5e100fd45260b790ce8e071c0c96351478502451a765cc1f0ca630826d2cda51d95322e405880d10f61fdc4aad33d08b912a60a18147001e12a41344397a35e5d3c4aa83970fc6010405c80bd100221f422e8c8b21a646cc0c39557093e5cfa645c3972e9e1f8c02080bd2dba1ff49228c8b229248348f384cf00c2503ca099125240e15ec2f396e8a293010405e880110fa117497d88990ffa2214adc89630c961744ab191f30aea297a645c7e3072e2554ba791af008202f4400887d08ba180cb6e9149008e092c05c806f093e5064645920d09b255046444c8b893e011c02080bd100221f422e860325f62264adc86630c9617446448c8b2a821364b06862504155cfe020880110fa11743fe88852cee192cab191eeae0b192cab1510782c205b4883555796022f7c17e94bb8cc62f224aac39712aa5d3a9f8c16f21b525563f1804121a602f44aa9556a35f0e5c3f1974f2e7e3b5a8afd4bb02b5452602093f1008245a405e87fd10024bec442887d1132457c22e514784fa451a1cbc04122925d3c1cb940301761ff497d8885113246bc02080bb25f622643f190d32aaf1f8cadc86d312c61ba42e890e721c25c5487443978fc60e5c0b690ae872f1f8c0b0815f04da41e40b790db04f24234869857b0fc6378c6f2804109920e5c301845d10921b4c43c90e121ce521426e85e72aae43221cbc24b008e15ecb82966d01d237cc0e8815b072e1034b038e7d2eab142427c575384f242328a4c7e321a61f8cba791491dad5d4637490b2ae9f1f8c803574d8aea26f2b95c24904860d828d7d1af2e8146de57a8651161546be325956304fa1f8c8d78963236d276e0c589db2c0546ce0b6816f2365457e4b1864b2ac6457a8a4d72b2292500aba5c3d702b95d26b05845cae8f5b7486e5745898654d2111c223044e0d82a6cc27d29b15c9613e9724ae8709f485956618d4e3704b3085a2ae8309f4854573fae66434ab9ec16913bd2ffe1de8bfeae77177c3b98332ae7312e42d25737898e4182b9ac40306155b7633e96dcae670104b73515fa2ee52148af566182be5982b98c1612259451e13c9146ae5f189c9c3572d8316580a8dbd485236d5cae26480412dfa5c9cae3572984f245a2b93c1b3037a4d7ab92c2791ddd5c8e2e884e694ef55e453b9282ae430154abc84c914ee0362b8fd23920495c760c99498ae375c44183830d080a4a5c1c0571988121b0ab8bc16d21515c563c884370fad5b7602096dcae2710dc186571186320c74102570f89be0674077570d82de3b4ab85c16f21115ae618c96b8a62b01d4121863f26295c262f59362adcf02f497d88990ffa491426496e725de06dcadc570782be056ab82c29302f237cc95053db90fa4f6ab81c8850ff95c061c6954f001e050ab7fc43706095bf62648899112e226c97d92450fee4c8497781af28095bee2c085eb13795be608f813aadef125c2448f2cadeb161c25f483d907a355a074c29301d15bce3089292ade30a4c18256ef8e660cd2b76c06f09014d7e02a935eadd71d0c35f56e989ba555ab73cac925fa50129f7c60327dd5b963a087430fb15b8e1408ac8ac2b13643ed87d70e9e1e4ca0a847d2c2a11fa271d41509c55b861c69332adbf220c40395aeada31e0cb6856dd89aa5b6e15d88fd91fa02f2b6cc5850e2d5b5e91287d6adab05a4a1e56d3858a1e4c35f559585625652133c38d02ce099c9cb56d18c5a1ad2b67d2fb10f6236a96ec44f262e1b0ca90857925b926d628889b494bf01042cf85a309f6057c52f444b8af605e42d141cf839e112ab66cdb11cb53eee2eb8fbaad970e3413356c9a1a25ac4839485d87de2172b63c5ed0fa15b1626586f0ad8708f493052f780824bdc9e156c185562d4ab5ec8ad246d57ce0b095f32d794fd6142860f27e95afe22981d3006915be2b7885ca9b717aca6d56bd82c250c2b5dc6df213d5ae61bb8360933b183c4ce56b7900221f4a9e56b5898a487ab59c5db135138b603a84db08fe54b41148e2cad63134437856af8a320624b4254e38cfa538ab56d345110d5aae15a867d039a211aa61c05b007a530ab06c4af0722167a9dec23b29694a4e22e92930d3520a60b1882890b7175cb00817110b520a69de8829103a5832b53c677099a1f7a92bc4ff09fa495ab52c3d921395a8e4b1919ea9df05aca7756a18b3e5a6e29b87d0ad2318fc241568b82c658361c6833c9163583445856898fea21ec9bb568383a61802a39c44f28e553062ba94c0acbb0e2c1e7562380ea) (q (ReplayFast.packedGroup 6 0x555e1e8955581f2231a1e8c6d307a23dc2a87c1132ea90f46369809d07a23b42930c19d01e90f46369926108da0274a878e270fc6434c1e882971baa221aa87c6d324c2543c85b93b10d92434a988c04f2621543e36990cf102e5c0ca7e45238962179c291950e97072e0c40054cd8b020674a66554582265042a8dc89b09cd351e2f68d472a061a7aa25c4370fb5511e3018d46a4c349843699086a6e7143c2f6942d1a8e4ca62bb951a902f016c40b52c781ea0bdc07752619c9e1b4c9304e7b87160572585ce7b1616498604e8ed09cf7027478b8e4f807608ec9304e1b89121f8a585c05b26e52b46007826a90cf02d4a40857b02ee2b422cdc0bd10021fdca0340fb8eea166a04ec09d288e128407d95448d8b219c55540fb8da603ea20fc41f265103ee04e944709424b1a04ec0fb16161b1404e8e511c9e364c7398db11cbe130c2468e1b2c3a4bec44c88d7261a39ea727c0fb0e0a1be47274b0b8da62c2a727d46d0c464b12585cdd301f7027403486c5016a2c2c07d94a71c9d0bbe36f91f881f70bbc58595450d8a03ecaaa90ca867f201c46242ef867e555c58586c505de3de219fcb0b0d8a423caab8b0b00d203ec362944b21c60cfc1a48347236d512e01f8b0b0d8a4354246944aaaaf2c2caa2c09d0d8a42faa25d61f12c52c2e58580b500d2512ca53c44d009229caa25c09d1b8d4c9e99388968deb059c96846ab8ae606340b084d12be602ec00887fd111e1bd435585b8a5a300fcada4b0b96160bbca25468d8bf21a3437d862285df03ec9468299267e01a4250930d25a20604127824705de22b4076544b961651b404e86c927531b4c8e44b0b8da63dc407d93a92aaa430c9d48633289603ec03480ed2aaa012436284a1261a119caa291492c4a066c0bf8b0aa89703ec03482bf058646de02484a1236d4ea636992c7813a42da958c6610cde52d28dbd453015146ce4f281dd13e5450e13e8279228546be01f90829f6b124c24491589d1709fcb804e8990c2050a736cde51bc60d8204ece6d0d8a435436f8e6d013a1b148734e7f892612248f34e6d8d9239b26f7c4df1bdd39b604e86d321a5371625b86a29b3f011cb884b9d8da62e7269ec2771f692e763688fde97371b4c2604b8390fa117a420cf790da63dc204ed46d013a3dc404e86c528da20f63698f7889831ba47f943cd8d461a9c3428626827305bcb98409d8272512c04e84c105860afc6cf87e30d8a0f343698e6d1cde514a1e6ce891d16514a09cc09d09820ac46cf87e30d8a5d4c020883d017a200443e953d1abd04de0b09078813b130416182bf013a03ec36283cd04da2104a25804704965c4409b8139235e15542ac91b328a6555c5c185e10bca39fa5c1cb39173a196c5cd4137908203ec260944b0586027409b81399082092c1e6826d008e5c44260944b05860afc6cf945302721be420e82070c06500c0b68dc490830f344208d3d17061304362809d093e0f3413682c31b3e01a407d91b709be03bc0ce8df924ff582ca0151b788aa46dc21b92b0a36f229c020807f09ce226413c92fb2e1602ea69ecb83013a0f341368d9f1a793756020887b2e9134f66cc8dc12cc2180c2a3927f28052e0ea6c83cd813a02e403480fb1706512c023824b052e5c4469e84df01de06741e68555158215d4ab04d3d9706092c14b80472e221304a2582c3057e02746cf80fb0aaa514c09c86f91a7a04dc8d793a91ba534f6020841d27de081a5c1cd9f00d203ec5c184df01de067469e829b258e5aca69ec4c1057e1b1404e849f0c8e2e0c03480fb09be03bc0ce8d9f008202e434c817d0182200443e845d15ee0bbc8db4b8389820b0c158809d1b3e01a407d86c51baa0a6c24f88a71a7a01045c190d52292030440288451aae421a9edd4a50a8e112a5c1c8a71a7a2e0cb4a8dc10a8e03bca5381232d1d4ea603f8b509bab1304158809d1b3e1b1424f88a71baa34f602080bd135220042f085db1a7a21f49ed4dd580825c5c06088050ffa2004422888510fa1174a9e8dd50cfa09948ac8633275134f6020957d017a26a427d88010bb6179443e845d0c061b4c69e56b3817255866fc817f15ed4ac66cc808b0f421f5c2a987d2826f01a409b854f2ac2529c95852c78aea179c52f51af85365c4a8bdc5ed0fad03ae25780eb02b92e0e6e08a5e8983367c36284c122f62e0c12592c7235d5a76b4e9552a58f1f8c5ae517b898201a407d917b250d36a60b78da8a2f709b4b4a4b83898209b407d8306898303ec034928709be13046cf87e3258e03ec5c1824b052e0c1a6afc6d322f92e0e07d8069250e137c2608d9f0d8a2e0c1178d5f135217842ed85e522f61b4c910517baafa13ec257942d21b12e0e03480fb250e137c25784c11b3e1b145c18139014e006cb478041017a26a440085db0bca0c2c43e843908ba183c8bd4b8381f60c1c07d8d9f00d24a1c26084df170612bc076829b2d665c5c02080c1100221f46f8845cad670104abe80bd135213ec40085e10bb621f41858407087e50b49edd53d22dd379e40093db0d3d2e0e3f192c696bb1b4c8734a3f8da61ba48c0409d8d8a511c5c196b301f6367ca238b5d013a1b1412d8de722d628fc8ac4de784f22e0a5aecb8316ba0b0c15f94471b3e03ec36280af08aa379cb59c2792c1b1b4c84751b38e8a46ca6f3cde72d65) (ReplayFast.packedGroup 6 0x17840b2856d26ba165c00886910fe1023e9a2880a80f709846de834f06a60c6c18c807b136204f40d1808f1ae213240c586f105360fac1f2815f083210dc6ca85e501aa07241588827122a491469a46f1827a0c6c6be838d02c605f45db408f9b3605841a78353027a068c264818b1a7e023c136829b017e1ff4922924313be526406b800902860e3471794851c55023e378818b0992058409e831b0632350c3fe8803248a490c95680db01ae0ac40048915028609744d58b13176a023c626817d07ca106427281c89a8702ec01f8db89a7f05840c59671069e0d4c09e81a306360c640808b19071a353c14d83e51626106421b825d1ada179406a4d39a48a490c4ed49b180f609844d84d358e261c0406d92ef01ae0aec69a80531b221bc4a53972e98bb0aec33e827d11f9316e13e96dc98af0a5c37849b193620c6c18f8d771b3636cc26480b72c6e15ec0af817902ba370c0c4827d017e1ff4922949901b6372c15d93ff1bd126c64d884851aee375c0b784931b8e4bd46dc803f04f202ec5d7c805106a4ac24d8c9b11b3635dc6eb84c910e605bc44c889725f6491405d80bf000200dc01f826d01ae2ebc6dc8c4b863a0c6430e820c9363366c6bb96771bad01ee1308dbd053a51b403d8c5d1a7e34e44d88dd72eb236ca4d8cd3918ae0d3c1a9813d034634e401e831d06360c646cd8dd70992062ca2f830f195a202c6e1822f10f60e34102845d189626c462d4c57869e0d4c18d804b1b36375c6dc830f1b8609dcbac81a31b66062c62b4d399a7236cca738d9a9a730c6c18f8d9b137206240c9815d0b02377262ec07b08aa51b4ad54c57871a312a03dd46d1a7e126403d8dc6975f0c6c18f81890316064c6fa974f1c8d01ee14e807b0992131ca918dac80f70134059844d14e6014c14e95b128da0c6c18f8baf1a7201ec6a181771aba21cc44b92452826035cba98d6080f734e41a88353009a02cc2268a7300f6014c0c580d7248a225c439945d1ab92ebe6cd946d009a02cc2268a7300a62ebc977945f2826062418d831f1bba5d3c6d94baf86a20d4c02680b3089a29cc03d9245112e21cc6eb8aa5809a517253bc03909921ff440092450fee29da46dc4932a791bc61258d9e84c336f413086f111b62a9403a88c91bb92a9655284992ebe2a966e597651aee130ca808ddd1bae2446287945891b71bc41308dbd013a24445528dc71b96236c6b08d350fc631746b148db9aee5a746ee8dd70aea236a552caa51aa2123c71a4aa5892a4ada488c09d2b562ebc6ee8d77154a027422780b5063a0c7c03a803500a224446f182971bae05bc93f4aa5954a1b7c7254baf9bba315c38748db892a1624261950d25f621ec5d788db0ba254d262ec09d2ed2354c341884b0986121cb498d6d1a9e179413e89a898af15d405a80750e260d449ff9476954b01d4389835128ee212c3748e5292b71e442f587d692230274ad587e2915f1dd45cf46f19b7a03e413086f12a86005c6de946b0e1f0d441a7834506a61b7c73646f181f20c6c3788d331bb91bc63898351069e0d4c37881a72eba01d4a3b46f181f25d82130cdbd069e0d4c2d4895b034e5d9cbad834f06a616a40d3809d016a0c7418f8db30de234d413097691ace113c03a8037006909860b08573031a176c262809d058e138491b8d5308921c3c36187830b7222fc97d881d0fe202fc130833c8e1f112433a86832d8a358c3fe8aa48de315cc0c685db098a16a4387834f0d56361c3788d7f07a2364416384e1115e1e7422486c30d7e1a0c3168d8d2d5a52a2457c31b0bda317462b838d04ba35f4628829b0dbe3632378c5a90e1e0d3c4809237058e0be43d08d910dae45ec6ca46ab8ae606342ed84c500721aacaf981610022043c08693210ffa200c97d9243111e1bc49568899067a39c42dc875f0392258c1f787b30f0e123c48888af0a41359e2ed8d670d5634d2bb4c09d1ace0f446a9575b813a34fc1a9834f0b52069cbad976781f24bb4bb0c9012ebb37a41e88dcaaeb702742ed84c52eb6226445f8963090a123cbae818d1b655d6e97d97611aed256e2628dbd013a256c6eb975b2472226444b92fb2ec235dc07c976728d6005c02695431b8e111c1ec8de8aecf4a24bb497671b8d5da62b38351069e0d141a98447268a39b2bb3c351069e0d141a9933f02ea39b4b008dc2aecb027469f5763858e138434186c0aebf0274baf5761a9fa34fabadc09d2eb55d7e2468d52aebb5a1428c95cd1b95256e04e963702be05dc4ad975b893234fa4adc5db098a34fc6bb895b26414d2e18e831f089e4d2abacc1772c6d5d5e0b795d9892a5762699c5811a655d5603494a6917b0d941d288f711795d4e0c4974f8b02057204bcc1707623012047c08f012e29cab9fc7250f115cc615280d0ac6f15ec143430f82f60a941874da1808209f40608da10ffa003c9219636a8630584a18572982c2440a3fcc7f901115c4603a84db1b62090c1249710ad63209c0e25431a4865ac4008943081f705c407d5711a8924b1ab83c2f3246d5c0e027945c9cbb39742d157018bf6190ab74c7330e2d5b260e29685111e209ab59d2970fb556ce30195b2ad1f096cb12862504114c9e99388d6ac3f09dc9ab561d895e1692ab0c2992519555e34383a0961710e43ed43d18da60f4407c9557210e1b24585939b21a5))))) (q (q (q (ReplayFast.packedGroup 6 0x67491b548f89a6523abcfc81322155e7611d84971ac94f2e030848927952aa60208aa8af37133cadd93c90a3212e49b153ed807a4fb456457998d060a743515797808a03dc066579583265232bc9c4c910f221f4922888511365264add85ad09cd086e10d8034af231d843cc578f8aea37ac2d184fb02be298a9b5c4d71192126c9b580792e024d22a37c44707b149be937809d230a4c348cc526fa0aa4c3481f4a23816a1384937407780ee288a0f5d46f11dd078e0f5800503c55bd6b7a913b047a3bdab7ac23504763c1a430c38d2d160734430954eade7563491f8262a02f44bc0c99016a53f1bec94f4dd78e221c2c2c348cfa512233c6eb53bd80764ef295ac67b039a1a6c95a826898cb010cb794c5998b21ac463245ff80660754388870b0bfe5bd2bc6c5bf034d5e2e94e830aaf13195c64e57878cda194c32f8c9aae6b18ac2059734af0b0e941315783832a32b2437c03b10dd5e0626489db10e55dfea4c94e52e895df634184dd27ad5dee13c92b0aef303dca43577789a605bca4757758eea308ab53c16113be1ff4ae752c18ace5a9c960577380c2283abb8c581137953e602d94f8aedf1d6cbb6c4b927c95b3e04196cf0fe95cbeb9780baad6f5adc968576b8a225162b44c0af015601b4a2952ab859648c2954d33310c2098a673cd9b02d2578a43ad6892af11ace3df83ab085621d43594aab8eb21de4ac18aaa8efb1df4377878099a71aec9424ccf86320de41b04ccd880e06aa1d9c3b3075a0f1c1e28c0e87670ecc5fd83cb19cd0ece1da83b31805315625784b10ed5314695592a8989f313c6668c510b66334a627cccf189e16ac62a4ccf8b5a16bc6675769874e0f041dc8ce6aecf01bc24e804926d202ac29c96632dd9283e5078962aecb113430993deae7f03dcae556c58092127403780aca15705bc85540df816e037a625c04f189559f61d8973ea90f0c74a43564788925b12713c4931c4d581e05b967cabeb0a4cafa53d588924f52a87c26f2c8d180630a8600a35f15dca87467f808246ba0e7c67f039d4cd600b9334a757047c9d55441816e51021c7c313071d51e626b9478aaeb55d4b03550dad3a5432bb0c4b90b4512ae33e84ab102d5d7e11d8d64aa331fdc43e8954a4cf12241cb486f91f6499c437548fa91e24c43fe9518aebb1264a80575ba48a3772bacc581033a3642a65c48f29955d5602a82bb2b5953a60c584c900aa53a4ae353c980c21e4426e86c30d7a0ac431693c8aea7134c92287df001a504ab53c4492d4d5d3e9588872ae6709b4426572f8ffa2004442887d2ac6192c22e56e7892642a2b6ecd5d01ee4a524edc89913b6225ab6dc18b177552ae32b94a88c03074c31d860090df21bc119826f090a52aca5a56ad81f2513a9e9d54300ea4f4a9bac03d0fee21f49ba9578a4ab00ec92a9578aa0f550c0789506a9f3130c24794f8ad5725dc1664429885242cab50c6572ac5523626a948ca5ff125c97f564385025b6ab1bc4c31567122c55955ab94a256eaabfd0f923120654816556788261e6aab2c01b004602aaaa8cdad059d54d63e295349a0b1eb43d987a71a090b5620882d4aa6b1efc6954fbd9f7a01847aa4b8380822e0c060537b80824dec22f431b85660c6c47946b98d7208a4b8055179a9a05bca3088bb0002201ca7d54e781ee0512a61c17701f24cfaa22c177053a56c2a15d4652521188e024931908ca1cc42fc8622a75b17dc9c0536b889a005c01093aca6a316046c8534b830e54ea95dc581016e113c95d5331854a2f724edc81d248a276a95ed4eb27ad4ade05b9444915305d44545253ae1e06746998073285603ca736c5e90aea4d8c3c896a09ca7232400b945c8b9706742e54e47854a548a717d59126a2274a715c03d29861172702c169264137d65ea80c5168137a601c80c09bc705d414f411d80d204722fec2250bfa19126eec18b2931173605f88051006173493c8dd7a6621a6a602c26f2d552f66b4a86c2877f2f641df8c0517f60e9c5fe4c0587720eb46024121823e04840774b7b8f4a2dea300c6850c01372e2a695669b8f048c0a6936a9b8755fc4054dbd8dc642ca6dcc489287136ce22695209b5b4a1c20880ee9b3f041c9464d9b82d202ea4d5c039091e26ac13696e69b2b123c26195009b231374929412589ea049408a4d8d8096545a598cb3105c62caa6c3c07b1c75050620484030ed5001e97d930b000e05026bfc07509b611fa6abd23f1aad21be119886e9afb13249414d77852e189a6b8c8852ac535b626e92bc90df015443795789acf09ccb6e431d816a0c7418f844f2c85358e34195209ac3094c0534d5d813a513a6a9c279278d350e02a886f1a69312e1a883451896350c14b8258967b194c3368b3c9a9f09bc6344d43863a0c6430e820a9a8320343fb8d349a7f015469ac49924e1313613982791c092ede05a975496c31e843e84a7389c248c46a080f2909b0104a0180bd02be559218dc84d05d90a1e24a973281bf0c6c18f8155050e037c25a8a728e1f2d845b483b116f501ee376807b0e1d2ed6249839686a702cc1a94b13816611340268a7294ef2264aa888969363121c1cb49ab8172132403e8039091e0404b7e8a7709ce5c9c990491585021bc601c84992dcd1a469468597a67e0a640c04353808a4d2a130c4c903164bbc405928900aa) (ReplayFast.packedGroup 6 0xd541298c88972300741ef8b250a96327cb9c83dd07a60dec18c8b6d17220cda5d1c27318a12e4638584530e22011caba8b2316df12ec2d24b6da6022e8a5a1d6b90e8a326a592c37b027600741ef85a72b320f740238b25048b0914a924b25803a0f7c2d39599008e0f7429c85090aa2153c5a184af097612d42bd811516462c925a1c01d07be168a592d2e32d7e11f47c64b23808e02449fc4b21808a034258fc105011a03d24d0c391066d2656092811509e2156a1c8c04725c602aa16fc7410e8e16bc7008e8707220b7a2d9c35d1b750fe674c823b1f210e4e2d997a887230e441c9813f160e1ee4587439396e61ee45b7439196421ee459242df961a2dc409f8b22855b241447f881910c60ab4a998bad168644245c842ad96e22cbc8848b6c843f00741ee86a6803b0dec10f801d06aa10ea0f8c3f90725039e16f890481330edc3c4401d86f656a400e8b1f193a07c40be821f01ce0dec12992990132024405281fb03da0e4415686651346268401a42ad933e0ab401a43919326265401a40e7963e07c40be8c9d003a5ef41ac97bb07220decac087331f7a039aac0cc890fd2087c2aa87d108813ef63f4831903f649bc47885f71f79524e581871d161903b603480eca7bb0b6c57a512d981a30ec1da8be6a2231c743918c3a866b2a1cb3441f18fd2087c0f8833508821cbcb634bcf979e197c5e94c358cc630d2884c3732b0142963228fbd9f7a190a618cc092d2230c260ecbcf0cde3072333d1090ccd196e32d90a4a213442433493dca21330d43388bce83e32c7c0c08c9d03e107deaf28c8883e30dec09d841d0e661cbc37e963f009602cc0fb80d1019607c4050808d2f72113c7c64b1faf7a101c3f4821f2f560e4458f84b902b2057419a8c9f0036110439787332c7e50b40c381f71be648a4ab285550fa12d2e5a58b550cca2d4a883c9ff172d2c7e3f4821f066a110439787d1043e2c7c64f963f066a1ccc023872f088215542f68187191207de0fb95e501993e363228c9a9a3315ec2cf4d138bb64712333c66718392c7ebdd97ab2f7a101c0ac84af02aa008c1bd841d0e661cbc37e87e9043e1b0c22087d10aaa14fc689401daf7a101cbdd87e9043e5eac1bd815f163e11043e7801d02aa056420e853f004612bc25c86fd0e6615543618d1388fa19245cbcd191a25007610f815f2f761fa41c8837b193a2e5c0599107096e3e340688017003a5ee27c6cf8d2c7d441e1bd821f163e1104883910929261a7c2f68b8aa2131a8ca275107843e3ee6347944e9f1b0deca49821f163e11043e781f70aaa32225cbc15f09665ce4b0e86c3172e2fa634f94930d452e5e5cb8be902c63e34367816d1efd3e360b68f8c97d3424c367910902c23ee25cbd107215d2e2e5c58171215d2e2e857816322592c9e593817102c64442593d1ab02ca440a58fc21f08821fa41bd841d0e5e1f422d9c15f17162fa22d7c5b30b5e2c9c2d58b1e8b5f16b42d78b96af7b0dec10f843aaf77087c1bd840508755ee61bd80352c7e011c09d426784fa099abdbc407034d089e20282272d7132761bd8c9cad230ed45f1564380f21364b4855c38f6e570aa92c1d10411441e88395248dc73f5c7f386e31fc52e8626a86772c852e4e45a90a88b672e845c985b3164136f68578dbd21515ed6b76847d09b21892bd9c7412f0f1d0c3e84c33ab861ef43d38c32ab8730ec3e18c30843f0dec10f95a98e5e1072693c44d0c41087e1bd8d27043e107409d87332b8525f64d0866d12f949be937866d0ca62f42937cbd30cae30da60fc40724dd196e32d86590ce22f4232dcbc90cb6307a605cc070cb2302a5d1c4f90ed61c5a3f4c74308125ae210fd7872c7e349c183821f03fe56a45d1424186e609043f48748af13113c32257879746349c59e971b880a1d1411496b8a7a3195c5d3526fa2be068a852cc2117a6197461b4ba3843e0cd43998ba2843f087c693cd272c7d3ef626c86c309724f449654d198c96198432f8d189a4f092c64fc37b0275087e301839106f6327c42d821f1a2b28ec09d485b86f6028409d43818c06197cbc3421f86f6107437e8603043e48b464f813b093e19141aa809d070219042aa87d10f2206acb1f8297052a121420c812f1a2a027416c8397214a42ec7de8d2710b641127decfbd1a4e41127decd270dbe49ba693c1930cbe2c8a68acd271a2a181c7df8f551f7a283a68acfdb1ebe5dcc7e8421fac7e345400e821e9a2b58fc301820903a234541c083592e3554960b18f8a9a4f3f0c3038fe89a2b0c6494b86f90669327e3018c888ccf2f243338c209937326ca924c9d883a1bfc08a4c9b9936193c3348665193d326e64d86590cba327264dcc9b0ce2349a689cd130caa19ac6934d139a2a194c689515fa2be0552bc3c9dd0cc62b4a916d787245a5e2469357b18b2616445494b8b8b2616445c557af8bd61f42616c6a30c41173614887750b9930ae201839a97732ee45de8c2b0b6630ca5dec5af0b5a30b25dccbbb177216ac5de57ad80e60afc07657ab86f6100c20e86fb07355ea65f48b070b1a2c0a5f4cb0f171e163c5cf4be197c62fa42c68be0843f0dec20e813b0e6659b210dc21f04350b5610e80e305a95ac60c589df2d615bf601c96fcaf4f000450757a58a661f42bd1c47b08fa17dc1158717271e16143459316af43)) (q (ReplayFast.packedGroup 6 0x30a25dec66d17cd1ea647f8a8706320dec00e83d307be0f7404a87a3085e1f3409f8bbd0f522fac5df83fb2a5648cc3568be4977b2f5461f923307f61d743c386ad18711ea647f8a8706320dec00e83d307be02543d1842f0f9a04fc5de8bd70f520feca95971b0d5a2f425dec8ff150e0c641bd801d07a60f7c04a87a3085e1f3409f92330aaa2d4c61b8c3d07f61ab4a954b538cd63b2a09fcc0d0cda2f1491985551815039e04a801d07be0f4c5a1813f01ce380a2f1d71b24dd039e09f8b430bc6007421b83df01ce5c6c2f68b530f5309745e040e7827e2d0c3e687a30a96025400e83df0746039c5e98bd117962f5c5ea871d0f51039e09f87cd0f46152c04a801d07be0e8c5de9111184e039c6144bbd8cda30dc61d87a9187904fe09f85e3003a10dc2f68b5385ce426a5a7c01d07460fec3ae81f12a6659a43c3813d0b525edc62c971b0d5a318a4fac75d10c62a1c0f895332cd227d46304b4b8cda33e2073c01d0f460e8c1b9871b01ce1e2209fcb430f9a1e8c2a58095003a0f4c1d1813f192a326463f8c9707f61c6cac986ad0d62324cb8d8c729687599c048413f803a02541e983a3027d2c8ea99966913eb04f42d497b6827f1f343d185550bd627d448d813d027e5edc623866b188927d663e866b1905246e48d8ca50cd6324248dd5330eba21a44849531194619ac64745e38f9a00743d1854b012a02441ee83df07a60e8cb3385550bda178c37c809b027a246c6358c6d18ce27d4637491b923628ee3368cc893eb216cac195329237026c09e89f510b6246c3368cb693eb335c3388cc290b71c8c42d491b91fe218c336953319b11be65f386e58cda2efa2f1c37b003a0f7404892bf040632721c8d16b04f23f7204ac091003a0f741ef837b257e080c0688094867710243e584428387070c122833b279605bc862433b82de400a122c16f21b9070eaa487fd1006491495681cb038606245de85c9213a40148638ae721c5025600e809106f64afcb3385590aa2155c2a2813b012a02345a783df0b4e1d041ee83d3020a2e3cae686152d2a37043b6842f0f965ae42e2824501c6056404d8bb9213a1bb48684245a546190410fc68317b107b66668f6c813737e47b28f72812b080cb338741063228ecb4440918136154404d9599003a0f741bd8091085a04ec122824b0a9e2d0a048c37b0276087c00e83df07ba026cacc80950e6a1be42a5854f072227d404884f12632145a048c09103da011c591893f123616444a74245808e091210fc6f9043e0cec2f1827317c1178e04a801d07ba026c2a78b4a867700741ef83dd0136566404a80c90df2087c7f18fab06762d5c3498b5286771be410f82751fc5032602580c8812b026cacc86f9043e00741ee837b2bca14e409d854b012a54943f48cd10676178c84d90db1bb20a24b5c84070b92313c86c45e38fd23eac7f18d8904ea5ae420385c9189e3f8219dccd1003a0f7404d95e52b320dec09d80952a4a4b8c19d8df32d7e02842a585390df2087c1ef83d30bc6307cae68f8c8bc71fa41ef83d302aa172466a85e31bf22ee46ef90e12d721b9421790e48bc71fa42e483dd07be3d945dc8fe91b1609d4b5c85e3085e3fb266ac5c91ed242740b78bb899a300741ee837b0276025464ec3df01a12d360b296da8bc71dbc2f18cd09343389cad341f799aa474204dc01d07be0f7464e837b027636ec37c81f71ee6327400e83df07ba2d3404d837b193a04ec00e83df07ba36ec68a8e0103ee1a5c4d08f6c9f7b10b48514f6582ca3d92628c27518a1380664e81f7043e00741ee83df06f604ec7bb8dbb808a032266ac609229d32761bd813b012a579404d801d07ba33542178dbb0e821cbc64e96b89b77579404d8c8899ab1db46444b59acde1e2242dc0992a621d5465d41f78136216c0fb8b58999b05bc85c4b8f821235740824b59803a0f7c5ac885b013605bc5808b090cca2c325a6cb5715ee164c5a640ed880e10140764b5990b6026c00e83dd16960a0437c821f21b52d463ac81f12b06026242dc37b10b604ea5a7c4370ed9216e3978741013600741ee837b066e011c42d809f2a4a5ae451dc42f0ed9216e1bd872f066e1d0400e83dd06320e443b6842f29c11ea61fd86ad2b25026e00e83df0aaa216c1c9801d199a026c1ee83df10b6032421b84850df2087c64f8a3b013a1ea47f186df1fad1ea61cb91d10dba475219acb4f16ae2d1c5a887a9171e2d6447f85ab066932ae655971b19a9333610f944e81370dec04d813a99971b7c8d04cc78dbe3c2a5f0c28123412e465f08cc717223342663c5930b22331a3d4c7b90f5233625c8c58f19952e3e5ab8b4716aa1c6c3c444bd897a58d2592c4bb096a00d24d0cb8f174a115c5c34711981a09745fa46f9803a0f7464f8b250a960f7cb0e83d306f61be400d8023005e155c29f85550bda179c23e89a116de056408a86ff0e220cdc883820896df101c666809d088526862bd857702291be6592853f003a2c942a583df193e26845b785a5096a1d0438286f906ba1d141bd8555066e5bb45918f8c934300745928b910812327c1bd87cd088636ec18c89030fd20f744d08095193b549419b49a186f615544d04b91803a327c592837b17221cbc1978c9c9b770074197837b164a327c3978c9d8aaa17b418c8c9d085a240c6444c9d8886) (q (ReplayFast.packedGroup 6 0x1024202842d0386008c0aa809b0b12169c9dd85390482218c19a4241813616242e485af066a3fa413a8fac83870324101812f063202ac2a784a10a86127c47885a7143607b404d82410226056425784b90b0a1b1cb07839303861b8a16dc37b01da00741ef83dd0d96032408e809104062d0c07383d3063204ec8af95650a9e169c1c990df0dd2433a09dc09b0b4e153cb44813b1af104761bd801d0d9602441018b4301ce0f741ef83d30632047429c854f05b603b40559565183e01b40aa87e90b922ee4388842d05be5a22388c443080a427457c93dd15ed0b6e1bd801d0d9604742a785390122080c0fa8b4301ce025439983df011a0b6c59285e31bee0f7c4be45e388a211342d1851687f7266c4cc8df685b70f4c1ee81f1040607d439983df063213c408a82150886027416d8159035652141fd82510bee1c5c25e87952d1d13d627a95c3185d13d63e187bd187512f662a85c487f71d1432d42db89e215ec2c0858502a6145c96b932f177230cc743421586b2101c73381590a2e1614997411d803a1b2c048820307ba0f7c068837b003a1b2c0eb8b4301ce025404883dd07be0f4c16d81f10142156c3a38215080e10b44c1811c8483080c0fa8733063209021b9c0e7012a02842ad8091254e0472120cdf7097a2c9409f411d811a041458f9237023a12b429884f51bed08560f8807d07be110cb5c82d9042208546178bcd0ce2306a10ac3dd07be0f4c1b983df07ba0f4c1fd82150f8609043c38bbe85b700745a1809507be178c00e86cb03ae2d0c03e80e7012a0f741ef82da81db02740768442842b0f7c5fb8bc1042a1c423c3c25d181e1e1c5e242db95f22bd45879493161a2c1c57b82db0f0f084c388c7b904811b2e048837b257d0dce3888be684a30c64b5c9309045904fe3b58ad881cf0244b3380e6827705846da40e786e619b42a5801d07ba0f7c09f871d06f6024495f813f003a0f746e0855507be039c101813b01a2094404a83d301360564646878716de5c6ca42821f2c4904fe128813f10b61b2c3d4c16f0ebb0a0486d46cb86f600741ef83dd01ce024495f820302760344128885b013604f42aa8373027e152c04a873307a60e8c18c88650f0e2dbc2c0815b02261ea43a285f70e2e1dac96586cb0eba31fc2c98c848ebb1d7464b8ca70f5a246a3aec71b0b261a5c3db875c8d973f947f386cb1fc521962aa80910e6600741ef83d3063205642c185850f521d14a4f485b86f6024409d8733261a216c3104863850204da42dc0910aaa02542fb8c8c8df31d1464643738122216c2fb86f904a2039c2a58733003a0f741ef83d306f60c641b98443257e04ec10180d1013a218c04d85ef22be044ca4285812a761c5c3c3876b25965892431d739261a1a8c4dd43738122216c2fb86f906e6094400e8407081210b4431853f0a960244399801d07ba0f7c1e9837b06324afc09d81f504060344046886510d2026c0ac81132db121a6b0e8b1e90cb055425e8b6d0135218e20483550aaa024442d85f70df20dcc2a5873306f60c6409d95652149216e2aa87a9812a323238ed7390d451be604a87450aaa32321b9c0e7012a0dec0f88bab06f6039c0f8971b04a204fc04a801d07be0f4c38e86f90d2e0e8c3a18e8d2c0a365c0b08bad174e0dcc5b8471d86f6039c0f880950f4e1be43a18bac8df30dec0738405088607c4048822706f64afc09d855524a1094604a801d07be178c00e83df04a22f0437c855517dd1be600e83df012a19c45fa421587be2fdc10882150fd22fcc5fc87450f4a3ef4b5c4251827e025400e83df07a609421fdd1110e3630a2128c25104ba3032128c66d04ba2f1209fc095003a0f741ef813f0df107c620282f9088504fe2a58095003a0f7438e837b003a0e8c1e983dd012a152c0738251027e1c8c1fd878703e21edc3368c6716a231020f8c723012a00741ee83d3074632dc3ac8c5303e221a448480990dba1dfa3c3c5bf16de04ea1fdc723012a00741ee83d307461e1c65b8cd90f4e0fecac986b10d5a32aa3c3c7b710b623fc4318a870cda31bc6338755164607c46204251812a00741ee8c6d0cda335a09fc5930e39039e5a180e7027e09442c987cd003a1e8c2a5809507ba0f4c1d1871d0d2e05943c38b4b18fd1e1e3ae871b1a460dcca998d1f10ca5c6c4878a3919bd1d7655583fb1a4619b464c471d947631aa1b9c3fb0d5a54cc489952a84a3152c048825106e6599c64b4373803a0e8c2a587a3027e09441e98cfb0f9a34944fa88ed012a0dcc6904251803a02541e9825119fa2d0c3368c8484a31f3412880951a560244b33866d194d094609f80e70f9a007421784370f460e8c1fd875d0e3a23b41288787121e21940b2953284a3025435886ad04a24424671971b1a510946048837b0f52338465081fb043a094404f8ba88f530c64b8d923318ed1c764318a87169d0dce1b985550e921c7438d86711a1504fe18c837b003a0f7c1ee8095085e04fc5f3866d16a62efa09fc7a906320dec00e83a307a60f7c04a854b0f4610bc3e6813f177a30ec61f8bd111da2f2c5ea8b53a46615545a94bd18eba0fec543825d0f0e2fdc356971b18712ef63ac86970ef2444438d8c268f530c641bd801d07a60f7c1ee8095085e04fc3d4822f177a19b412e85e317e92f2e00e87a30a9602541ef8c3b2212) (ReplayFast.packedGroup 6 0x59f2605c5930ef52fe632c8c5e97eb0f6c32c490585fe2e2242ac37f05f610ea04cc4370f460e8c3e78d111a3a1c9404c8cc50d2e2fe45fa8cdd184a0f5c67b87590ef2241442a832503ae0764a9c8c9081331c941d183e107aa309467b85910132241442a967297f31a5c5fa8c2507ae2fde12e8cf697eb1644ac34bf387e210aa1eec37707ba10ea5f7cc9106022e225f3c5750b452f9628785a697c350dc1934bd9a82a120a5ebc72d0e712f4e98180f4979b1cf45e64bd18df61ce25e6c2170121206648288192bd108a63a2822906c12f2e5378e2897831af411486c2977f18743504bbd89423d525dcc1711ed52eb63c893630a821f625d4c03f051602f25d3c5fd0c8a114c01a4ba3852e351c3518dc10c364fa4284942c919731445d188cb1f3d2d56313938c8f772d543dd49958ba6159c26282c709c226542dc818901ea014c23994cf247126564608994972b1a0c270957b15b24c045114711843a1c425c8c2a10d4d2e3624f863b2c4d2dce244957c88f71d1c3a2847a96e34ca4a854b6f91322db61368dd496b30d2c1a381aa96ab2d5465f87a519792d563d787ab19ad1eee66d8cc10f7633625a9d49d2ef92d4625b8b4f854a1a8a5a5c4a313d52d0e24493f2967b155c0564b378aa6292a59ac495164700f4a594b1f893250d257cc4c9110a38aa54fc4c3091e235a543c175053256c23abc0410d461a7c13693ee8def183ca5a45f38e421d5c2f986f694f7132406b94e510e528ee44187fb10f24914b904a39aa261fc250dc29d01a128662c08156810b00f402d94ab0109280625089f5889a188c93249bb891a283a4d9c5d30ace28024cac89d2471260e26e88792eda242a47ec67709920a0415d88fd000a000409d948892fb5cac1854965a516203401c8055092e546248dc2950559225615d95ad112a355a07fc0e301fd244e1f0843e921f2a0cadb490b890e21e443e875b11361744ba248ff8bd25e3a44ac49500aa4dd440695ac90d336b40d34865807a4d0cabc407980f218fc23f4863944615e42bb946526b11a4607e869090b701bc24f925090771254baf48398d065a4a2cdc03f0b3517ee2fd86448f734a2c52888168f531dd49bc4789a50e01c41838e092e551e1e57a82eb15fd1dee1e4854e8e730e0c4ac47118822522a37cc725077a0c92379c4e90a091bbe37786f30a051b8e2ce85ee8d970f7c73b46c78e5e596a32dc14f01c6069232cc14f073104ae095959c8be30f7cb1645c9823204d22d7c11909d214844b281348a9f1c8c19388570fda224c48485030de61dea2a1c17b2c0913366bb869e897b08ec65744ab8cee135444a43fd84fe0fee0e686110cf649d4632926d11020ec44d94393857600fc13c88fc86f709e46b243739b060d4c72b43358bd62a7a189c279276a49c216fc54d0a8e1f6a16dc07b1b9d0b3eaf180bc85933414a9a8d08855b03e49464275889213342554251a7c648fc945421580c220ea101c2cf01e507d601c96c28387175cb42415580f6395a09dd23f2b5903b603d8d8281cf196456940c9856256b204acb67074a2dca049c5c3082a04a43ce870d0a6102461fe811705ad007600e8c9e811b01b4055401d81ce0254048801d07be0f4c064843701da1b2c046813b012612ec9678a19121504ee0fd87a30e660e8c01884b5259e178c0ad809b07f6265c4d189a5131a25fc88891090b1a2d62049c0c901ce0254bc3801d07460f4c1ef8091012a039c064842f01da1b2c04681f5040600d40fd87a30e660c640aa854f0142150c0e18393042a04ec09e82510e7219b45a08b35166e2cbc38d84e906261d643c480931f01094609e87a3042a0e4c5d58b71171a2e5418987590e461cfc2748f812a62024e2f88093055908561c98214838700741ef80e70d9602440fa8203011a00d40aa849f0142032421796b907ba025421b81fb01e258942a785a701420e4c0e1909a842b2c0c57a8b0f29262c3457e87892cde44220e1c1c3167a2cfa0e1c66d05ce2d520aac01d019210bc1bd83d307be024404a80e7086e03b4365808d040607d40fd8733063202ac4ca811302aa1c2c0e1810501c60b24a9d8b6082ab265408980ab086e041438b858502b203943e887611071047608e8bd30cde308208ec66d0cd62f22049c1130e2e16143c681ab02b102361bd801d0d96024410181fb01da032421780e7012a0f7c1e983190046024c04680692612457c3a2813b0cb503b600e83dd07be2c82064c091003a0f741ef86cb040603440648f710dd23dea064c0c902aa027400e842d07a61b2c1bd81f10142047404881f51686039c04a83df063203b43a182510bee08542d3850f27764a6a120c04114f6117a10ac1f50e86094404d915f022608540e181ab0f2a5214b1240ed8192055404e801d085a0f4c1ee86cb06f607c404680a1023a024410181f51686039c04a873307be0c6407681a3183e06ac0a981130df2070c25e876b0a725ce49f492cb08ca1ea40f68b912e8e400a076c1f501da085404d81150a12169a10ac11302b2161437c81c38e660c64a4f825082ab0324046837b03e2047400e86cb01ce024439983df07a60c64221840701da0dcc2788215022903b610181f502aa2c942d1809a819304741bd801d0d962d0c073809501220f741ef83d30746106418c80c901da0b6c1ac8355080e)))) (q (q (ReplayFast.packedGroup 6 0x9ec84841b1889a1bb48518b9d05e203f400f81b105322f74068817505f609868ef8f2120924754130911685f7113422796f7169506c637690a305e203f45ce844d003e113c85982fb0362034436591c323be3c848ab9049091e016c1468a0f13d6476c25a84ad244a1964a4d46cba1661b2c13b827f22fd1b2e22786ed21460bc407e96f7036211345a543fb8a76173a0d8c2fb21660bc437690a3096e1134256844f04da0bcc06292250d8606c44c289a70d6247f48f091812446121c1fd41b184da1bb485182f105e60bfc17d92250d9642cc07e8b9d089a113c46181bb037e06c448b91c31e42455c82484c300764d7a48bc91707f647ecbbf9064922f458cbbf902a8d9712b425b86c3216611344fd8a6911861ac48f0918107f6488a17dd0b305e21bb48518b9d096a113401882fb0d9609b4062815b122e247c4c88163118644cc88b83fb21ed247e1d483ab1349245e01884b502b611342278a31131a058c0df81b1223e445cbbf90188d971b2c4f38a310782291a365c6cb074e0eac4fc46cb93d20ed453242fba166570417c830105f642cc36589e7148e1a5c13b917e8d9742cc36589f904ba2822365c3b513862794b2c866d13ed0bee17d89e7078e291a17dc3ad076227e2178c6ed2146007c06680cb053242cc1788659151a24cc49b86cb125d0bc637690a3003e033414c90b3123e0bc44998917126e0bec4918953125f24bc1d8894e92a75964336894a922f06d41d2891685e3247c37690a3003e033414c90b305e2254c5d98936922f245cb1f892e92a7007c0668299244a254c49590b3096e12b417d86c32e6a1ac4a40894f243a1dd491142f1803e033414c82f1126e2a3448f8bb3836a245cb1f892f077a253a546c01f019619645468932973b007c01384ad01f203bc94380cd01960bc45fa8299126e24cc8598a8d8756253a1aec74506b20d743a18a8c9513007c06683e1019529fe9f28896920f121c020972e920b2264adc48e5896e5a4a461c44d089e430424390cc9163113422789a11b9122963fb92e8912701040af84b704da379c060483784f620da43ac23b092e21d242bc90327311fbe08c83750fde1d22428c34b14fd025e04b83a5077a303a3f6c50f2b911f0605b857b27fd1e0643e889b2e891dfea0e92c88ef701bc388c49f28310c7e18f81132c1d10761a4841d2c210af626282bc8bab01fc86790d70baa434237ec6e9214504760c3811d023f047c377c16d02e23dca328cbc111e21af2042c499010917ce3698ed88be31b4c86e45cb8da647c22e4c6d31e75147e7ff8817201113e600b801b0a4a13e4257847c8a0f26d4a084505a31a0acc82345038e82156a271cb9d1ef1101e5a9846687eb189c14b862087c70d543c98642849f01bc1158644848f03f41f1824f048e4c248db43e380921284b4442298f7a08a2192c40505f24ae217ac3750e3e2f8210fc41905d62cc2109c72b0c41084614090d2823f42ac5dc8fb68133160426f85ca812313a42e488a50a09007604887390f9e344400e8bb3037a309408f83df19e60da404c411f8f9e344400e8bb3036e317c2038b891a3a047c1c1874108760c0417f82f91922331434b90af0d4e087c854807b0bb642b427196250cae346a08fc3a30706347408f8cf307620f1c67b8cc50806241421d411f87461b1a08bc3df0fcd00762ab8d11022e33cc2f8801d184a047c0d98c5e822f155c688821119220d9c08b80991a3a1c943d183670a8a15446878d0d09d21634281854f0ef6228c1d88c25254a33dc1fa8bf8822f045c1088c9106ce155c68883830aa210fc2a28d0d0746343c394832710ae224caeb858d1a39045e1088c9106ce155c6888405080e100c66e8c5f19ee084c2a88545022e343468783f50e7e22c2108c21101221ce2108c38304222e2404f830112e610ea108cd1d05ea1c943d185571a2215142a88d0f1a1a13a42c685031126241c3c0967d0d2e084467b43118efa561419242f587460f1c1d88cc519ee0bec20192b8845316343be421187aa3312048c72f19e61cb46868d1d0e961d3411482111a0602441d183b119ee100c21f42118e5e33cc1148bb306d21cb468683110e56345c68e81b5077a54a442888570fda4a9444982110a7a34442c687c10a9d08a63968d0d0452317c68e85571a2216342a28d0f0e32045c28f42298e961d343978cf30e5a343438c822905ea340c20395d508860e8c193836717dd0bd63968d0d0452047c68e872f19e61cac68b83650df2077464895e5171108a608f85451a1e13a468e85571a2216343a6872b1a2e1cbc67987190e021d0442b87ed112624241f18501184a141c17a8cdd04521c4468d865119210bd617a85078e5e33cc68e8407081a340c67b8c0d2cf90bd63a6874b0e56345c3978cf31a3a0bd468183bd181a181c3be42f5abaa244c1eb8bf71989024617a8cdd0e5e33cc188872b1a2e34743918bb306d20c9c42888570fda4a9444989090122084429e8d110b1a141c37786070efd08465d9872309f62a24687855d0e7e13a408c88c30a42575c2e885f30237132c2b393d90b710246952872f19e60da418886fd179a06dc68d8d110a7a343c39f88e5012211b41088644822f045c08d8bb30a8a343a17ac40507061ce43958c1b19220bd42214c1b8cc6345a606c5571a221f0468e48199032) (q (ReplayFast.packedGroup 6 0x148a221c04f29a50ed625092b686cf059c6d0425d82e238620efc01d070229940ef82f9129d077e0d8801d158e1f0c25b84ad089e1b043da8ad70102198c4f0408188a6113c4ff401d8362007404089e68283056c04d408183621edc04081b10ea200740a0840903be110c1a4837f03e3114c22789530c8a2b720efc01d129606c400e83670dce1d440a08081096e0bfc5fb86a30d2e077c0f8825c86cf0074040836705f2252a1b3c01d010206c43a881410812110c2278453245e2b741bf895283e310243b283a107ae19a20efd225215e0ed452241418f6e2ba200ec5af0a9202041c187410ea2049c00e8141087e0d3c2048ad90e56154c56d401d8b5e154c00e41d983b2275c4e381df138500762d7854901021d44093844f03e21f1400e8adb154628b4b2887b50a7a155c4f18ae1157225ec1b3846e83e302041c181270362113c204833b11ca07c45fc8a89018a54bc07e89590c521b748468e270c1e29e20f8c0810b5e0e0c19d812711ca1ec43de854903e230843b741f181020e0c2d78027095a07c408080f517a2284a3dec01f004e2cf23d8c549024e5944180876f928a24ec22b893c8b5f02045eb81b10b5e1db43de8a1c8b5f0c84040838303621d443d8833b081210fc47284b50b3e1ef42d797b10ede266c48989ef12b218a484681df157916be36e90da81030e040d880810f7a295a040cc270702307c5088b37070214f45298549149e049c22b8a5b2ca22fd44e5855706ce257404085ae983f1db46134acb889a114460f49ef8f7a27ba3d8c7bd15951d460d887510f61303e1bb840307a610fa09fc4b7096a0d64201813e8f631eb43d38ae48ea31e0c0d887510f62152460787c5185228ac61cc127089e14f42a98557156a2a144bc845706d22b5cb2887b513c211bc56f47c586321f12614c7a7036111be040846f0b5d303e3d38aa08f631e9c3d88ac68f8b1d0425b84b50e5e2b643b583d30d8d1d461c08c2903610e063e28c0f089e0e04b2887b513c2195c56f4381981e2b5c0938381158e154c54284570a922a821c0cc0f07022a142ac81c112f10e0656b8127090a115c550872d0ea20e0256dca8b15b6115c5514c37889a113c4d04a13882a284a619c4890926430a617c1bb12e930a63d38a648cd312d4018815b0cd2055a613c98503613096229844d2cfd3086229844d04252566019801f12b208323e2c7c50361307e39685168c53114c226872b0c51306e2298d26981f1efc0d84c0d880a5c624f9c69313e52fe600f80cb05fe03425fbc7b713ed19a62df895e824f049c0d8844d0dba1ba48e4438193c22a143348ad684c30e041304a2188a61134019801f088a1884197820483b742a41c6910e83b346cc0ec81db14412fd653281b1089e26143da87bd14ba295c237853d14a52fbe9128a4497c312dc229844d0d461a7c1508a088a0b141415d82b5205919c6334867115a524be229844f159e27fc4eb46f995ba197c567464f925e2b72093c1b1024e113437586e9230919361b286f881cf19340738a788c9b193c326425d84ba29125e6c58d13352ee6226844f0146128a504c72b0c4d029e2ac80a68c9b19345404959aca20812373ca070f6e2822093c1270dcd133625b8453089a13343514127896e114c226876d12b20e1c3a684cd08a6113409386270d4d256625b895917671cac34f4b9d95022a3633689cc8dcf06c425b86a3130a0bfc373465d95be19744f049fba8a64c8a0a0c4b7096a0e0c0a0843e93cf1f0c56187b7158d1f0e3de87c315c926163e28a650f6e29823e2c7c50f7e2b92373c94b0f6e253a0d8c98503621b9c5468ff113f63712373c9fb096e1a8c3738b9d21462a344f392f71e8d2e7654690e9173a113c37396f713f627ac4729742951b1b9c2278a8d17665bdc3f14bb393ce1b9c4fd844d1e4212445d98b9d13d52ece1408a8c973b113422786e709452dce0c9940c8dcf113c3738b7323f61b7c8f54b738dce113c4fd952323fa1b4c8f54b4b9016207441f8e8a95f30e3425446e783623dec22690c121ae121c25b87571aba43a41cb86e721452a360d88f7a93f706c44fd8f7a94d327fc4a349fb93f6261413684fb16e6279a4fdc9e7130a27ec86f89e704da2614ad792fb113212d42cf85d12e8a435a4fdd69d21ad279e22790cc934f1e7ca5a4985889a43024a9c6530cae2772497c66d13b1247eaff8917a5fa238a485c66f2cbd230e11086488d971bb485141b18362435a17dc73506710bc650883b1146109864eb866d15a506c622690c10dda428c00f81b128d603e480586ed214606c4a36844f2dee13241788f2d007a098443c888310fa49143fd889b25de50140db95c685e31bb485181b128da0bc4130803d1db50bc622796f700c2283c25a84ad10f2220c43e890b248a1fec44d8f4329325d140db94d684c31bb485181b128da0a7422796f7096e4e120d8c44d21821bb485181b1118e03f45ce844f2dee0984178900b10e6226444b889b10f61fdc8668af91db5098613086ed214606c446380fd052a36345ce817705f61b7c83242fb85f61b7c7a342fb889e5bdc229844d0066007c17d8603041a082436389ff0cb3128c5cb42fb807a117443c907d2eb64332178c6df2435098637690a30362231c07e8b9d089a113cb258de304c25bdc86f907d2f02402a0d8c1b121d2) (ReplayFast.packedGroup 6 0x27e232dc3c1125516763308a028b27084c2c8c44f1865158697390a88abf05d4b9842e987aa0ba22a7ca27153a2b9460589a28a6327744f089c7139e25fc63c8c0a88af25fc175899088570d3c09f43f3984a1134019801f10a106d60da8213129619ac32a8adc870b26ac57240e788a6113c33880e7154624bc4ff866513b90ba61eb80d085bb159c60241b5842606d416e866b08ad0b7617481b5096e1a7ca2789e703621f6c0da84b70d3e084c053844f05fe0b72174c2130cd20ba40da84b70d3e084c053801f004e113c2a58385015a0bf416e4385986e084a174c7cd042606d425b869f089e0ba42a5838507e61a4c73f43f38cbe2b921c2ca5b12da06ec4cf42e9814e084c0da84b70d3e113c5c780c505bb1a5473f41b58426114c226845105ba0c842c887c7126606d42b08a9d0e624abc1f3859d0a2d06d610985910f8e06d43358a60836b0b7410985910f8e24cc298898505d219ac1b28729074606d44ba88f7014e27042158a0707e626fc2df93aa836b0d943948321014e54a44b7854f117a21c42c981b51382268c4df8a070b7e196a174c2130b221f1c05382d905c60bac174866b13ee281c4ee821d03f2157c04f83848abf13ec4ba81b5137e2a242af49c185c62fca499c21305ba16443e3893314ca5b9c1d29225148d24ce3e3832112665b9a4d5c69713ed25e619083c71255214610284448f8f1f34334c01d0a6119263e6801d014e102417f964f24b221444d2866912f206bcbc689c08b23084c29882130b2219ac561459185ba084c27285610b2242a41d88bee8b2313944f381b10fb612d432483e10b46268c2c890ce8c9312dc35189f70d2e434a116c4b504591586335821285bb084c16e866b144d0b76229844d0e660b740ff86268a6319ac57242dd8e6612dc229844d185908b639885e2845308b4a294213939629d416e8a4b0f8e06c43eb82dd139629d452587c7036212dc2298451150a1f6c29882130d1e1a7c4f9872b139a4abc1b68a35075627bc438889104521df453685891595084e16e89cb14ea292c3e381b10fb6114c226821314f2158433189cc8ac302043258a7c8a630b744e58a7514961f1c0d887db096e0b6417589cd13e61a7ca2742f59426273216ec0a7150a00744d587cb15020b741808a8c85bb2a1400e89ab05ba27f43e58a81089e114c917865314f90b762b08a85003a26ac3e5840905ba10ec1a4837f03e2114c228844f06960d2429887910c910b76542801d13561f2c540871b139610243d18a75096e0e8c4f4896106ea0bd447786a313d6224434b82dd233617843be49e9950a00744d587cb081227a22b0ca85003a26ac3e589cb081215844f4c9e917391586542801d0f96158217ac3a307ba0bd450a49e9814e0c0425b809f257204245a7944e935727a44d589cc93d32a1400e89cb13d21f424e5c9cb14122a04509c453089e194c4ff8a7c9413272c4f4c08114fa27cc3258a78939727345468a81150a00743e489ab9296195c53e4457953a2a0422b8ad2869b0d341ac843a929f122c798494b88a6113c4a286408d631ac45094923896e2fa2194c71f06511abe1f0894e814f1abc053894a8d5f1abc491495d935625fa4a7c4b70d4628824a3c9cb13c1193e4a9864e83e307c44a989d8928b12dc00f802d004e12b4018844f17822e9c35e40a78d5e029a49fc65313ed24f6229845106325ba249bc3ef15551fbe4ae8a610fde294a499d22505e124ae4f483bd13c90bc650482f08e6f1e2c39b46af88a6113c35789f31296194c53448b18e821d0c3e946af8d5e08744a288b10c96251a37cc6f91187192c3298ad29163114cbc446af895a12dc35786c31162251c325894513e6194c4a546af929e007435787cb11850ad615a82bb2061230e4a588c3096e114c256844f15d1230e57088b188a6113c46146af929e007445884b70066007c01384ad006224dc49582e3127a24cc04087c90d82251c49f86af233a176c8d2493392560b8c1f884b708a612b4227894b12662ba64ff86c092670dc49c889330d662514b318ae18ca6251a49ec2db003a1d0c22984510f221e3438b85eb126e0b8c00e88b1096a00cc00f802700621f6c49f80810e5a251c2cf893d0d5e16348d14adb8696579a194c36b065257a2567c451089e04a42984abd88a6113438c871b0e421884569437586ea1d2255cd1c1091a472a551c0e7125e29f43328adc95130e04228844f025214c42f593fc87030e0400e8a648ea300743a88aea93e712dc229844d13861cac0fc8c2c8d2b1a544f989f88d2b1a5c34a8ad6945b1bec3cd48b19162113c2298a2d13fe251c12586530c96252c4e18944948b0fbc3594a2d9246252c053c8b1003e009c05349238cda248a053c0a70155284e3578ae0940b1ab45024a09877a0eac50648bd948a22f451349ef87de0eac21549cb938e0ef44e549e38cae2b3a4e1c453089a28220f8c66d03e126ae33689a288df15dc23747c389725442221c7c30885266e245950c827f102409f40ff85f203fa4bdc06f2f691ece3d9953492b32a1ca1f493b80821172489c4d917190cee1c1833a91cb179cba642d585ee0b523e1cc57189501e626c80788f7b126464547b589b24b723d8d6e52c291dbe26793c88ecb175cb6446e78aee35aa314d24329dd16bea3994788a47034c4d5446f8e1a))) (q (ReplayFast.packedGroup 6 0x84c00e812701ce12d4a16866b003a11341168ac303b2471217ac213003a11342278e35091a38ea130c7470a05070600e844d089e2ae20dac6b1140a282a08bc44f089a2684053809f0281039e00e812701ce045c3a587311502197c53c411781ce045c2a48a810cda0bd208bc0e714ea06d40d88ad9022e007422681f1038209842e986d323b109860da80e703622b640e0844d022e29d400e85d7238d070600e81270ce21e34b4d411781ce007409387a3089a1d4c08b85490bda152c54091c512c22a1438d837511de224436f8776822f039c53a801d024e114c22781f1022e154429b864112c229c43388a7d04c22a2c3e581c11495098600e844d0b561ab48ec411781ce2a1425a85e3003a049c3d1845308a22a043ed87d1022e4abc50a88191469039e130844f003a1134073866b003e009c8dc89a1045a1cb42a880ad05a60b7e36f91be845b139456140e7814e114c226844f045a15444d0809f01ce07c43208c8c81cf06d400e844d045a361c2a880e715b108b6226844f1342123411642d3896e114c22686a30d3e07e431341f1803a07c4093422d84c2007c01380ad089a007471d8127014e12dc22982df13e61cc411687db027e0dfc180843b07c20b4a16fc44d003a12dc34f91c9003a1134053869505fa1b848c24261803a049c22684510a9217b428b80e78e62039a0f8c78b128906d600e844d089e38dc0da848d1c7d06d600e84b7089a12b43a287432af629f454586ad1ca106c600e844d1b0d0076053801d0362028c2c941b18776164a068c4c32e8a533c239401d81a21644109801d0aa6098200ec01d070222c40688453089e1f6c3eb874b0282191432083510f162b620a0c92b0c96198c4ec40d1803a0e043d180a7096e12d4229844d089e03444e18627088a06d438c87310e661f6c6e285550a762ee4251942d00fa1fbc5d881b103e25a4c0a041f1814e48a416f41b1803a0e043e99225036a00741c087db0aaa1e8c29d844d089e029c251807d0fde2ee41ed85310cda30bc4ae4141803a0e043d181b50fb614ec2aa844d089e029c251807d0fde12d4a168bb91b8a12143478141054e0e8c1f3817f112604f47b4801d07021e8c33282eb126e27220a0c01d07021e8c05380c516a20ea429882eb212503460d88593090a00741c080d1096a50b430180a708a61134228844f0fb61f4c2aa853b1772128c03e81f10676188495784cd05420a8c9148140867707fc00e83810f46029c38c861b0fde2ec416f80c524520a4c5c742df803a0e043d185310cda153a0f8c4b70d460fca0efd46f112d076654e858d15c906c605385931772154c00e83810e96306c24280d1096a50b430184b708a6113422887d717c21a8c95783f50546061c0a0c031003a12d40ad84b308ae500c7b440d1803a0e0416f8592803b164c0ec86f901a205042c980a703be06c400e81d90fa21024227833b05fe0f8442a843b069223c40f8433b896e114c22682d38d464a6a0efc0d1028208b42c986f903b3153406841b181a206c4572854d0b2506c60d8808103bd050606885490a8e06d207fc3e1245103460ec80d103d6050405380ff06020bfc1f986f883d710241c187cb087d03fe06881d90812007c01680270062113c21e843b06920dfc34940d183b2102425a801f006203fc3e68649003a2a840f58a2b181e54bc0ad85a501a2026c4d241eb8f9a007461c80a7036a2b945dc81b18cda278207fc3a30282076405384b7096a12b42cf81b10f461f2c21b8435036a03fc1f083d707be07ac1698ae50ca619b44f08081117a0ca610e86c085a70f7c1f087cb096a167c169838521b50b4e3d184b50b3e0e8c16989e50d2e436a169c44d2bd223bc4b788912cf61df40eb84450d2907ae1948abd05a62a744f68a17146e1a5caf4875903d50b4e2c68ac3143a57a41b582d32ce50ca60538ae5145619b419489e103ae567a07fc0ff053f1abc55089a50b1e2b1a07fc1d9028206c43e581b5090a10dc25a859f01fe1be42268603088a500c14f8fe30dc23eaa07fc33b03b205040d887cb036a12d42cf80a7096e113425680310e72111414f809b02b6055c1ea8a210102028c07f86c08e7307640d887cb0df10cee0ec8141036210dc3e584b50b3e0cec32986afaf622f344cb46538ca6468436a92188ca71b8436491a28677114c227864115ca077e3298ade836310240d889e706761ce40ef8a2c82830504215c0a7096e0bfc351414183b212dc19d81b510a20504351833b0812007c01680270062113c152843b06921a4a0a0c1d90676102425b84b50d3e1a8c324859f096a114c018844f0c9e19141a4843b0d5e0f540a0895c83b3029c3a881d90f9e06d45dc83579296193a0ecc59303b21f443a842e986960d5a0ecc7510e9612141dd80a701461f140ec83830e8212dc25a842b08762f845c782e90ed60b6c56c42e9803e0ba20ecc0a7096e00cc00f82ff01fa02743518c21041a1a540ec83971f3d24ae4f189d68df3114c22786f913fe098247bc1c112e122f6051830104b121c616c944e90a32ee405343bb889a113c25143a9877626241d48a0c87770eec1d2898c8f8f01ec7074693974e07c2338c4b5095a1e342e246698cd2121c24a8f268cd3253c8f2466594ca0bac4f0464d8e4a1934ac287788cb7196c53289791421196e32d8a2b0772) (q (ReplayFast.packedGroup 6 0xef40f1444f803a218a090c01d028a1384a488069008a4ebc07880b3252a358c0d3834b02423582226c01d275e288c0a895ca887b1da41cf442b905e4a0413443f58c5a4c3a1f9c05b0aea21dc2f493630312146406b8a512a990f7e3a296ea87af0a645ee43d584f24faa09dc27702750f162d6954c87775344aee43a9a522151caee43858c5a1e0c4ca4381a8922f4a1b8c295058e03e4270878886db12e46c8436b8aea54121abc26d2a450cee85185ed04590cde9b990a2864b08ec59a43198c3a1a9a18bc5f52636501a18ad4dd24710bde0b9921682770aec09d933a85eb040457b42f1862a0c5c3ee42d58e6a0de419b4221844223c214fd01d229651ec8aa422dacc209b452f884d09721e7a115d30d208508a69a99318844b15cc0ca85bb117e231440e8813029600249d9421d816e161496642138e624baa0f8c6d32349070627d8468836b1eac3d78baa83630184267935d0006503a0a0c3c9078a2d5a093c3b1075e2c3a07fc01d081e358c4af40e7803a08941158034814f0d5403c87a0812332349428c88810332244788c8c8067069c5e9403182c22432016c48d2d41009e24e95cc803f0ef4326401d803e1c640738081003a1a3c60d854d003e009c56b87271541009e00f87230e422a5a00ec027003e1c640408741003a12dc226802d0d3e392c0f88ad8805b020400e8127096e12b422786510f9200b2013c08101ce007425b844d004e477434f8553005b020425b801f0e32039c60d86a317c20074093854d0e9e248c016402781ce020400f8719096e009c5f086a30d3e270c0ff854d0aa600b601881c10121009e00e844d2751007e04080e7003a049c05384b7096a1134019801f089e009c3e787cb128a15342cf87c5006203fc3518c21005a1a5410691bf23ba393c8a94027804e2994040874101ce007409384b508a61134228844f0a9a154c3a585410b3e293c52b87d714a613a42c692af0e7e14048dd8e431c8228c44518ad90eb223840f886310c822972013c0e7004e0db41b788510102039c2ac8956804f009c18c80810e821cbc56c87530832039c00e812708a611442a985410fae19c40f892af01ce02042a685530a82050439f8453089e190425a859f003a11340d891d3238239348ec851b0a3a175c55f8a3d0c6e18c442e41b181ce02042a685530a82050439f8453089e190425a859f0ab2007422681b10c6618bc31a8e33237a46ec2eb8a3d12d22a4c1f781192bb506c625a859f010200742268adf157e2a6452086c90b1a0eac8e88be123550506229844f0c8212d42cf801d089a2ad45478aa7155a16348dd863323a504b672791dc804f106404080e7004e1cac60d8be10a9a154c048402781ce029c5dc80270281024625b80910d46196c60d8695215d024601884b50b3e48a40534031896a167c00e844d053d00b6013802d01ce1bec60d801d014e11340a080a31d9900b6040874101ce007409380a7089a1d2c60d8ad91aa2028c0a0402781021d0400e812708a6007c01680270062113c4a58ba70c820d443c5812c8103039c00e81270f4612dc226844f045a084c0d881b50e8a08742aa869f0fa6589429d878b09462b6449e807d0a8e1c643f78bb1045202044ba8091153902060da8745096e08b434f801d024e084c3e9844f01ce58943c5893d043a15543d1844d094601f429d81b115b21c643f78bb119a602043a488f9145219b44e28947138108a6073821d0a7606d404089d10cda2ac210ec213003a1f6c09341b5842606d407380a7089a113c52e821d157e128c05088f6843b06d456e821314ba0dc400e81270f462b7c38d80e70a762ab43a488ef11ea1bcc2a38a98842708b407380a7096e10ac351869f042608a43274213842612dc116801d024e1a8c3e68743096a114c226801f005a009c018844f0c822e9c3c5835115b208742cf81c1053d084e10980e7014e028c1ab429f853e42e2169c7930d8508b600e844d217a1b7c00e844d216d084e226844f0946039a0dac22d089a06d410988c2845b230c07380a71b8a254c17e822981464be210ec4b70e621a7a109c953088a07e449f41c1814e12d42cf80fe836b230c1368dc504da039c0538bb907e504b63a58ad8822f141492640e78426045c17a80e70426007409380a7096e12d4226801f004e00c422787410e961d3c2ab853d0f922b644d0894b128a1dac05681c1036a087416a840b0259076601c813f82de2dca08bc453089e19ac32a866f15ba27fc4ee40e781ce0074093826105ea07643a58ad9022e1e3c09f87d6822f114c22780e704c212b417a801d024e07643a58ad903e2190410981c1089a268400f8027022e06d43c682290aba02b456789f305a603d411685050b3908b600e80a7089a0bf434a93a88453029c0198027013e08a208bc453089e039c13082f5003a049c0ec874b15b207c4320844d04262684053822d0fae0bc408b832485e3029c17c801f004e4b54056422d81ce098417a801d024e07643a58ad903e2113c22682131342029c00f8027045a514c05682f725a908b617a80e704c2007409381d90e962b643c6845308a24abc3e5844f03e219042268213134212d4a1680a7003e009c018821d015a19749d5815d045a1b1c08bcbe10c42045a116c01d014e1134178822d07ce0a7c8d5422d830205fc06283e483b3) (ReplayFast.packedGroup 6 0x1ec83f930d1b7e3b24a038e4f0fe64284922844f1bba3fe218bc6ed213e0c5c4cf929501ee1bb41dd80b31ff2018450786d31319267e37683bb016626224cbc6d32319265636990369323183c4244989a12a41fc02186d30c1e42844248988862f1bb418b909e92e31b4c786431787760c5cb2586ed2126058c05990951d9200f41c689710da60cf44c6d0a11313178c84e43178dda425418b8ec8930b09dc30788f892ff0b641d184210882321a4b0c9b528b1257e30e82a30d4d254e13884a887771f744a983bb0dda1a4484d43bb8dbe1f7483a86ed00f6254c3ee895f1bb2436c84d829d0c3a0eea4afc7dd12a61bb476990892136501c2cb89610fe5257696584be92a71f744a990b8927f1ba48ea48a38dda461a3eec7dd11461b7c83c48a392ba228c2cb84c311ae22643ee84490ada5e049a290068b2f03e42cb82ac91471f744a988a30dbe4452451c56d0986235c44c844912bd1f764ae8953098651b414e897f20de0ab446b8897248a221449f805b0da63fd44c287dd141e228a49fc29d055a1a3c03d946d01663abc6a28061141e085449f8ee916a64e1a4c2cec520d206bc7fa451f8a3e3ab24bfc56d12ba0a74261844911ae28e444c49798dbe462a4bac6df234d25c602d84c3103e1fdc444942492bb25744a986ed212a1b4c85081912d7525764ae89710dda3fe4b9f979703020a94b5d49718986235c44d87f70dda41fca038ec892bf4d1485e495392a6257c4b8907512ea400c07c92950dbe436a4bacddd101a1b7c3fb8889010a25124b8c95f129525b6376903292c349146ee900292bf254c26188d71566257c4b086df12d325a4b6e946d200d25a6aaa8eac92c35e04ae98ec492bf254c26188d7156625743768ec92dba3fe24aec4c311ae225c9229781249a0acc835495392a625744af90030da61b7c86e865d21b5257e369895d12a6217437690332346391c0c0973f10a125764a990751bba202c43d85f52111255e376913a92a7130c46b8899156621ec2fa90691d8e5e040228ff71aba03dca3e894f8302032a4a5c6ed21350c5e18b907e928f128c599450180c214024a2d0db28da3b4a49fcee728da44ba49ec8fb039a5a0249bc18b1bba0e343be880a8953062c1c68163095124ce8c6892f8bc64622491c6df124524ae36f9044924745c447c8f38921b09dc9de48f980b634d43fa883127790e3e1c7937e91ef1bb489a94071e01230e11d88c291eb34d48b948e18076233e0c5823b1959230e0e69254917b1bb48c548a38d0650249f284dd2225224e369921922e217d4bc98983242522462fa97930da61bb42fa919f1306468a36dc6db2011218e26188d715663b5a42ec6ed199521462368455094602cc261885110522acc37686d30dd2258c8d19093233e428c34184e10c42085c3c8952321fe0e7c328838d054633d4307913a90a3041c94a82552dea2cca3a9c75320492136243848f1e3120ceb4f923890531bb4783421789ba085a40cc57f097d1fbe220842916e91f768048ddd20f51f3e26f92608f9b1054a5c47c9856229ca113c02500d6089c102473d8b025c22349c8fb213d085e2bf868b097d064634184b681a342fc2f08061090e554c068977f141e226444b873d031e064443d9245110a4934add82170d263b623e2c03d10911ebe04e8f3a8f3f0d7c1ac81a31589171e2f385c68f1b02d42f18d5c8f133a9c74880b50bc51bce3798ef08d5f1abc78e477d903a20fc25447778d061a7a3b5c0fd2b951d6e99a8aba8ea70ff4856475180c2121c50791770aea13742f3875b112e5d142f28e6d22fd048607b81208e9701149984749af66351a39cc3d1289d1cce2ed8828885310a4851842521251cbe059872d8aea137c25f47238bda0a746e086a32f661c86a81859e8e3717942ed92208e330a343ba8171119d0aa604e973f05525e5a358c0fd0d611be604e947123111bce80e809d22691ac614c81751b751abe822809d23151ab66ae90268ad30b14a2942f188aa181c22284a3170108de5438175020e4cfa0d7ca9f112e491492688852952085c39e848f0986553444d87f711324a244dc818f0322018450785e1089200ecabc940505e208dc0d7856887bf0b1c1ef469789f6165234acebf07a23d12349c449007a53e4afe82f1285257aa338c01b2979199624395530086378232ec29d01f24f4a32dc3d121b910a621084288caf011407b80692ab64b4a32ac4dd2af649a425f4117822e411a329d1730db644ea327c49327451926149971286db0db46b6463780c200fc24684c3039a09e4a6480bc8c6b137453f45bd8b7a17043ec401d803a4d82111c01d044504ae00e812a8437007410d462f803a288a310c01d2815178e00e8d628b6300746fb45af803a38322d6c01d27bd16ae00e85b08b3b0074a904593803a51022c8c01d0b5d163e00e926483fb00740fe44bf803a12fa01ac01d0069163625092f48abb1604ba58a188a9f130c2a7826d0aa355f44d4884d09f61744a23454f9baa2264ba285d12cc114de13b933a8a6302744d8451d8c5a4dc228dc4870a2f54f44ce88790cae35c2282c603271a4f92281c8332a9d140654193b2899b0acc234c38d0ae606549fd880b103a20fc234814a896f0a8c5df44b593be225a256c6830edd11a6007826288af0e340e692a888a7121427d89b288a3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21402582952c921b6a042c3bb0e321dac36f8117053e021434a829d019e03e43914085853e045c096848d010a0eec06884c30da62acc4c6896301f24cd4b8790e2853f045c096871907761dac3698ed90da600f443a908e822f123404286df077603443ad8117053e0a64a919006853f045c06883bb0e321234042875b025a1b7c3b59799215e409c4c28ebe822f1c6409683bb0ed61a4c36f9799022e010c43a8ed6825b1c6436f869307760a7c09680f907a2033c14e91dc825b0a7c06883bb0d261c6436f848d010a04b44c6429f81a20eec34987190dbe1234042812d0eb65e64495412d8af61dac23680d30ea21e5c40694990312055c00d8a1b053e04b478e4797911258ec85f4751af3242f238cc0d102ee1b6e24680848d27034424682a901090eee24683ba896f1b4c85043bb8dda034404281772b2e50040598989010a0344154c1770af6143c2d2411781a21d448a940d181a21b7c154807d128a0aa406881170776513c151979712d90eee06889c1091a0eec25b806101a218843768a0f233d0aa624686df0776034408b82a921b64a5434980f920051a4e0308a0f134a17c2154c48d0776034408b804b055212dc2af8851114512de42e80d1822e012c06884b7052a03f406644b7891a1b7c0688117098611243ee96dd11ae226444b9245110a12dc8038ff905461b6c31090050ace28e225bd71d2c761a4c47d909d0c424282068c4b7022e130c38c86df0bc2123427387dd112e4914442879710c62acc4b4971d2c763b5431080d08f2f1e5caaa8ffc8f2f123426185e109ce225c44292452e3a58ec06890bd0c4242ea38cc4b70986178424684e70a3e2acc32d46ad8dda3c0228fc6ed212912de08b84b72ba60aa225bc6df022e0aa424687dd091a130c23685e109ce225c442891b096e401ca04851e896f123426185e109ce225c442924500f65c7403080d72b7658ec0c485190d5a50249ca84b71bda4e0a356cde30166379487390e10b02085c2c784dd14aa173c1d49225265e044c0ae42a98dbe0aa408b465b8dda3b22154c6d30dda427c0c890a0822f123408b41f78f2e1b0a08bc11705521ab40fb946d013a0fce36f905a83ef1ab41f982a9022e11b480180f90e32128c0fb865d0cb507de2228b810c1e07da38cc0f9009a0ab4a35826d1246182486d46f98da6468a356c2a912950fce154811720460fcc1e891730cba1b7c8b843f392ae0aa608b808509860aa435682d907e6178446b8899113621ec3fb85f5280e1be404e83d11e3e197436f86ae8df33adca3686b11972411438c903887e71ab415481170986235c7fb809d07e51ab61548117010a130c356889311ae226443d85f5126e03dc376944f0df211342b393d5231924de26188d7113221ec2fa88f78dda40b2449c6ad0986235c44c889b10f61fdc2fa88f68d5b021444986df0d5a3fdc07b844d2c19224e26188d707e73b1c55990828553045c36f889305520fcca36809d200d0fce26188d711361fdca03804d07e651ac14e80f92a461c8a1f9c08501663afc34a895901f24bb42708f3f267e054425f867510650aa636f8117010a130c22483f311ae225c154893728e203dc22686ed2d4a428249bc6ed1ff10aa6154900687e7224c36f807b009a045c04284c311ae226c3fb94071d5a3b5c2af86ed212605c44b88d4b0c4218bc78485830b0a0fcc4d948938dbe013408b81af1fee03e4a35908c91231bb489f46538dda3bb21f9d465269906be376907e822f021436f83f3022e06bc4498653138a24da329c6531122461ca1c91d291271b7c1f98117035e01840428621141e43620d7c89323a1045e3698117035e0344a3690e6835f045c26188d7112e2214ab1862d248a4934158889910f601843698a0f010a257c0d785f513461884a368f1a9347475c35f87910dd2477a08bc4c311ae225c922889910f61b4c06989a3211e17d408b49a38986235c44b9245113221ec03086d3141e02144af85f5117a188447d918892bf018450782f101090fce36f83f312be268c4e189c5a1ba393c4a249c387e6268c4e0c6d3137f1bb48d149ab8da648624d1c3f3010a5dcc4d189a58c4243624d1c6df07e6436a4cfc6ed233d257e1f99088926f018450786d322de18848b943f38dbe018404284c311ae283c36983f3035e24dc4af90e728da3b624afc3f3035e257ca3686211da9257e76b8a0121c124de44b9245249a1b4c49b82b3214124de44b9245249a0acc84f862121390fce36982f1a11e4234310908a810b1b7c04282f10da641ea178c08520f25e641784317a61a42f2178c6ed20d6021636f8084842b1a3c1784085810a0c5c1dd82151dae011407e809d0ed60f5c066900702be42bc1368936842b0854803955501f20f44846955921ce501c85792ed0fea058c13b838d03121df210ac4c31bba202c406881d0fee2224a0382150dd2423487390e92c960fcc857968b21c11c8e3698ec0810b0c5c14e946d00f60eec04293b1055a1c8c7fb8ead1c9e548c8044723a76251b46ee880d0fee1ba43918edb280e4242042c31728da0eec042895f131a555407c83d1211e556485f8ed9130a42c24c6c6d32011257e14e946d016619742f193871ffa3ab480286030f89021618b946d053a377440687f711120854a9190bf010a3b6218bc6ed213e1bb418b83bb12be) (ReplayFast.packedGroup 6 0x2954351869f0c0600b413688f8877700b4a0387f3070a130c24687f711360f142734385805a501c3fa887b26ee1fdc44d86df045602142d583851f8a3fa44888a9f1fc50e162d583bb070a00b4a0384c3091a1fcc44295fb0c5a08ac04286832ec63d7426e86bd0f221ba47b145ab87760e1401694070fea21ec9bb848d09861fcc44295fb0c5a1fdc44d86df00f608ac0429239057a16ac6c78f5f1f8a3f8c7f880b509c20b1c2f686c109724b6a2d5d7631eb635d47aa93731ec50eee36f822b010a0eec7d7446b8dd23fc21ddc1c1005a01f412a8385047608ac04281090dd224841dd85db0dda3eac2f18fac87771bb459c8fab0bda428a1c2c085005a393c11594070fea21ec9bb8fc71b261b7c7f7807b03821ba47f293731fe5070601694070fee226c54f402d877608ac2468085038200b474886d31d520e1475284ad08d50e1604281c1045600b43798e90805b08ac04281c1077600b4752866507a23aa4425846a805b070401683bb091a19942d5868309c20b1cbb183850d8516ae24692391132159c11580850b5519960e08085045614c22d5d3d51d51070601683bb0b56070433287810d06012403d822b091a021425092c508ca184c3748873112e491444293e5249a558c26e82b10c5a362c7f6939d0d7d1996369822b0c6b02147bc41c18b5600b41dd822b091a021426186650d061e043c481c109ce18d47e147898bc200b23c0c5ab0de701844dd46658da608ac04286651f8d16ae0168589077601ec115848d010a130c2d586f308aa01243c48781013a35d45de8f5d080e188404d817f13251e06024807b0942119427d85e109ce226494487af0c5e1e04a2b47af9aea3d74203810512711e2602484a108ca13ec4d98f4b0f03162403d84e1013635e41da46f3805a08ac04286f3013a3d54332c60f0cc91bce016822b010a17840e086958dda3e922d5c22b010a1bcc36986948a37519423141c18f0217d2016c02d045602141dd807b1a6e3a8c3698ea9038214c40e686832d263a6c13b851b1d3a4dcc235c6e91d5507061dd822b010a00b47518d370d1e01ec2468e91016a070434184e10c5e1e242bc85771d4a1ebc16386c310c6143ca32937308d616ac00b87dc90c73a74428c04313211ebe115802d010a14c63768e9883830214016822b0da63aa2016c22b010a3dcc3698531077608ac04281c1008617d44408879106a22140168f792a4609b437b41c1877614c437486d3045602140e0930d00c208ac24680851f9212b45078fc28a6308ac0428531013a3d2a298c22b091a021437986ed0dd23eac85185311cda010c307871990923eb2379c22b010a1b4c3768fb0877708ac04283bb0dbe3a9c11580850de602747af80610da63fbc24684c30dd23fc44398a7b13b6283c0c48f8b26a23fa2379c08504563eba34acea9013a3d821eac87706d6062428c95ab29310eeea27822b010a1b7c7538fe3013a0f547af86d30bea0eec7f741c19fca07047e345319f564c347d243d59d4e4c347e243379dfa027481442f185e241a2115c33704561b4c1ea908f06ae4faa1eac22b0dbe423219bc22b0da60f5419b8efd0dbe3bec34185312d265c92298c6d304560cdc77e86df1df61a0c29883d5091a130cb498eef02e618dea7f80be866f0f5404e833700921284298822b0da61234374863708ca13ec84786831fee4244b4984ad2102422c0b989b28c6f1ba436f809d09421234311917d204e45fc030876f141e45da298c33705b608ac2988d491dee1b7c3748efb26e63bfa298c22b066e4c3484443d5845606ba19bc5312d3a0cda19dc6a72f26180c49d43378c6e0cdc11586df07aa0cec246869500c21ba48ba84ad141e45ba298c63705b20cdc115848d0de6018436f83d50dd214c48ab4637867608ac3d7863704e61c6231bc7af045618da3d7c33b0456123426187af0dda26a42f0913a8f5f08ac376913486771ba4115833b0dbe0f54246854f04560cec36f83d5066e0b6424686f322ae0184298c4ad141e45421ead1530a623bea19dc3d50dd20cea31bc27322690cee115848d09861bb419d913487ab08ac36f8890866f08ac369848d098645540208337016245ca19bc22b0da61b7c349917c84570f5431b83370456123436f803f0da6130c05887af10a23af479c952304da259c37485db10bb3cf44258f3690a3027480147af8f5e41723cbc27912cd1abeb4990ac866f08ac261848d0dda00fc058909a845718dc1158337091a01ec36984c30d5e214413686e92a461e5a428c48d00f600fc26180bd0ffa1ba44428751016a1e5c2f182c70d065d8c270862f2af652e4316857926e611cc3ce80530fbb10549554797a61a35a49b98f488ea34c3469d8723a6e63b0a357d30d0dbe3d1413c86df007e259c3748f471cda176c79f422b84f20cdc01f848d0dbe1b4c261846d017a259c40086e910fa17d431b82d900f61abc2ed822b1d6e3c7c790884b1e3508ae04e822b1b46411c82484dd0f22351c3418650866f1b7c391930d00f61bb43748d4b066e3c2a391c6d304f200fc24684c312ce1bb42ed88ab289e1a4c4994719ad3a44ea36dc4dd2edd0f169228885078a526234ad023013a3bda349c4870a9d0eee24380852f26260c7f4429f8f0652e20e0d30d1d5104b697d94fa822f1a0c6b640d18c060702042c0d10776)) (q (ReplayFast.packedGroup 6 0xb4800885d0d1e0214139886d112300b485b486d8d061a3c04280b9005a56bc57788051006180c331884f255a2e4485482d9005a1f2421085d705da0ac46b690d090bb00b437590d6841b2b6c4b9820c909b4fdc8104833a07e4fcc810451da7e61bac8e64423805a45b4211851c8dff022c37f451d84e214723ffc5870bfe13dc01a46ff9bae161c37f86268edf375c25f42eb92420bac49a4739846a018426788f3101620344188889296a1984b82451d80c2133c479831b101a2224b5043c3ad561b02042c0850ce10c5e05b9469097d0216042802d21a5064633693d081c346144ce913881bf389493540858a3a021436d83171c8e064423680e10c5e1f7412a802d0d26037caee9291090a1534916862d1da2016c1e19229179e421ca0387f3110a11cc26590d10c4215821e1cb3b0cbe2cfa06fc46d01c21384341957b005a42a4026862f0c32194419c922507864cfc06f85610e71037e06f94688787057c06283c31be91a4e3498f05046a3bd2070c4e10d0655ec31795b1251a1a840c0946906a22c4c47880e10d810f0e59683b787622cba18bc62f0d0600b42368e4721521fbc3ee84a31342095418b876f07861a4c4738b3324522f242b08585073631f41db8c8e87871dbc34983c28fdf0a8ca9143c384aa323c12a90a908821fbc9148bc90786321a3b7c76f1e091f762708ae32e7e05440c047af8bfe00d427b8114862f09546348693062e1dbe78b926b1de91ce65ea8bc507622f0a36dc02d1ee11a4e11e823b227118de11e83f8810b021431b8671805a400231bc02d21a61476016865d1ee10cee016833a810b021428e45df807a21b422e451d805a426419dc26f210d0216042826d005a434c3418bbe841b333c106408586760212261c35511e225da19dc02d1ee2513c341802d213201f423689a1005a42dc19d860315990cee01e934325d102160169001005a0cec0428ea11c8e3cca19dc26d062e09c485443179e0a5e5c7d44085adba3dc2016c085062e2964261802d16b906f63749222805b06f401693b1067617c2261c6ed06760c5c0de8085005a130c86d94cb0dd2057c87485ed17c9130ea0493b121350cee0428d95062f0cec18b85f286771b7c016833b037a502428e448f8dda3c2219dc3170cb506f636f80850676016c24784c3284e06f2291c687136906f629181bd2179148e19d8085159209b4a9181bd04bf1b4c85f41bd8dbe1f740de808504be1a4c4d8873921cd06f6042833b037a21ec4cd41bd810a097c34989b1067619c40af848f098655cc27d85232e8a1744a84930f0c5a57ec44687fb0379148eb1b833b86760c5c243852306760c5c0168cb50959153e3748f208a470c5c19d86ac890f1b7c78e433b8676021424387e30a3b0c5c76b433b8a9e097e28e825f0f5e148c042425f8a3a034c18b8085005a097c78c884d0bbe26c414b86d31e761a0c3748f3d0ede0cec79b45df810a0c5c9e28f0684bf147418b86db04be3c74236831713420c5c36d80850bbe23f478f45df862e1b6c042816f09860a0433d80bf10661ff497d86371e35097e18b851d08da268418b86db04be12b63698f1e84bf0c5c36d84c30d06097c27392390bbe3c6c2568f2084bf0c5c36d808502de226444b92fb248a4f9405f924d09ba097c5178f1a8a3b217485c80851b2a217418b846d1e32147478e89a1010a130c46b816f0ffd147618b885d1e323adc3d7846d13420c5c04284c307a202c446b8f1f0002225c28e976290bb021442e86711122121c3f193f091231ebc42e8487010a19c44cd887b1276180c6cc8da8837b06f4a6b485d8db61ebc04283171d7a217444c92fb2e1a552242ec317090e02143f18f392e8a0f442ed85e510ba3cea431c6ed2125088e1118bd28db75a740424671a996021218bc6df062d12362858464862f1b4c0428863013a22444d88317010a218c44893f1091a4c34449463791325c8c36d448d891a218c4488671215e0214261863721b519c6431809d1122401c2468061010a283c01688631126224426190db21c206c42f088d714f641e444b88a103124914416924d09420ac43384893810a218c04e8891136242f2338c24b2de210642ae81cb025e19c2448c02d0b1a224c448854f217d224e4498891048a0212449c891013a02148048907217d224665a802c863f0c7c6f9463784fa18da431c86329e616340164877aaa24a1a431c7dd117a1f743d7807b005a1234376918d10c640b403088ab141e24ba431ce1f0c5e20662bc85772c1e1dda3eec7af289e153e243854f01091bf637686fc8f93584c21081890f920bb23d7c6ed212a1bb4042969d213518d62838716810b1b4c04286348f13283c7f443c58dbe3dda042c6df078a02147bb43c5805a32d41e2478185421a92379c5812ef9199634186bc8bd31e5447445ab8dda1ba474c884b1d5513063698f60878b02141e243d58da63f921e2c6ed1ed10eee343881884571a14b41402d810a08ac0168f66870b1ba47d141c18dda3e42016c22b091a021401686df1c9e0e141dd81c1078a3fbc7f48fe307aa11aa1e2c3bb005a501c3f99245070a493415884c3091a2214afd862d045602141e286830d8213747ba43c5805a393c11580850982021401694071c9e08ac1dd8feb03823f943f99245070a52640c4848d09862214aa685190bd2) (q (ReplayFast.packedGroup 6 0xc2ce857509ba00b485480151ee2059cba0817d123204f44c0898705e60bfca5c898f10a60e944c54065807e421a001c02d215222d400a82db08da05f400182c709c20274a5c839d00ca00ce34180330d3d019685484a313420e346034003805a40040168f71005a42a40b3974121a214044ef8003272d005600a87ef00ca1b6a00ac063005a005406f857b0c5e400209ec3390e6a169206fc02d213200b4843868300ca005406f86db01661674016846d200218bc2bc851d21520e7c238813d046639a47359123089e0e3412a84228a3b4cc4152804d04aa1a4c4d084a31a9d13360b18bc4827b11b401680df00ca005436d900108e208cc8548283099a37f46fd844f25be09544d084a3027a2f240628c68899b11b401680df00ca005436d9001215211c401d968b114a207a238c62f0af20e7c8548d5b1ab23b94227838d04aa1a4c211c9a103b7128c63e413d84aa1a4c28e40df802a0194016868301be02cc022859d266204848109057261a42a41389015207e0734b4595a124b9037e016846d1f32037c9868fbe802b00b400a9098810b09c4238401581a60194016846d010a188400a82550d2604f40bb8107267e147209ec02d0d263e647ec8ea10076124465740158af600b498686db008a05dc2af92cf215209c400a802d08da45347da8422802b00b400a8043216d00560308449027a526440581cd05660054b79810b29ed04f6030844903124a84085893c810b034c0168683027a095434980850b3a02cc0818920810b00b409e869304aa034c0d281071622064c042413d80ca00b4341930d03b616740598f991f7e09bc09e41db80ca00b40ed91231fb2011419d9331101642a440e883f12a5076e34181db04da1a8a0edc065261a076c3a5802d1f3204f47df41db805a064ca4c880b103a4c3485484cd221e076c0b1833c899b00b409e8471899a43ca09ec0430e71019609e806300ca00b498690b680cb1b1409e806300ca192c01684710d0619c4854816d09121e36a01875f8c061dda338c7810c062c5c020802d0ce2503c83946c5827a018c032864b08e216bc33fc62f0af21ddc30a861b1729182e15086a288e300b42368fb508e24f148104471805a384403380410b1218bc3c6857b22ce43cc26595cf02c257cc3fe8a632806002492188852c8e182c3028471067a1d7c42f4655854e548a325cb4300c91416533968a827b00b484c8505050a04f4031802d0c963c5c6ac8d5b26e61bac79a464b81720424282828503ae018c236823304aa147402d802d0a1e124455787f525f637a4b8b94a50beb0584839451d9342251a282c02d1da21414031802d216e4ec4843450589164bcc9dc8b6d0fe9130e6e98dcf0e2d1136a0991c6884f223c0714343842e195214fc68320023dc405a84e1008a03dc25f947d0fb9038e270818901c60a7c2dc432181ee1132031c02d00c6433a09ed6df0be90216267802d1e62448c8b3803b0922233a031c13d005a0214190806300ca50242138343210e3b44839823b09225b52213c32100c6021409e806528120b6c01683431bf2421c01f80bb0ffa491492682b100921a0c016846d03620cec6fe84dd022e4f943609129090a4c64203822103510d0e1908063010a04f4032940900c2133c0168621210e4524868803f16e50cee030802d282637748914321827a0c84042802d06865c5c85b802d09120ceca0182971be10d0e016829b216e0cee341802d09124524aa494030a0a1ff209ec321005a5e647b84085868604f419094090d1e0214016833b215205cca91826d017e20043fb9087280e3b42019c4e1058e1a0cabd9763016a2d4c18b84c311e20d6c1a4803286870c84016809d20010cee41c832180c6019218dc02d207e510c81041e38c1e562209ec68f010a00b409e90a902e6078c33f80bb100221f485b85f5210d078e3478085005a04f4854817300c6019405c846d052e400485b809d091209f40c384a317bd04f6031806505361a3c042802d216e12248a4927e80cb00b484c406380c600b4867406380ca0c8409e8063005a078c18d886f1da10c6e016908683c70184267802d258a180c19d9087046a391c85488fb101620c441f81e305660734bc2831a8643018c36d813d00c2133c01688f310164becb229086827b019403180d305b204f494a858d020d04f603186db005a04f4171c2a12a4504f685481731281019603180650db600b49e290b680cb00b40328489216d01963f7802d216e49ac843406380c6121409e92f500c904f603184891121018e42e806300cb01943478085005a09cc9dc8ed080cb1a3c042802d08da012425092c508ca180c285884d0d0613843178bb72af619443b1949d28d2161a031c85d0d1e0214016806322ca4fcc8e24063805a1a3c042885d106609cc05c86830a3a018c8548173017e2014401884f255a04f48a6823508420194176413d805a21b2031c02d0d1e021442e851d106609cc05c86831126453471e8e39007e08d4b2281cd02de20143fe8803247a213c41a8845110a4ab432581e106420194176842700c5019616c82b105c629cc6b68189292a471a031c1cd07464d5c1768263094e1a0420c841b071611cc1f3806500c605fc1a1813d0d89224e016868f010a2174436d3f3210d147628e86eb22d92176341885d0c3a1a7a42ec02d219e) (ReplayFast.packedGroup 6 0x2cc98b856528da01bc42e8b27290a114445188a522265e048e748a5914220b444b81930bb6277c0e49103084243e242ec471005601ec3ab868301664c5c2b2946d00de18844528451890a4b0c28c885d032616d445f88c5251220c441686ed0bb644d4849918702e23eec0e486610cde0f0422848a5805651b4238807b0eae18844518897111e1a0c05993170aca01bc24f92c30a3221742dac4c90326176c2da48a390e6228a42ec6ed23111d5e34180b3262e011426c84b50eae1ffe26c849d08f6101a3abc68301664c5c02284d900de127428ad2c300f214b43d744b5ab22127423d9468805711c401587c1096a14543ab885d1072124c3ff900f201921763e0885c912713142ed89631ce2121428c92c290bb124c3ff900d114a40423ffc49311d11d5e28a84b508e25214449451588e2521425a85151072217447b45158ffe12d4238802b0f8222f480e9013208640e4467803f098a176caf9828b100a003c4b388350cc219bc0f244b5896a145434184930ead23a60b0878c916b124c264860f2e66548a25ac471290a12d238cc5ed0f6112d6238802b0f8214540d28493096a20e408287191f3a064c24f8b1c8e33124c021860f0dda1c6225ac493116a3e747be8f9312c6058c25a48b58926010c307953d1092220443c8f89215a21149218699aa4609b4254451588e25214474450d88e213643e085750f3e178c4e9959110ba145428686130d3205f438b88b5123123a6238802b0f8206943ff8683117a23a441c81052106132401f88f30316058448e940d01764c5c00487fd0aca51d2479c6ed21f123a623884d900561ffc3e081a5117a23a424296270c7623cc46790ef02c2450c05f48f389b211ec3e0807b0ffa200c95686e911e605844ef91db02fa38c2479c7c100f6440c88991170326176c2f68e1d08321ec2474c4c90f8223e437688e91072462487c957f11e523e6264915121de064c479c96302c229da474c7c100f61bb446792fb113256e44b186e90ba2444c8c491db093e062ca918b1d05fe1ec2467c03f17525ca405d48bda61a00aa45ac1050f2a548c17994b88fff00ac0f6d30d1ed900ae2389485005607b445a8041117a408c3ff9058917b0104aae880125f621f444c84930c9e5c7a45ac1ed0056224e7a788911eb9215e021881e805711c4a4281ed00563d5480e904120860b4e01f84c510ad00ae42e802a83db11c4a4281ed05a6224c2648493116a45bc0c989632e1629da45ac4930082183c42490d8914b05b4b5b48939f363f84448c0430fff183c249884885a707b4238967909b2127c24988731132225c43d89d52a7a3e720f6c4710ffe2174a4282d3239e3f048a7889103da00fc0c984c9281a002c330866f29a922467e0803f0bb613243cb42d389921364037849f2586146429682d302de523c8a8803f10af53ec0588805106a5dea169c06f2586146426c847b00f2132403d86831f86064c0e188c50dd2204c3768fc92b1e3e94158829b05a6215a437d45b09051ffe23894850ffd21b615894b88fff13244368f73005646ac8e7914f051605b40c985db007e259ca0686610cde4f02015c471093e136423d807900f60ed408f87ff005617fa436c07b08e2136403785e110de127c961847b0a3221b40b7948f22a2274c1da8533030e06945a690f490db21b47ca486f899211c426c886f02de00fc05d80b10ffa12144ea90ad05161d2a437c5e100f611c426c806f093e4b0c28c886d1f663f0c0b8819313aa24c4413882f112e22cc00580010392258c7dd83c1077a19bc0f0486d893e11ec4e983b50a66047c0c381a5169a2eec0c98f8890bb2174238485f839a09e44b38661282d217624f806f2586274c41c8539020a4da2426c81f215920ce2808ba8903f124c4d6864e8fff01bc24f92c30a4a14b426c847b00f601244e983b50a66045401a849d00f61364341957b0fde060c4c984e513311fbe18b95908fbb5e9c42447398bca176c8fb447188e21b6e00190c28ce31bb489b447180061b6c00190c300063ffc41c847100064212238c471000651b42ee8739007e02f440287fd10022114921887d0c9e1d2c338930d221a12a48d4474b807e02f4402883509924ac40584471800651b42ee80030e7200fc05e880510024bec41a887d1132193c95880b710e6258c379930d08e11bce05b91ed0de646ea39cc00328da3dba39ac0450abd09be137913704e24512137c27704de424a36dc6ed212d1b1640287fd108a490c25446718ffa490c4028845223612a48d6464b8dd23f522eec5dd1f2e09f48a245dd84f234f22e3c683262e1bfc34f44f38ffe161c27996428a3b0af47d14501900221f432744778dda3e9a238c5e32379108e47886be867712749b4932b00f2496a19cc18509662462113c4c50992413a031c24b008e089c4fd40158af618ba001c0152f32005465a80150d065a4c031802d00063dc218dc5dd1c25000e00180b70d0615ec317859d005a5d04b8b8339204200fc18d80c110021fdca03930d1d750ce601683390ffa0194060433980c200b4922941321a1000e031802d2152000c7c290f3051600fc00a8683116a03043fe88010fee0ce480a809d280e3b9219cc885248a133c030833b2932493426e857503120ac4360862d08ee14642e340038006018a06fd5af018200fc8a640038d06)))) (q (q (ReplayFast.packedGroup 6 0x7a42c7919283d3000c37986830c423c9c827823b093250f40b986ae8137000c04d8f03205e03dc8c8409b8006026c3418f25209a048602a823b09324f1c1459693235903de02a802a8137000c04d84991d9d026e2e984c5007e1e5a018cf571f9a3a7c02a84c91a6a00ac3f9864b1f9e49149aa8116805734d424c8314804f000c015809d0062009c190804502425cfcbcb80f704da0a94854809b290e456204dd2d305624ebc0c4815f01ee0114a43911908ae478a013c031210e026c11c93f50136009c01580b5261a178c00a8031013a443c8e39185229a05840c6803f050a08d406088050ffa20d4921942f001e4d1c3bb4027813608e4013803127ea421a04dc0311ee1009e018908703da08e4142803f044a07a4018809b0182200c93c8253290a1bac013425384a6433a013c02b03d236c4018806909c202d43418e69238e482cac893d7004e274c30982131b9614cc3b187d084a7353427d89d3216d08e6018802b013a4262112c1ed03d200c401584e10d0611448e2914d0d06138422888510d061384228809d230a08d4142803f02de0304402884f0dd64734473880324f24ab441a8e3b1b6201a42eb8d4d0f9213ec854849f122652d496180790c06149429683610e9e10d464487d306f21cda0f6c02b03d236c40188069013a138405a86831b063f5c7df89d32b2212743f793d7004e0ae429c8dcb0a1614cca32807915363e147ec87690ec6094c16a837f02ca175c0bf83e70faa10a460941e98db600c601580310dda027483f403180560274001803106420114090973f2f2e4ebc07b815f054a062432b848503d249ac04e9093013a54f443c9243290e4644b7090fa83d31bb407b8045290e027432b84a1230500c6015809d016a07a40f6803f044a0a7c01f860f0926500c424803102c2178c88042258dda08e401581e900d2127c961852d00f21384b1394851b6201ec04e86830dfa239c1b081a70e9e29cc35d96c700d2027427080b50d06089402487af27ad0cee43480ee85a7121491c41ed847252140f6802b047207a4249953d0dda21f444d8879111e01a404e8f7f11263eb20f6c239290a00ac0f4823905a607b47b942d38dda1624034809d09c202d43418fa513a64f5c01384ef0b0e1d8c37e8dcb2f490ae602487fe853f1404b224239800600ac376809d212d07a6015800303d20a7ca428015013a010c249864f1106201c9358238853f07a401580150086193c441887d100e226c3768493013a5a8ca7d8493013a52ba11cd1912aba3e9a0f4c62100560274270868303d2114400a86ed044b46248c382d31f4907a600186ed00f6027427091831c460ed2042d02122ce021489c405da96a5684b45402b88e201743e0802b01664ffc02284d900de127cb1392c3024a516c592402b88e2017401581e90f8217d47b841e988e252140f4847100ba1f04015822521e63e6481096a722cd08960f4847100ba1f040158043044a3d6480a9057047242a441c90312be6003c6974239a02a415c7ac850525a10896238805d0f8207a4015822510723dc411c96a721a108e687e91231a5e0a140058aa8844b11c4015805d03d242a43e084d900de127c9618519044a5524ba088050ffa211492184a920e508967c28fd909a60e3413b822508d21e0c43641e983d211c402e87c100562e4c41c81050676443c0b08fbe83d3017401581e9053e08e43e3914d0a1a3e6214fc05d0056369c7ac850d207d08e602e81e90bc608e441c8105115608d449082b31466249a11cc47100ba1f04015806f0472228c4e94239a152443c7df91430d8a037a0f4c05d005607a4986914c83d311c402e87c100564c3481f910f1f7e471c01f89df0ffa58c20e7d5c5105d017602e802b219d01762389485039e11c4341805d01664c5c3ab84550dfe53c20e7c02b00ba1cd4854862108e251b405c84d9093e434414f81930bae27544139613213101763ab802b08e212d482a91651fae4524a42805d032647fa02ed1ff09a6183c0218e611cc6136403786832a92500ca0688050ffa2004242800b00be017441a9245111e21f4b1392c301b6117c3168519056209e4361923d03d21e0c11c87290b760ae40e785710add12d623894850eae00ac23884d910ba3e648109167008212d4a7d485d80564004015885d02de3dc242ec7570c1e010c015847109b22174a7d94030ffa12144ea90d090bb00ac7b84757805611c442e83530eae42da42ec02b08e222947df903f229a471426c885c914b11c44e9806f11471274961853908e24da4b62810505fa548a42ec03f29f612d4428d485238d12d645287fc88a302dc03794a7096a4f5a015c4710056114442e946d0dda5214249901b10a240d242ec47110ba1f0401580b30bc6011499884510d064c5c2b2946d0dda124c26490931146440489e818b02c654f443c9245248655c2451c49312c6226444b887b2a7a43b40b189de90bb1144238802b28da2174a4286ed0926228c249978110e6585c87648bd893e4b0a42ec451005651b431086ed10b9229624f89d490bb124c42e88a3a33e214489d485d892621cc44c887b2a7a41fa228c471005651b4228885d261a23da42ed46d00f61d5c47b445180561144986946d0a3d1146238802b00f61d5c0598451054a1cd4a428683262e1bfc352445188e200ac03d87570d06) (q (ReplayFast.packedGroup 6 0xac01980031f2e126409885d30ace070409fc4d9058e48dca5c81890f060c82098c02b006607047ce884b0709032602a81d88067000c064802b0ce200ac00180c90066407c2648055007204c409f915c82631a0c2c790f11c0a1ff49228d7d0562045c3749162806703240158003026200ac0018033229504c601c8495026207a48ae41319096458ca7d816f10064beca01927911325cecb05829b2289032601580c903da04c4112c4c52eb904c6376813100f6381c112409b813654b2112c121226907b606484d9007200ac03d802703da089426285d3093248e44b38899112e226c13692fb248a1fdc70282531afa55e4158822f02020c1a129c6832af640748068317270d089601580c904a612640f684d90d0655ec03d822502424072129c02b03da409424c8225899254020f6c4d9058e48dca5c81890f0612640f685d30ace0c820f6c0312115032601580c9035d04c6376913c819312540158131019207a62629500826300ac24a84d90d0600e401381311fee01540d9c7bd1afa0ac4360863f050e09b40f6413189b21a0cabd807b00ea212cbb182c72a8648dc31f94b9033a51242df94fb02de0d8c40192790dd243dc2f082251bb5032624a80c92cee4092064ce17092a0b6403384d900721aa40698075058e550c91b94b903121784a7d816f016220044019403094a242c3fb92ad0c064de4044933d0392582c6cc81310266016417e90ad244a58641d58c708057009c064802b1da500c626c829e805700ac24c823b03d200ac0d982d50dda08ec24c80c90062009c18a825504a6461a18ac02b03660b5424c80c90062400c26c8683016a0b1c91b94b903121e0c18a93d70aca176c190c4c5149a139a18ac4c5007e344c3cb42d5893200fc4c841b3805600fc16a84c900aa126411d8d35287a32b43fb889b036656e216ac02b019200c401382d5093208ec12a899f062a40cc08193f31666126c82043158476126401580c9006201ec6d886ed06f604848c342d59f0e08ec24c84d90d0655ec03d82d5062a0484820431589b21a0c05a82c7109648dca5c85c127ae24fa16ac4d90d0655ec03d9059239e02d4163976327ae48dc31d856503125a4c6d4881b2256126c071429f858e18bc91b85c129710326015829f01910ae601f8279175e02f214fc2790e9504b61338f0e819304b406480271d5907b608096a8825b00ac11d803f0d0653ec40087f71a6a002ca91869f04da5152064c02b0062009c0f680c90ba60a7a064c5670ba6131401f80c9025a22fa112c2d92806582c14d82ff244a060c5f88c1318120fc435941ed805600c401381ed044a178414fd641056209e401f80bd100a20d44229357094e4ac44b342259b6202d426c8683058e48dc0c4829f0bc2089214fc2c7246e1364a5c80b5007e1a0c42585c10b864f5ca7d95cd1002121443e953d0a9d089601f807b29f605bc3fe88011006490c43e92ad0c9e072478d93d70aca5a4c9bc90ad07561a7c99983171dcd07b62f0802b0062009c1128499007e590415881cd04f22b244b381ed1009089611d8499016a136434182c7297248dc11293d70b825a4c856828b278e002ca2a869e844b0b1c91b97630c7e01d4aa18db103120b1c11d8499007e1aa4bab822510960674a7d87fd1002490c3fb8aaf0dd20024ab79116844b062416c823b0932034c01f807b1c923914a7d816f100a200440187f9106a1fdc956813102662abc0e486e90016016420c91db2c3208942529500844b062411d803f1036444c456874f044a0c1463a826d0cbe0792112c2fd06f21a9c73c8603228648f2015c02b1ee5038e18b85852725032603a82c72a86026e07192368057032404d8031004e126411d802b04aa094c06482250076207c018809b00561a52112c09b0062009c064802b04aa0892129c1090473126c599422580561ba42f0823b0dda3eb485181090bd62ce2015c23b093200ec05a84d90d060b1cbb1802b246e1b0c3168189044a08e49bb860f0dd2220443f88831646177c41a87e5255a1fec00581e70ce62c7c1b4871f2bd223bc4b785e1064e05c41dc81c884733f0c3c886e91f9108969eb85c11ee907b625393668193026c01380c90b563a92064c0310136009c29885670ba613146d8807509b201ec34182c72ec6550c91b86c30c76038c460889d24721ba424284931d56573474e878b0a4a4e0428d409b813607b406484950476183c1ab8b2281933d5407b8fc300aa126493886e90fe63f2492280c9022d07b604d803109b21a0cabd807b03da126411281211eb9089611d803b09b21a0cabd807b09920154abc86e90fe6491406c82b1044a04847f64225822e3dd20f6c09b0932026c91c889b0fee00ec11d95791e950486464849b002e0084203409b804e3a4a018c03100064312018c09b004e00c409086ed0006425a0f1c6ed1e0504860f18121000600cc7c381ec806701ec01941eda37a212c37491c283c700ac090c0031d9d026e0018031004e3a7c23b80031f9a00ac7e7884b0c9500ae2b385d3098a0b1c015849900a648e4aa19231084e225a018c6ed004e000c341803101363c9482681212321026e01380030062026c01f81e300063ffc11d849903d301546a941e380063b8c75c8d9b099234e43fe409b8136000c0f4849303c507a679293bf2099026e00186830136) (ReplayFast.packedGroup 6 0x840188279036635640ec409b900a20d404d41b3807e02f40c2c805106a1a0c34f86032779026e34189a68063009c015825500421a4c0a591851e2e0a1456488050ffa21149228031207e015492540318042009c78b9185050a2b2440087f7100a211441a884f1c7238f401f868f2c820ac417686eb039a52d49ab81e104c6183499e868106ca0e941f7805700b220ac484877902122d02015c0211ee2052c010802700563c5c13c8f2f00623aec01f84d90d0655ec16d80bd01360484798409b8ffa3cbc04d973d1dc9026e16d81d8806300fc3418075058e18bc01892310aca3cc40c4816f29f6175cb4988050ffa200c9bc90a9108a223c956828b1c3a026c1d581cd094e09a2015c2790042052c26c86832af60b6c0158121216d00ae010814b005600fc05e81b304760b6c0138101039e121403c81d91072061408f8af504ae0e1c3358b0c83b31364341957b062e1a7a0e7c03f017a20043fb823b2af240020d9c7fd248a40fc02a844c80571364341957b05b6008405a9763058e18ec91b94b9031210543c181b3090a573428c85c30252069c0e791c52c9a0cfc01541cf81c64f5a015d1c50056471a0e0c2772f39010e02181cd0dee0e34215414b80423dc47c3802700423b42096c77304ba10940c48e7b079d00ae2b385d70b6d00860018021025a00ac0a5914b1c1601ec374937322c5052e0018021004e04b4779802b0ce23e5c41c85dd050e407c05a80150bc643c4355915c825b008409681c1004e00840968e97093235ec015807b00663d3c02a814b248a225c0cb8f9500523e749b9851c832f00f43de414b804e00840968e9700f600ac0198f4f00aa1f047be93b32b5a3e741588130825b00ac0108027025a194c3e080271dba352403d883900663bbc758816702963bc401497251df2578c05f414b804e1f0476e88391dde059c249878c825b0084015814b025a1364341957b0dda44d403d822e82970d5c26c86832af601ec0198ac90ffa4bec9228899029600a40cb8d7d05621b0431d81cf003251720cbc49900f6409415e93732055052e096807b00661f0480e90ef1afa56dc158813122a104b61ab84991592200443e875f12750086013819700063b3c0138021032e14c40cb8027004201ec01580331d22132441c8e9b0f823a5469b812d1d3a073413b838d00523a940ca857303b20ac41318843108a2084408814b001203720ecc7c11d2a20e474d807b09b20e3469b86830d8252e431d839d039e4c7c4d741cf8d064ffc34f8619260100a641c86830bc615d43bb813100521864309965305a904b60cb8027004201ec01580331d221f04021864f110221e44229243004e20e474d86991d29008615c802b0f8213640cb807b004e076409681030042073c24785e30aea24e4356829f0f3e178c01485750d061ddc35184610c32184c2d2863507b657c214fc279054e24920e7c7c109b2073c262803f00f61a0cabd86a30d3e09b405e89670ffa17442ec86ad0c32184c3a8930113be057c2d1422fa6e61bf2010c4d900f60a7c11785e30aea00a4010976b0bce14a456085c52b361e5431a429f898a09e42a8422fa7e63c22096c1d9007e00ac3e084d9032e01ec0138839045e04b4b92829f098a1364341957b10721f0403d80bd12ce1ff42ec82ff062a1d446d289de862b4dcc77542ff9d6e3b84aef8f0e825b1364341957b0f82178c2ba8777026200a41589653025a186430982d5abe218d2096c12d1dc10a7e341957b00f63c6c37493731e8508be41c803f116a193c7578eb51106201c37a41d98056065c03d80270066196a0e7c6ed1dbd065e0cb800303b23dba0cbc499039e131401587c103b200ec013829f045e065c12a81030c6e2ccc24d82d4832f08bc14f81cf0056076426c86832af620e416c84c50f8200ec03d86a904760b549b982ff057a226444d881d106220fc3fb95791a6a35cc6b78f531e9a002c004805700b215cc1c6814b032e09dc0f0826306464a3a17fcf632f063e3a16acf552f063e0a117c02b1b6201ec31785790aee08bc01581d9053e01ec0198694853f076401d829f05aa1bb443a8f50853f0764015807b004e00cc31b860f06ae2cd20e7c499053e07640158027039e095408186371242178c7d6896b1eb9073e01d807b107208ec0e784c900aa00ecabc87f3248a036415881311ee9073e3e08f5d1ea63d343bb8131039a09dc1c686030562073c0f242d5807620e411d93770c1e220443288351ea609dc37b429f83b200ac03d80b51b6218bc01985e30af215dc7d6829f045e3f0a14fc49924d506ce11d81b2845f51943f641d9893208ec13c81b38ebe4f049e341318bc600a426c86832af652e436087950c765dac31a40d780aa035c0c488e480671364341957b016a01d4bb182c70c5e550c31d92370aee16b434f87b50e561a8c17f95a28057009c0158ec7005600cc09881b322de08bc81141b3805600cc4ab802b00663854001915b00f606cc090914e836700ac0198131204601547cd80390006456c26c80270d0606ca098c02b00663e6c098849912c6226497d970b264104c6015803312ae00cc015916f10961ba48ba4033805600cc0988f4f045e0762129c499047108be02a81ed8932283a0ecc0031f2e3e747a78d7b00f607640908f9483b3015401e87bd2b5a0ac408b83848263))) (q (ReplayFast.packedGroup 6 0x5a2070c0e1018f42644b59000806700548548027004200a4bcc869304aa1a0cb0380b30bc64ffc21e8033227243cc138838d00bb319c06384cc8067548c01080b327fe1a0c0149607087a005485480272f321a4c12a90b700661c043898dfb0c4e183c1c68c808067125c00a90a90d0600a4b0392df004202cc01485e30d06581c0638015004e5e64349825500ba00ca063c07509b202cc06280c701e203bc19d801d0252562c0ea405d802a009c01080292f321a4c12a81e11b6201d4718924f0a6a566a019c075016601e4b0495cd1792075409280c7006900a601380151da200a401080b327fe0a946e04029802a421c0108033004e0174026811700520a1208bc0330052017403a802116260054013869304aa045c0d981810ac2078208bc0750042013405982a6806700a408b805d05b61a0c26c802106ba02cc01993fe80bb0054014805d215105a602a84d32af2202406c405d802a009c02e4117804202cc9ff85830b0a00548548027005201d46d8805d1626126ca15405d8d260174070c497216d01760e6827701c249ac85b4029af32008200ac05d000642140108683169e0174010802700065e640f1800300ba008405980290bc6005401d979904761bb424c9193195e40ba00ac0212f3208ec24c86ed004218bc0148015087a009c12a805d00f6000c711909321f6113c1c681da80bb0084723805d004200a4bcc86832c0e02cc2f18027022e3be476e8eed0e663bba08bc05d0932008405986830052581cbcc85e30dda424c89e90ed01ef258cad2968a80bb0084014802700ba02cc2f197990dda3c244488aa51e0101760108e47004200a4552802101661a0c014960700765e642f187772a46180c136823b166a1bb484990f900ba462206fc769073500a6a91802900420a740d74033a8d24d92014c0211c8e00cc0148003004e0084bcc81e28053008400180270066045c06f86210166085c014829f10c609544d084a301ee05a40b58233050631a20b5c03b10ea460a0b4c26d073e073a07bd03d205e183c1198283166900a634180b309ba00a425f40df822e00cc0108027000603dc06f91911a86413206fc1691b3e09b412a82270bc2041c06f860302d64ef206fc3a92bba0bec06f4169807626840b4896b24d640f207bc0030066045c07b91ed209a00ec24c84bc81ef008414e9387000600cc08b80f70c06089c2f0890d02d720d444f89f081ef46b481d80f72159045e010862f022e188421e800300661974137802703b23c947888ee3071a05ac7818255046a0af20ecc1d9004218bc08b8621087a000c019865d04de009c0e7c6ed039d07660198003214d073e1679190822f045c010865d09c200cc01380030d0608bc7928f271e06355478881d900f6073a117c0210cba00cc0138003045e0ae416a911b23221ccc8f642d58c5e0ae421e865d04de1bb4167d0fb02d60e3412a823b057b2f1459780c518cd0ae632e8862845f045c00180330042197427086830dda01ec71191912126464c0e7c31702e257742299290822f000c01980210cba009c08b81cf1e4e3c0c78881d98e663b8a0e7c0030066008432e803b0dda05a68c89183103e464a08bc0030066008432e802703c600ec01980210c5e1614001865d04de009c34182551342128c08b8169046610844bf8c691666321c47380c507ba30ac5e48c7b075e31f20b4c83b2305045e8d6884d235100ce019811700f6073a08bc1690066008401381d9053e045a0ecc07b03b2045a0eec07503b9061634188e725b105a6010807501664ffc0b48185009a08ba0c2c169030907766bf853b090505a66d884d900f600843418169022f009c08b803310521bb478088571e11052e0c080ce822f008401981dd029601ec37e84d90d0655ec05993ff0afa085c08b87910d7a2f0431d82cd0e2e10145d987d2854f4ffc117c49b09b214520a5c027004200cc0a581dd045e0a7e0268285820e253a117c14b030b061401041dd83ba2a540ee802101664ffc0a58075009a08bc26c87630d062f042ff87af0256098e24d95cc845f136427941e1888210a45e341dd806600840a5807b030a073e37e81b3804202cc26c86830f22199431d83430d3e1cacbd741858166171a0b4c31726c9052e03d81d9004202cc9ff8dc1006609b43bb8603064a147a06fcb65167207745cc4033804202cc9ff8029853a3702010c021210e00840018029218500c669693fe80572d145a383a5169100a601480211ee100a60158021004e00a441c869304aa00c4019810310721364341835d05b624849ff85770af2026e34194650d3d00ce018802b005220e46d8862f006609b46268b70806700fc05e8027004200fc01488390d26026a018c14b004200ac3e0910f02c2052c01080291072461414280271e2e061406f40298caa00c401090a900561f0426c80270d060b6cabd8033005205a4145803f04763aec7728f3102ce0b3a0b4c02100561f04019907321520a2c01f81670182201441a94b50263180c3f6403385b600ac018802121520a2c3e0814b004e3c5c887903f02ce073406f87fd2492277c1588131238d00c601090a9051600ac01380330d26009c01982550062009c084803385b600ca015c02100563dc2018c2a7165100ae013802b00421a4c13c81b31e5e00c47728169007e026c0604031804e) (q (ReplayFast.packedGroup 6 0x22c4083861b054207e40ff82052602025409393fe812f008404b80310d06045c34f409f813e4ffa08bc015022e180430d930127fe18bc0598105013f10a449a4097806200842c480150c021a0c34783a305421e04b25861b0212027c980809727fd027e3a08743036a1b2c73a409783ae027c4a68935012e07ec496872506ca0c42093c2eb2125045e26c86832af5038626c806f03aa127c03c941a815b06742ae40a185c6005204fc925126a248404b82e52145025e0d488df0141008600a82e3004100c665a80148043005404b861b0042500430084d90d060b6cabd80310301025e010801505464e1a010c4d9002a025c0238021013e01bc98e8545093e11f204fc021012e047c0c3849f161a19ac580402189b2025c03781d5002a027c0108683020a02d42d7822f01c201e4a2980ac81c3127c04b40ad89b201bc0ea8047015a4b0c0f7812b29c10296023843b257234c2050d6511291025e0c38015012e027c30d80a10fce1a0c26c802105b600a40f180a501c205045b383cb1689038657d80e115ed0296849811f0149045600d93cc814b2bdc1738af4814300840f180970366047c052402992e60dfc014409789b21a0cabd8015013e186c30e86030042180413681f903e607fc1008117006208140f184b301424ffc04b81150fd600d403a83c315f62bf423c8127035e2c0208ac4f705d20452018c0b70061045e03d8d871b06356424b93ec814b2bfc58783c115ed028e59683b71681028605b8338813f028c050809f022e029408f8187160219845844117814601bc00a8047013e4dba04bc787012e424a050c09f002a0284051402b839e00aa051c09f00421364341811f030e0b6c584811712e600a41c3865f16190286023931c813f028c0f1806f01424b0c2a2809f030e047c33341eb8fae1f6c3c98388814707ac01081e3020a01bc05192c309b2589c00a824d0d0616bc117956a835f06bc8544235824a00d2119cc19182e1e9460a41eb802a078c023806f03d508be26c802f2711081691296750c5507ae24f80ac83c7008408441e198462ffc6084097812e2fec60183ab17f906d65be81b516f62de20edcb850f4a2e220ecc19b255507563a388ea839f073c1d695bc839f2d7c1dc8b688367218c85441ad97820b3436140958e1e02541d583bd16bd045e584866315e900a656d802904b1031e57d8afd161e2bfc04b87590c9900be20a84110d8500a691983288043061c014802f004100a626c82c500521f3491b402f823e0054017806f013a06b400a802f0496026e363816a805f005414b86a70c3607ec01787e7060a0b1c080402189b21a0cabd82db002a0a5c04d861b00421074a298015013a1dea010c11f004242a400a829709b2045cb1982c72972489406341af8932124c787416b979e19b461a402798122f8c1d38c12804305aca42816b002a026c30d802700420b6c300868302020ce41a1416b802a026c30d802709b2008401486832af60a5c0b582db083a514c3bd41adadde1c420b5c1a5030612cc00a8101005e2bcc08b90ad03263fea04dd3b7002900a600a82970052026c1258100804f188401341698a52173a09fcd0505921ecc3db8d06804f008400a802702465bbc017877b0201048e14b86a6805f0a5c30d81fb0fce0c32013c187023e00bc01084d90d0655ec16d8015052e180408b80470496009a08bc015052e040417a8afb01c30f1c587409b858a045a03fc4192ed232c2017c0b70042005414b940900fe026c037824b030e00bc3bd96ef1be60382017c015008e092c26c86832af60b6c14b8601004f584410382050c3600bc696815716b2127c0134117a9721024182409b9d6a3a6c78796791e2501fe85685db0042000c03e84990202047c0c38b01160e17bc29d85470aa615543d18b0516062c34a498aed09d20dd408c88ed254a1482014c2c529721024184402789b21a0cabd8027058a1f32013ce7d282a4b0a010c015052e136405a80752c660b1c91b94b9082a489401384b3030600840d3807f024604a407095cd090a031c04e90ad00523c4a010c01509b20b1ca5c9225246e4c5414b82db2e22212c0cf85bf060a07ac3f48021013642ca03fc027002a0a5c0c184b309b20b1ca5c9225246e1054b198075016a069c091807f018e03862d886a6818f0efc18081eb01370ecc372912c80ff0b1c91b84d9297210540d381292b9a121485680291f6e1aac88240298ba6159c09f4027802a136416394b9244a48dc98a82970d0655ec16d819d115a0924182843903d617bc013811f030e01fc6184027a166008608f818709e9005600a80032186008401480b327fe15e43419607004e0a940bd86a5010b00cc1d0805d80660d1c20192bf07d900ce1f583e906ee4afa013c015004e008401497990d26095434196070166178c9ff90a900663b947988f0500ba3aec0ca843d25ca310c1598c71144a10440d6964280bb0054854802700663bd401080292f323c1414186832c0e3b9434982550166178c9ff843d25ca0172019c0152152008401497990d06581c05985e30066026c04280290d06136401097990066026c05993ff06ba00542bb8579018e12146e7942a81370084026802901664ffc2bb85791b620c7404d4033802a009c01080292f3202cc2f1803301c21a4c89c914d2042459c01e84970566) (ReplayFast.packedGroup 6 0x28e24d80a2849f1d3c12b4225a7d20c5a055c2e30156093c18a822509363de4165cd7f00ea02d4026891b01f25a5c065945b0596240218cc0f92735089654a822521c50c561278313805a432a127c2e301561b7c001831100ea2aec1898315058e093a18aca951fd1093e24c85e1098a258c44b888f0936093a189c31100060b1ca7e82d3152a4382169c5d3098a1ff497d888f11320b4c1274311805a0bc2055c0ab05c5028e26b847b01450bfe1749160847b0a4411e40ab8156040436f82ff06221324bae8f7886231324bae80030bc201540168fd1093612645078b7f1fd217ac23542ffa012178401682f700063d7ca7e92fb1132000c24d84990dd248e45bf90650bd6417a055c0ab0dbe178417f84c92f02517c242880b2d2e4a2434b430189365a5c94880b32692085c9d640ab85b61b7c055907b000641e2055c02d0156432c178c003219102ae17f80ab00aa12644398a0f11361fdc69a849b21ce4bd417840ab8006015424c8873141e226c3fb8d35211a02ac87042ffa012000c80342f7a0a6000c82840ab8936135c29492912d2e11ec30f850b01550bd626d80750a5a14a419d414b853a052a176d6332a5a5c44b118625250a0822175c03f2c42586a174c49906250b9617284ac85c71b4c17142e58006121a171d0bf05c3000c16ac6df217903166548bed018a2d6a167c1710bae064c3bf9794859b00b47e642cb9b8e00d215ec4c505790b2601690cc846b11f4b148234858b00b47e942bd89925cda137c26f16c10ae6a2e9194856700b4026945d212d0a9e28c8284853f0114bbc428580de22f202fc4d30bae159cb00805f116619dcba9405f8326159cb008171116622ec922888f2ea620b4a09962f01b616e433c81c900be54dc1ff841e85071d14240426f8fb610243e840c989a6032212cc02d23dd093eae696af246d093603784f109da25ec01a423d82e649ec17b422f8d72120a110c56702de175cab6408d91e20884046422b807257e210ec78f0fb107f610e806f0a7204940fe96c4844f1fb49428d7e843f0a5c18c405dab225d9c4e94033853a5a4c6cc964b02f600cc02e9556842709f457c420589aa517a100c29b2d26370439041ffa1a21b5c87141fb82ee15ec59080cf11aa041c950819b01ca164a0a7ccc117d654bc0a78cb319b60ec465d41f9ae0e24020fbc1932216507418d41ef8dd21b440f741f3a8de595a0f7c00321a907ae6d88e5e83c75e443cc8763097d077602095af2a9209b40af86a71b8259aa0edd10b1db1075e5a7817b054a540c38e41cf8a8605ec1528b21020d06ce24a89a88277015409d41af8932259a00fc773003d06b642b8fe48353191c5cb40159662087c00a40df81be18ac05b84be8323138416581f6830b36c4b5e415589ba17a20a0c4950f8904ae2f68748813f1c5404f412789ae0cd2090c5792859045e3a3821280d70d4403540ff8afa14ba073c4db03b9031e42980fe815f185411540ab816e5e8a052c0392d9d028e090936a81431cfc92b409f8e0e141a040c5eb175901b613d92b480d70d6c2d9406984f62182010c22723ca134c825401585c22d6a001c0030042055400a4029983a1984a5d401f82e64de200ac021002a1a0c00f84dd00d200a43c88c0d0ca22e4409181ad0bd60612034c01f12b600a6341869f002a01a400f80150c2a186c01080030d06548c14b8343035200a2034c1f92a45007e341801f0d3d00c6914811f02d5007e00a8081008e548c01086830c2a186c0f9801f00da00c405a84e100d219fc31780352af601ac328406d86aa102420284228063005430e9523052e0a8404081ff03f20a8c0d9801f0062185404f810501420d3402380a5025601b412782cd0d7e48940c880a2814302bc5c38b6325720ec42018b6a813f005402380210006121408b810501565a241278409080a1afa00fd523002a07cc30d86150102011c01880210d0622c400f80b509c201a433f862f0ca200d4035c7631a5a13dc2c3401faa4600541518297054206cc0ff803103ae1a3c0358105012a48943eb87d30aa6007a035c0311162548c00a81f90102011c14b82a3090a041405580af2d1201b403581eb0f26155c3e94081802a548c14b868301024be434f40818d061a7c06380150042027ca9182a1052e0a8c01880030d06180c30a861d0c3607fc10084a30366028405a84e10cfe18bcabd86510ec634b42c384f70f96323407380808143128c0818b33170e2d8c05083c928064acc09340c78d061a7c01888b1002a008404f952305420a5c15187a303ae1a3c30a861d0c3607fc0a0867f0c5e34b421e8109030612cc06341418946040c0d9801f244a0252095c5590e9e4d02093cfa72806460a018c0310042000c01486eb0dfa463a08bd3371c6d028678a823d2305007e5c38b6317122dd43aa87ab003d027e24292f51341025e0ed8b8680531b2c8f5402185b6025c018802900de008426c80150d0619fca918c0d05460a8408280a4812f00840148097093e1c6204bc097097602cc05a80a10062041404f40978d06005426c8021005201bc0ea8819262d00a600a8683012e32d40148345069e182c21d4029802a008404b8cb50c021364341867f0eee55ec6068029020e0b8c30d930108764ffc1c19654812f0b6c01880210f82005430084d90d06025c33f87772a46))))) (q (q (q (ReplayFast.packedGroup 6 0x7b48179703005a40bc80d8255093208ec11c41ed83b600640168253009e3ee4a2e81ec84a70064081825300aa1b4c174914084a700b400c8fa707f2095412941eda76246520edc0190156068c0018cca834702ac00c86f8814f0e140d1402984ee508a00cc02905ca00a41a7802901560064026945d04be172200cc029068e0b6c05580291da6006405381db016a136c6d881ec83b7029c7608d3b0dae1c8a053c49b0a1e1fb4729930503b635fcae6852d01c64e3c996929f246e0d241aa80a7034e15eca52942d087e04fc7a486cd1e8d076e19f8ec080330b6c01480ab1da6132436f82cd0936517428787ed1ca64c1400b8019006e13e414183390c32184c2d6961d02be02ec3fe92450da6076c7a0433986723d12166cd371d4e4dcc5cd425f80061b7c79c402984be00a416642d58166167410b85e70d1226d42d042cd80060e72014c25f000600a405582cd05a90eb66e180d8859b013436f945d0006436a130c16303162d2ca6f425f8052098412f82cd06320e7636f82e1805a4322130c0290156097c13082cd805a42d2130c2e1005a0b3413082a9005a250c24284c90da647e49d8907111c24212170c02d2189097e01480ab05c2097a1c2c1770bce5d8495d41a38166135c29485750f3e239409d84bf14de10545ec81a306b65c02170c04d28ba17c216fc03b211d00a601482e100520b7c1c2802d000602ac1ce83ab8dbe43221cec2c709c202d40018075093648dc23f839d03b21b7c86d850f0fda4c142bd932d27ae50b42d294a50d6e057c87490af228e0abc3d9814f074f1e9c3d68cd6873b2a5400186df21c21aac83c42df870a00b4014800301560e7416f80030dbe4744822805509325bf450786e92b72475c8ef85d12abd0e761c2802d0052000c055839d074e0eac36f9050875700b401c80030992015448a84992dfa56e43748a0f2e4e47ec8f994ed2ce10e9e1ce850f0006126c7299305074e0ea636f9006874f000c48a86f1228e529409b96710316405a1cec00307e6000c3ae86f0870b0c7401443238dbe089a18ec003078907ae26d80b50aea0eec25f86850bce14a44da8deb0f8500a6014825e8277179caf0402981560b6c09d8029037a00b418e86d303d64dcc190c6e923f90c7601686d305dd0bfe36b8fd4844f00b47e841bd805a172a014c13b016a02ac16d84db1b6200a436f81ed28ba126c3f6850f01c6013c6bf932d246e4e3c1a496f90ac617b40de41f1898e5ad20f6d45d09361fb428784f90c325d92071c49b044d00a616d86df152a36c41ea89ab1b3a136c03a80b5093635fcae6852d0a4a0d449eb802901c60c9431e84631b9614ccb5985d5093200e44b3826d064100a605a84db093636c4ae6852506a24f5c2968d7f0646375c18e8028827702ac09d81f103da00b413041ed80aa00b436f81ed0da647e49d882fe83db00b402a8fd31fa24ec4baa8d411f2d06be3698fd2827702ac09d8e53035e0b6c36980a3243106be0d78e530d9a41720d7ce53035e23f486e41af85b607b472981ae83db394c0518fe2827702ac09d81ed059b00b436690ca83db00b40f682618da6414a0f6c26103e201540f6802d23e647d49d8825122b909860168f6e83e30b3401691f1209a07c447e91ee83e30b340168e5b209a47c4128844322b504ee05582db0dbe04ea0d7c6cd1fc904ee09d81af03e2143ca2e849b0fda4c1400b826103790a0e3a38282837b1b4c0de42618bda50b41c2944a83e35a4c6cc84b10c3207c4a2e849b09f211ec9f441af935606bc36986e9243906be24d8d992d2610dc309868711624e04a3284f908c904ee09d945d09361fb401b804f035e42bc13083a710021fdc1ce8d3f1abd09863698fee835f0af413085d10bda5d445cd8a3f051606ba1d3cba921190e76369906287271b4c1c1c6e920cd07c61c194ea82770af409d8393215d04ee24d92f502760e940f88055073a2b2440087f70da623d21d2c6d320b90e761ea828b0da645ca1c9d2191fc6416c01c8c5c87131a949c681d527d1098630986190a1e0984a8f4385a65a12bc23f438388c211ea1bac5db242504ee7db8f5b1fca04ec7cd41f18da646d2055c1f101560dd41bfc003198d0dd6055897103e307c4055837506ef000c01686df23290dd60f880ab06d300b412bc6d3232d07c605581f104ae0d96001897884af07c4055899683e302ac0f8825706bb000ca27425784ae136c03a80b50936573417a8109009a08d212bc97506ba013426d8db105b6126c12b822525210d76084849b1c590d5e24d823486a31a1c9c1851a83e302ac0f880032d7507c60558995015625d402a82db0932283c05181f0869f0d44016834e86a300b43698f2a869f000c36f8f28815702ac1a380ab0be50d1e36f80031dad0d16264803f10bd0d0eb498d990c324fa219fc6cd1d7d0ce677d83358cfa0e4a194c677057609ec0e68847001a4d6a193d24505764e7c1ec432588f60892165c49b05950c5648084db00ea02d418a40ab8da602aa191c49b2b9a14b46bf8a9509b602d414d8323093635fc91b82bf06410c5618a833a8647069c1aa86432e02375c9eb42258c320892014c49b1afe136c03a9237258e0afc0c3811f271e00a2190d38f2e021a8218ec1a706aa190a18ac35b0252120c171c6432e021dba06fc39b0ece037a12bc49b0919) (ReplayFast.packedGroup 6 0x167c2fc8522814f006402c807700a2020407c9555005a125410a90c8810303e4aac963900ea136ca9689011b5a219c15f80a7053a02040d38129244e4e3c35c86a4814f03e4a9682b12c72555424a86d3033e439a040c0f92a5a0afc03a80b50b21014603b8059003200f424a82db00a2000c040802d014e229c05587392b8e226497d887b08ba180c06b954902da366485340d7805a000c17f8fd28157000c453802d01563f3c6c081410c06351a053c081000603dc09286d30e36029c37480d6814f125405341259b62000c05584c7098a3e1c5d1917881ef000c5cd80811b62000c6a3860302821b4c7f540d7898e131491040ab892a08b42e880a7ab8e2dbc0d94081800602d424a857509be12fc04088ff014b179cbb5846f15824fa2040c081005a000c0d74081800636c40f54051805a0eac16d801900b201dc02884950dbe3ddc87086ab0282258c301889925f655240b690af20f2183c84680e90102439c16393150309020624a8963113242bc01e887b08b613ec36b925f21d1014602c802d00a21b7c36986e923f239b48fd405180a201dc26f80590032125416d8db10dbe020436985e7027614a44728415299a04dc531940309f6180c87382c7262a0e04074817d0b4d020636f80590da63fbc09d879108d5014601683ab00321154028807709be02d402c80750dbe3ddc369962328b600d404082c7246e0674092836b014a1ba48bf40a5826e5762040cf8722f901de04080770006263203bc08100ee029400c849508aa02ac14c829501ae029a055c01900b2029403b80810156012cb259649092a40147fd80f71fe9035e65c81408157401c80281c51fed029e3a9905e810301dc05280590032125416d8055014e0a745078ddf01022e8c02590e52c921794a7490768103000c845808121c5029e03b801900aa125450786df21c101de02c80a505b602ac03b8003005a1b4c053905281570b6c00c8059014a01dc14e800308aa179c05381390156035cbd98ba2827305dc5f340d7aed60f32055c02d20e243342f294e880ef00b416d8059014a15d405980ab0bce035c26e8ac105aa0eac2f38575137a51cc03b813a81af00b405390ca815700b416d86a90dbe029c86440a58032125405280ab072e000c15e810101ae04e40a3c9630bb622645b689a88273000c369906081af00f424a828704da28ecba440ab81561b7c06b40ab814a006424a80550dbe1e2400186d3141e3faa052c059003212540558397000623fc1c984950aea11542648055032e4bbc0c481010bce239405284a3036e2dfa055c6df0156035e7af80030981010e11d8277008502ae36f8059003200b436980ab00aa13240cb80d681573f4c001822680b3016409c86df015658e418840ab8dbe00b402c81390032125416d80ab0be2051c45388d7112e0c4ca3790c6828f17c405581470292131c26290e282930a7407c80cf12020624a9682bf00ea136c6d880b3088e0c540ba819902a212fc33a97011afe120c2a0853b2d661784ae38899114255a441690ad04ba43920a3c5f1015612540f890e711ae077c87040ab805a03e424a85f1015605240a3814b215e47e4aa593272239052601680f9088e22a4189814920e2538c46b40ab89be03e40e480f92a5a0afc2f884df01561b4cb11938f1b32439a055c0f912020624a9682b100ea5c3c26f814b171642bc369917d226209dc31485e1041e02aa0e4c04b052a0bb200ec07512020bd419d84830c4a00720e2c6110281068e03a84db12020cec094886f0039067e93b908e828f137c0168495033a34cc2c08901244a02642e785eb0a7614f404b90cc827304e400183a90272000c00c84950992015436f819725de56b40c482b1028e0db450790e0828f1ba48744139931a006409c86d300aa125450790e2827300642f8802d092a1b4cbc089b9219641ec0c496fb0dd243aa071c2432a49020602a889480b3006401e849505b6068c354800303da1b7c1cb80d3058e038c0408139246e06242f0816f29fa5404a0188051002200c16984a5094e21143fb92ad1d063a049bc933d038a0724005805900ae04cc522961904d504e601681e923e502060d186df06220b6c00c81a303da038c24a8003072e138416386df007a36c491b96230312067431f813929f65124a0187fd10064bec1b19243255a49e444c85e12a02072419984a5083229143df8147226657b411c808081c7000c36f819f01c61314909419f8dbe000c24a8397005a47bc16392372d9a13840cf96230c7e512429486e9243617ac9b1929704731d3c2de41ed863a068a0edc56704e9068e00c883d0be2068c24a83f72a01068e24a84c72a01040e13c81cd271656ba071c3752b8e226497d93f12a9102ae44b95c6803300640818f0101c601340558f07005a517478140e38032040c1bf80190206068c0168f031e0202ac0718f068347068c081801906fd068e00c8103005a3c0c78080ab1e0e3c34b81801902063acc2648e99066a3bb2081c01902060d940818019132d040e00c8103034608e40ed41a3820600640f681a2846b0c9411a41038032076c08183772e06000c36f8499227e095446582ab0476126c634410383b6040c00c836901c7038cb2041038032040c15981da8473000c016804d0dbe0ae20f6c02d154a095a081c01906ba076c00c802d0206)) (q (ReplayFast.packedGroup 6 0xbdca4282bc805b033c369813b000604dc067813b00061b4c0a1868f028e40a401682f700ba411c24980411b5e01ec00c9485093e2e8c15e871b2b66035a0a3c05d019e04ec001904709260104307884920c223fc1c141418276000c85041378dda40da067c6ed028602e436980cf01a604ec0018019029601bca42849f283204bc09b814702820914aa48803255a50848714147829604dc00c948502861b4c264813b000605248d28493028d052609d814b026e006406794850da601ec001829701561c6c2498149120904de369813b000604da0a5c143005a1b4c067813b00f6000c02e91c1232e124cb3b829723e202ac19041498286375409d41438dda1b4c00c813b0006050ca3690a082871b4c09d80031ef1035e09d82970032092c001966d040e18943b68c9a819f1bb409d80d70286033c36980032282052c8d240d7819e1b4c0168019290a04ec00180d68287033c369813b00060174376918c819f033c0a4967902850526369813b0006050c0cb814922e648540a5c493029505260a180cf0992067c2498148833f04ec2e884e50459065e067814300821b4c016813b00f6000c00c948522c247c472f85e7040220cc8d84143819e1b4c016813b0006017400c91c122aa52140a191d88293010409d896716de139a067c019027651b4369800300ba3f1c7d080cf1fd606b400c813b28da1b4c001805d019e07bc7f98feb1f8e364c03d8d470c060522067c019027651b43698003019d050609d80030bc2176c90a40958d8e025209dc6ed0dbe427c00c813b1aba2ed40a080190dbe0f1407e885b05c1052e30787dc8293124c3ee41418032357436f900702761b7c00c84c9005a0eac0a4814110fa176c249951a829304ec36f88db211904ee36f805d217904e694b83e30fb104de02e90be80c70b0403141258aea179c5608e20819f5214162405d819e0d7402e411789b22a4431d806f093a0a0c961804901664a44b4b861f049a07f408b40cf80ba000c00c809d05b6033c05c86df027636ac0169051093a01bc03c8139215e04dc1258293283204943749064826f017400186df0032027409d80cf005a414409b9027007e53ec40292fb106a2264a42905f2ef648e209cc01900ba000c09d809d0dbe033c016905100de127496184d9026e17840b78dab01720b6c024813904965064097827d2c9a200c95681cb0832109483281050a4a550429f9591043a4cba09cc01900ba000c09d809d0dbe033c0169051026e409c145948520be04e4110413b803204ec24e80cf00de0174961813709b205bc28c948f0dbe000c0a0d48521c104ee01686df05e2017209bc05d026e006409d824b2d8a01bc24e92c30a72274a09dc05d0006006409b849d261a188c36f801900ba000c037849d05064b0c26c82db00921ba490d81050f264e8209bc02d0032017436f8003261a47ba092c0190ad25bfa082c52d026d033e00c82db013a01740018049019e041407b86df1fc6363c7af84c9024a1364a4282851fd2146429685670b6a064c462893110260034ac786e91caa0ac47f886750d861e4c09bc90301c1049602e80030032041407b8322820b033c00c809d00ba000c082824b2ba61b7c7f190af1ebe05c411384c9290a0a14b628fe90a3204bc0c98764820b033c00c82db00ba000c02481050ed603f4250934f25221a443118229024a163c38289130bee42bc12396d304b21b8c2ea8b9f0ee60b22092c01909424a4434880fd269e1dac16d805d0006012431182290b1e1c1448985f7048e5b4c37185d5024a22bc6de4125805a2e7c8d68771059104160678019013a017400184a10dbe3f8c8578f9f1ebe089c13b84d9290a0a147f4851912622754000882f112e5d3a067d30d0031017600c930d005a006402e80cf013a1b4c06b40cf819e01740de40f781fa5582067c6d3019e1a3c02e80f7005a0bda07bc05d005a035c01680f71fa6178410f834522c103de016801928da035e3769196819f1b4c02e802d05dd0176092805d137e1b54092909b00bb01ec00c8049026e033c00c849d2632180c4e984fb274e017409280d70092041407b86d302761bb48a091a5206e4df44d994610cde22e400088352d2a002c13681e48277057c0b89731216104de092944e81ef1274b4b929100de2a4423e966301ed049609281370032035c09d93a702821b4c90a91730287176c1a24141803202741d2413b826e1b7c4d54125826e006409283d4826f035c36f81370da6006404e807d0276274c9d384fb02820cdc8308279044105062f09517068a45e209dd063243e545c09cc4fb13a504de00c883d024b127407e92912ece5a5a07bc5391535035ea428018819f126cae6852500ea136c05a823508cd006636f80191dae1b4c00180191db1029e398862680331bb400c40a582ee36342bd829d11aa055ca7a840d0736037c37d870b16a902061c6818b0efa202ca6f800b00123a24134407795a2050a015c0b309be0eec0ce88a91a665134079401980325aec00c802a80b3067495d805189be01d4294822f246d00ae00184b68033006401e849505b6016403b805101f25554aac8081014e000c14e946b019e005c0bb802d0156029445387392b8e226443d845d0c064e34077833b073257441a583310056429a052c5750e5e137c05240ab8d4e17b43518dc12f66) (q (ReplayFast.packedGroup 6 0xc041a2818f0391017604780050042034c02e8245046e08e4002858f0d120bbc05b821700060b6c9c096972a8a57742428bdb0c06038416a82d304ee230a070c7750077035c01d824c80bb0014250800300420174ae989f480bb008400282db00ba01262508049016e163c232821728cd032600186dd05d1023e129802112220012031c16114850086010825880bf032412640218042017c001824d0072442c40592fb042202f202fc02100be096400280490942545c27d846480bf001498682528043018c0108245000a023c24d969709f6017c12c910b10164a2412985d70b2a0872047c00305820964129808f0892072202fc07d00060014069823705de094c12c804782e207dc160825d046a017a010c021049a000c0028913008e045c7174047850a1464031800304ea0ba41558931001a0382010c24d00c6011c010408d82ca0872023c35d000a1284948804900060b6cae980f701fa0bbc114808d0e0a091cb698139008d00860d98449004209d403182ab0ace000c09382e880c70014031849b12860912031c0050a1e4c340698245009a0aa40d2833f03aa041c0a280632c960484177839f16320e3410e41d5800a093402683d70006087416082ef00aa008413041c789a65e7c0a0402181a6133c010406d83e204dc308806c831f1124267838480db0e34036414584aa00645884141888e4ce209cc39d06e60a2a093d3450326134c40588bf2932070c15381b2800b000c0024119852e0d4a002c25f000a0b02054c0a90485011656a8244800b0014022927d092e21e492288850dba090c2f587912f360724294812729b612e40c495951ad9023e2b384d3011e442a031c0d3020e034c0659481019a05ec19f81a52c9e018a022c00504b2525c405910a800b093412f8005008a02860e48e1b05810016002944e80c710a458d4005808a001416081c901ae12241ba40478bde17545cf4005808e091416080fd26da057c14a824b088e011411a81c904a6133c33d86070912018c09c82ef0eea09fc34d9293119a23444698005250222143ef887d255a0994add95630ad6116415886310142162c181818f0232071a09cc0fd049619241cc40638cf60724267823904960b6c2b387f1110e1b74ab182430c5a5b4c1838063061902a633d8380808f0b6c1228239016603f4ae981452ab20bbc1bf83a9042e1a244b04045849a097c1608047088a0114054860701722e3c09c828f2d8104e6370814281530114142852d0a32521424f84d900de075416d82592eee094c0548398820b1b740a040a980f217b494b87b0808b0934a2782c1050a14b426c849f2c4e01e4489806f03aa11b41918245008a03f408295270152151409c839881c3134c155867b03263952023d44f0756093416d80b909b2034c023806f0496075424f954112260a1407080792c4e5064296853f02720eb61cc82c08757093442d80fd04890ea6059859c874b1dd401d439d8ee21dd414341498c0e18240a443998dba090a003c4d3043a001cadb427b839a09eca5643978eea20da003c00710150e4e22394b6872302dc2bd84be870b19ec193408184e202021c1c2ff045a02c41778069041d0e0613f877125250dfe16080d7043a01a412c43778c1209ec9de437584f6073428b43738ee60b121b5c29905dd0da601c940e81f7073406b40d18b9a034407d433f83160cfa1b2c4d505762e84140800500020eb21b1c2bb17420a0400296872c990c4617783112b690d4e2c185852c1e542a194c17505dd0c9ea62880b29bd00ee304803b047620da00ec4db0039068e05a81a2861f1354194421389aa0c9a052d4450149059e0b3821283af0c3c0eb411786a6045a04fc70d013d01ae1a4806a869f160cafb412d82e204b21a3c4df07010d1603080551d9d0d061688b14867f064c0fe4339881e4d2a19bc35b0c8655da040c1630101006600c869280cb0064032433580320d02199c01909850ad600c82b4866300642b0421180320842191c01906e50c8600c9148863b00645c9431580320e42189c0192e810c4600c971685ff006490642f78032356a17ac0191cdd0bc600c8e6485df006485442ed80323f72174c0191fb50b9600c8fde85c3006473942d580323cca169c01922d10b3600c91e68593006490342c58032483a160c01921a50af600c919a857300648c242b380324662155c0191fad0a2e00c9200850f00649024283803247fa13ac0191fb109ae00c920a84d300648e4425f803242da12ec0191ba1096600c90d084af006486a42538032433a126c0191da1091600c8f708487006486b42398032374a11ac0191b9908be00c9098845b006490442278032480a110c0192421087e00c910e843b0064839421580324492107c019224d080600c90f283fb006489141f1803244820f6c019225107ae00c8ee483d3006488c41e5803243f20efc01923d1072e00c91e48393006486141c580323c8a0dec01922b106ce00c8fca835f00648f141ad8032463a0cfc0191cb1065e00c91ea829700647824149803245320a3c01922cd050e00c9138828300648b6413b80323bd209bc01922c9035e00c9086819f00647cc40b1803245aa03dc0191f51017600c8d84805b400400cc6d3005a006404e86ed028100b60a186d3019e04ec001868f00ba00648238041092600b482e969d0162) (ReplayFast.packedGroup 6 0x62c01482568033072c03084d500660bbc05282bb005251ec94194bf03160062030c80b107e0184019c0d305b60f5c00d817b053a075c019969506be0d6438292a1024a06aa000c0d705820194000806f00f6000401086d505d901be032800101da001c155829701560b9401086d105d90196032800704a50196a00815f0546012cb25964905de019410e802104ae13540c5945f1016207441f838d057619f403b406581a6008412695d300960a8cb2582d105de59249d8940102be019410781e5043e0ad42108271018a2f2c62481931b720062032d64b0042574c1778257045e135433e808080c702bc0e986152d1e18f4106820880ab103ca9d40538afe1d8425f4047880a104c3eb40118a4e0d3a003c001048a00442d480470396087402a80068023011c03181cb09aa0cd412c821d011a014c1268205121e0154405801105820a7451c4053808e087412c833f00c6072c26a858928da1a44160825f0cee050440988252e5a002415d80dc808f028c03282ef00a6018c0e5823904b209340378193008e00a412f844301ad028e03282ef00a6018c0e5946d01fa0964160856703264b040e4830f10b6035a032c0630d62014c032806f839619f412681c704b101960318a8704bd0156032800d09aa0154032c56d0cee135419384ab00122094b964063845e019434781cb00c60bbc1678007800e0962032c06305de019415e80678d92072a032c1cb0d9e0b3c00382c880c708bc069806310e205d439a81072c09018e0318007039608bc15b84d50042034c0468335067e0694a46880f118208d412e821d04b249042eb81c3001e0024087810d2d6203541b7841b00ca205409a807d020e0d02032d48d101a202c15b92a505ae148431c867d29060b9c10c4063845e1b3c0e5405580224d72029c1cb0d92001e00382c08033063c0f44007800e01540e58019290a1b5415c93cb0359006600c81cb05761354069802105a20014083814b252a24a409d950f180a20fc2b280528033072c15d80d300420b4403e8019000901560e5800528da015412640538cfa0aec26a880b11b20364a3d80db00a607140c484d70a52120cb68804080c314dc1774055800e135412f805505760364405803d101a1fdc43d849712a9001e002802100c20b6ca36800701460b8417b87b9033d006608392950032095459540618396017e36a822e800f110c00282db0146008400382ef04ae072433e82bb28f6202c41f961f01ad001e01081c904ae18cca3d880d11120b6cab184852d2e4e0cb494005848a00060e58001049a017c406888900c20004126800504a6072c0038e5312ca097a002c001000a0932030c8170391017e000824d2516072a020c4d702d100160e5924729f90006010825700020bac06b4001800a094c02080050172034c037849f290a506412c8321025e06e4000941e808307240b7836328f60b04405858d25f6552412f4005800a521412c930d04be0104b53821c8083001424f806f261a097c05c80d305d6316c06b82ef03625062002d30d04be072400280610cfa0aec02084d501a6499c2448633264a019c443888b111a1b4443d93d511ba204c22e95730d6a5634393860509d61cec200400580be115400282571ace08ba02fc25f00be096498681cb290a08bc19081c915ce202c97d825329f602fc03282890b1a0b0202fc22f0042095c12f9795261a202c12992fb2a2e06e4b2684fb00ca0a249ca82c0800f09641268007032a072c26a8062800f001c02f824d03960944100400784b2017c126803900aa072c10e800719ce0b0433e825327620e4c12f405f84b2017c12680390396442c40592fb10f607541b282c083ab077412f850f272a529418880d680bf017c12941cb8042095a0dcd4fb04261ff20d8c44b0a9652920c7c1eb290a07f20c1c6032d19059611d80b0828b142caa2413985fe0f44166412d85da0f440d94127845a0f440e5412184fa09dc0674101854a5e5a07bc4df24a5034636a8256811f02d4111400b8016254202ec0f92ab1004e139803909a2159c9f093c300264e92024c59b0391008600182c10dc208bc02e80b90042000c069804901ee0bbc18e808f01a20484080821505aa062ca7e88050ffa21149218166820302e42c48183063a04041778775161d0486a4281c881a30174010804901ee0bbc05c831d011e000c0d882150522593452481890241023e002800301a2001414880bf100a1ff44229243024e12a40474127800a491409384dd1bba07c40f585e70aea5992093d485261a06bc6ee81f0824306c43fe9245249a0ac41b681178dba07b2068c21505164c3472982d506d20b32047c1f11ca607a2024c05d000a00840018581011e03dc1778049022e034416a82cd29fa232429488051006008c39e886b255a0b1413e812c822f017405c8021009203dc177808f02de16242c08003099e034416a94fd148620140c4886b269636441c582c5084a1dcc13e83ce81a3017405c80d30092040407b82ef011e05bc2c48775030e2c3a024c00500420b6ca4280d1033e0122068c0050942008407b82ef00ba023c00182db01a20bd402440d182de162405c82910eea5934524880510060624435927926960e2c1e781b901a103de010800305820e642f5971480bb023c02e8245000a1624348800305b600841608239043a)))) (q (q (ReplayFast.packedGroup 6 0x11141b0874f01de039ca96953f0e161e843e940ef894606a2075c00101f200ac02b82cb118e2a1c07e82ef0d92089c1d280b081c3000403180d90bd6174407c802b05b6027402b963301e20b1c97680d32a0e5aa4456830b05320de417780eb01c206bc16683a5037903ae25189a1088a0b040a48cf119fe0ef401d40e1800202d422482ef01e222b43a7818909c200ac99f81510fa612fc3c1867501c20b2408d828a81c3038412940638002018c1e883df05c10366000802b2f6603e416d805701de0b2c94688c712b22a1c17780f701b2541c42a80eb01f6180c07e86c9044e02c416f8165072d03f609c800081f757742a6929081d703ac320922d253e09ba075c70b04dd036600080b501f203bc46380f7150e4cfc02697b3013a5b5c06c830b0fb6093cbd6814d0435036600082db057e037408880eb01b103de000809d058610c4bc540ef80025ecc07c82db013a03cc00480ef252e0b0c1858309052a4a72004c00101f203c403584db001103ce00080f900e20664aa18901001103be16d80dd86c24a5c3a787da81b705c42488291123e198c2e640d9800201c40cc80ee819b03dc00040cbabde0b0205ac0b50001031e56a8056818750c4535400b851e00e4a8e923d0016200202cc2a10c3a53449ca403f850200fc304923b00b102de0ce8099244a4d2a053c001014e0722057c589015d02ce00c8244814f2a5400c8028814b05bc02840a389be02d42ba92da811336c43099285066e190c384923706aa0c5c0d3408586b601c443b4081834236da03bc6890c89018603183d105c1006e040824d044209ac0ed81968033000c000801b2aaa0062021c1ef04d5006e002802b0036097c0018257043a010c06b402b803602dc00283a3014a000400283a303f600ac0bb94010af604f4a73801b04be3a1403b95468057000499a857b02ee137c015819d0f9e030c0ac840b00c101de2bd800307464b3c2a385490a6610a422095cd00ee031c6728e6680ef01dc0428ce919da33bc67587a52ded02161e48d011a125bdc334878504ad01de0f082332ded00b626d8db12579006e001800106320062002c0010166001418c804d05de0a94080855f00365774350850b0a261a1c34283328037000c016824d0c3a006c36a80768037000c12b4005803602141778687054a1a940018001000a022caaa80a2810b006c34382ef054a592c04586a48037000405980b705de0a945ee85432c9605ec00d80a7095e12c49c680890109029e05b82ef054a05ecb2580cb07223a1434280a70d4d032e353808505dd0316a8a87a1082603ca004c00507a200240d740b78012094a051c0090daa0aca044c4bf01ca055a002c005044d021e0f78242810721dc03881a70405020604e800080db1d3c585406585160e74036404380ae19f402140639b62067a02fc0b50e59016601f930680af028c1264051ab7e5522004c00104be00240028029016e015c12c84df0b02067425f805101b2072202bc057049a51bc43c937701ba035a02bc6a9088e027414f96dd28e2229c11780d705ba0962014c0050052017a022c589010100a612f800500521a3c2c486a900120274126824500de53f43fe8059010100a636482c0800b002412f800104ae000c1608d5d049a001412287e3091600a40e440058002000ca2782d91aba0934160963915765ab40e48017000a122c06583fd0651002612f80090002095c0018d5d0582513c12682d90052072424587e3048a5ab455d8005002e0ff41b580cc8053000c6ae824d289e0b04b1c8044801308743548009018a0932004c5890052015c12f80db007a15b43548001039202d426d8075092e116c45b947f10f2220c12c9243100e1fecb1194fd0c4a091403181b72c06042c004803524e2012c06b40638002021c03180d680af097c06d803d0d52162401484ff09fa000412e81c9092e03ec04380d700c60914a7e94030ffa200430292430fee0224041823f0462002402b838e80c7125c03a84db047200f403e858900965554a27822f0546018c97f87f50fe621ec040845d2c4651dc3018064810f125c01e9377047649ac43c888306f608bc92187fb048a021c07c80092c7a240207dc25f01b607242c4867d0ada00a409980fd01ae03ec02180fe81fb097c000858901b6072427d80fd05de06041b382452aaa5004a2740ff8002136c01e86a90b12125c9bb860f0476220443c887f106a1f94040927903ce588c2cc862d12de19cc47786d1065503f603a82db01ba0914a7e81f31002096443e95ed090a24ec93e860305820a8436a822f2e22081c6f9832f01fe0e2206ed55500bd036e00080d987a2017a06ac1752961034e16384e12a8603cca838071033625f2051c00101460312068c2672876059a062c001013a006205fc61f12b902be19082448147000c6ae408d848a058410e408184ae0964a37825280f7083c1e881e880ef050c72781ac80df0b04033c1c900060f4412b4065a4565492030c55f01bd00ce07882c7246a58cc2fd8d6c805b01d426d8356800300040164029811a094a010c6c9044d00060338000803303441174005845e231c06b400180020012003c1ef05c9000600082c1000e094c0198019004200a42bd8257259e08bc36c82428053034c00c81cf05de0084014820f0daa0792019c17b05de05dc10e80298042) (q (ReplayFast.packedGroup 6 0xac00682ef0012097c02a8053000200ac07c800d10ce1d6c26d805981a602fa02ac03d052a00ac00682ef01c2015a01ec02b0582000402b82ad04be00f4006800905de125c30380a880a70e742228149174900360008053001a03e455d8175053258aa006c00d00120b94064805380020b6c030805309b601d402a819900b200ac07c82cb02ea035498982c1088a10cc06c4059801a002427140558002014c0068009120203e42714053801a02fc020802b01a501060968000801b0034001803f80120eb2018c6dd0581003600680bc8043000405a84db28ba1fb49eb804f0d190036000803100c200340bc8021001233942bd82db013a112ca5286e71cba143c2a385490a22097cae693e91c4e02fc1c880e5012d00c6000803109b6019c0754031800200340bc92a1004603d4963803127b60242018c00d08961524a5240218002002426f819d0bce0154836400d80020b6c006802109be06742c08061006209249638023002e01c40ae8395011d00c60008581033a0a4c0048031081e00fc0ae8023022a1f3cb4c832d057e1c0cab34031800216040ce84df013201042e780bf0a7a00c4056813e80630004149819d0062014c08a83d3027d014e0008581033a0024a9d815d022a54bc09f403180020b0c2168395082d00860048031050e07bc0104031801a015ca7e87fd00c20b6c065804500b2097a006c001016a002416d800d050e0bc4113813701e6008426d829b0062097c13c80f7152a0a0c2ea81e31bfd00360008009001a06742c0806d01ba0b0c15f805300ea0104a31947680a70004006806d01ba014c071809880a7000405a82c309be0024029879a81c7000405f80dd057e0b0c0ce80610b02137c16d85cf0a5614f41b084330f760bcc0da40dd800216040ce84df001248dc3e780bf004605740ab80ad081e0f6c3dd80990a7a173a036c00101720c541e880a701950036004800d03fe09aa006c00d017a00046d884db05b60a6c036825f0936098c292832506a21a9205ec0bd01a71b7436882fe801b02e400640bf8002002405f8220817b002405e8220819f0004057819d05de4d2c212827d0ee65972030c0610001007e01c81730f52007c16240bf87a2065a010c021051502f636482c4814b530c00040118586037a004c0090bda551c008407981fa1b2470d81de80ef2b541604011848a0044004857b0052097c06382c08053143ca164011801215ec16d8019015650b409592cf04da13ec287860302be097c5c1824480170144169400980020044004819d0bd65dc4037400980120914005825f0022015c014806d05160294169406d888e015c001803129fa1ff4400887d26ee051c1ec80b08063015c7c3813680530004005825f00c6004400482db00ae00a4145800302320a5c24b80f3006248dc0cc819b2e560c14b7f843905de01b40b686fb0306500a014c009001600a2036c39b063e061c0ad4031852e0b6c0018031250a1a9a01fc00103323a3a018c001057e0b0c03a84db01ce120c29680dc805300a4000401180160024000801100520aaa008c05715aa097a005c001001203bcbac803100da00440058057092206cc0d781bd02de08ec01f4011800201b40048031002203bcbac82c700c60b6c1318079246e14642968185252e06243a7824500ae00e414080bd100a20d403b8377026d01de1408057007202f4402883500ee026e1bb814680ef0a0402b8039017a1ff444785670bae52842db406d8002004407782c700c6002416d806d00ea098c03c81d90a5a061494b972b0e9e5bc408e406d8012091400080ef00620044bac8057007201b414181af0922132c98587fd100222143fb94c72bf501b6000975900ae01b4a7e880324f213ec6a6825880db013c232403181de000c1604011800203bcbac80030012015c242849b0022002c169823b0069002e0188281001500c602b81b3019e016c11d80308017000402b800b15921ff4442823b028e04dc0de8a2f00b6132c239867507e9002e02b8281159220043fb88e3037a1824005403585d20a2c166891729f900c601881b304f6033a018caaf25fa5b8a008c00101de126c03b82c709c2018c16d8011006200d421c8249060900d600088ad17a500c600080b5009e0b1c27082db069201cc07181d117a600d430f815325c1004600080b501de018c16d80d3009e126c03b82c709c2002414982fd00220d2403981d117a600d40a681530226047c05f809b0415004600080ef00c60b6c06982fd0526013c24d8077001200c4987868b0d124e045ed8011069e0d8429d806c806323c42fe820b0d8e00c203bc00106aa239c03b96d281df032c07782db00c603dc033800081ef000426d849b04c61494299822508c503be05a800100c6110c077800905b603dc26d849b04c635fc296852506a2089435093d708c607e42c29381033618f406e40f78002049c079800d80ae003417681df062a166c058400d8002015c1e881b3037a00e4a7e867d04761ff440089b710b21fdc006933c81e7000411383d1035d03be000800905b6137c2c081450bd62b0454a80eb068602da075d5ef01f903860e082d281b3000402b825f01f2052406c8497170103665848b77037e06ec5cc855515e1002600080f90056036407080eb01e600240779555000103be000809d0bd6018c16d929701ee) (ReplayFast.packedGroup 6 0x1b2400d800d002e004410a40178002126c6bf82630a4a2a5426d806105b60d44044869e80230004004801b001a2a54364805700720044164400d80121b2402b8039000e003400b82c90022085200bc00100121aa400680070036097c00f801703fa1ff49218805108a01d426d8057007203441778021008a0a0a010c29b05b602ac021401f8012001cae7821c802f097c354806100361ff400b80b500021344004844709b60b6c003867d03e61f7c0f88565097e1a1434389b5285a07bc0f6401b80021b2403740178012015c01c80118cfa0584061400d8016097c00680cb000257b424280750012015c01c80170036004405d88050ffa211492180010c06002426f80570072001c307820101a23664177401b8012015c01c845d1106201c00880ba802f0004af68485001202e400381230c060234a01400d84be002c00f800900f2015c0b0800d00a2008a006c00d100221f414b86a70002002404e80570072180c4d0845c8023002405c800702be02bc0b0945103e10036ae780088017000c0048057001601dc12f400b80022a540e48001001202e4003808d00ae00e400180bb0ffa2214163800d0d7e18b400584b900b6124423a85192e120eb2006c003001a1e4401882c4801b1e441cc400b80020b1c9878011002e002c478800d246d005e00082c7004a0034918400b80020b1c03182db032200441a3800300ae002401c80b9000e002c12480e900360bbc18e8313002e013c060923104be20143fe8189108a490c00e81670429007606380088037002405c80070412082c149837d063a05f40b5400b80020b1c6b68003000e002c08b82148017000402b800900060b1c6b6816100362a54af6825f090a1f8c005401b816a000c00480b900ae006c16682d300b612449e7823b04d236cc01a401b80120a0402b8ac9100a20d402b83770209004600084df058e064403182db06922f4c006c001016a137c25f85c100020b1c36140098166091400080f905b6001c0068011003a136c03a9639120201ac19d8dad001239f491395cd090a006c0d18037009a008402e8001016a097c160844701f201ac0039701029212fc22e856510f20e0c26892f08043000405a80f9003a001c00684db1202002403582db00ea36b473e833b244e58e4171401b816a0004b1c80f9000e006a00ec00101f2231c0008011001a018c07c82db000e007407e821505a613849768abb01e20734004807106c23824017826d053219d4177838d10465a2a00ec0010022003407c8007003a229c013825f251a0a64177838307a20082013c023003e015c013887924ea122c0e44027888e528a011c00101620f440de401d8002003403180f905b6001c04e82c725da007455d402183d201a40de40118002003403180f905b6001c04e82c90022049c16392ed15760dc400ec0f1001201c41b097b72f15004605a800101f2001cb1c80110037012c00e40118002240426d8075067604a4ae684852a5a0ac40a381a324ee013412f400d8002018c07c82db000e137c6f7808100d60d84008800d05de5564afa82990866165c1868379070e111400d807528ee1c2c1d083e48037000404e825b0cb10036000955500220b0406b800d003e0a3402b81cd071a006a00fc001000e01ea006c001051a03e400380572a5a0ac4364820f02c65b2c006401b8a060dda008c0012c72027400d89a10946097c07c84df00d6018c16d82c706e200441778033000e015c00f806506620604bba80e0803f0004b1c809d0036128c03182db058e03e426f806b02aa2aec011803325da02046f7836107521a2432286bf143e024c04f92cb136a1d342ad401b8002018c16d80070b2e179c0514011800203e404e82992d510036417837680130d2ca194007801a00ac01f8009000d00360008011001a0bbc00480570072006c001825f02da02ec40192ad003e06240ce8ad5058a0c6c164401f8002006c001801104be0b1c91b80a08037002412181ef01a50046000801f0022006c0108ab700b213841c8868b2622185c027802708ca346429d91af0665009e2878010804300ac00682ef0242015c122804901ad007e0008067003702d400080110af600ac00682db003600b49ca82ef00ae0914a6c80d72bfe201441a81312779006e00482430002136c006801100ea006c0ec80df00120b1c3e783910d161e74918857b00560bbc35f945d0fda098c02793e7265a3974157812100fe0e9c0af814e803700442bd802080230004008819b00120b6c006802b003e000c030803d0bde00ec17786ef0036136c24d826301be061c97a8525064a118c17d8c008023000400482db001a00ac00f800300c200f42f7803b05de1bbc00d8011246e24040fc82f9030e009a008c001001a006c26d8011246d006e00082db00120034015801f0006018401e803b05de015c079801b0082049c3b98567045500f605a800109be06742c08145269612fc20780b707f60d4201dc0010ba2175404c819d0671007e000800d0056002400f85d1016e175200fc00100560034177800900ae007c364803b050e0884172823d01b60b1c2b381972f4209aa01dc6dd003f0034177802b0dde002402b82e9058a0a2c01c801f0176159c40282c910d6033a015c001001a0bbc004809d005600f414a8053014a0b041ce803a80a7000401e829501f2))) (q (ReplayFast.packedGroup 4 0x2600383a3000a1a7c25c8057002e04ac01480ed04be015c00386a704da1a7c33a8b91000656bc402884500121f1c0954009801e498c00781032a1e0ac400d81de8003001c21780030746001402b80170bda112c00683e117ce4b3c257800900020044010400d800e0e8c00285ed08960234bd98dc10d461a9ca1680290d0e1a1430184fb04be26d49bd80ec800f001c00f80870032000c2f687e109f6143c284851104be0b6c09593e90c061a8c13682411081001e043800f05de108400c8057002e001c001917b0bda4e4404a87da800f00640018007011a05f4a60800d15fd00b636a8220802f01f400b400b80fa002a015c1f5001d009e00c801c800f001c0664001800e020c0004025818a0002011c05f0001008619d8000803f001c1a6401d800e513a00dd52d0001005e0038108802301cc000400f800e08ba006c0070881002e0038254801300040428007800e08740048003001a095a004c2c10012058402b80390176032c008800b2be6003c40288350422035c02b8009007249ca005c0570012058401c80bb100a20d4005809a8023032c00582590002032c02b800902c200e405d87fd24862014422800b058e02e4003818d067a0e2c00e825f009e19ec745964705de07241498263246e5174296817f2f6e0fa2006c0070d52) (q (ReplayFast.packedGroup 2 0xac0534007804e0912002c01d003209140008253001e0074001805704b2004c12b4001803a003c001800103de00b2000c0090002000c00383a3000a015c00b917b001a002c34e8029004612bc2bc80248017003c02b80070746001400b80090002000c8bd85ed001a0a8434e80230016022c3d080470029) (ReplayFast.packedGroup 0 0x1c02b801d0002000c002825304ae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37887 : (runProg 6 (evenMask 217) (s37887,get4 s37887 0) p37887).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6213 := (m.poolC false [9, 46] [24] 0 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 46] [58] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 54] [58] 0 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6383 := (m.poolC false [17, 46] [58] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6677 := (m.poolC false [46, 53] [24] 0 0 (by decide))
  have Z6679 := (m.poolC false [46, 53] [58] 0 0 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6709 := (m.poolC false [54, 63] [24] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h16 h21 h38 h52 h56 h74 h80 h85 h102 h104 h108 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s37887 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3375,(R (R (R Z7045 u10 10) u74 74) u104 104),(R u1 Z3 1)⟩,⟨Z928,Z4398,(R Z7805 u104 104),Z928⟩,⟨(R u27 Z1572 27),Z5120,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2537,Z6276,Z2537,Z2537⟩⟩,⟨⟨Z161,Z3639,(R (R Z7204 u10 10) u74 74),Z161⟩,⟨(R u21 Z1105 21),Z4580,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z1815,Z5357,Z1815,Z1815⟩,⟨(R u37 (R u21 Z2720 21) 37),Z6677,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z3874,Z7338,(R (R Z401 u80 80) u104 104)⟩,⟨Z1244,(R Z4758 u8 8),Z1244,Z1244⟩,⟨(R Z2138 u44 44),(R Z5715 u126 126),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u121 Z2934 121),Z6819,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R Z720 u74 74) u80 80),Z4130,Z7566,(R (R Z720 u74 74) u80 80)⟩,⟨(R u91 Z1426 91),(R Z4862 u8 8),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u101 Z2317 101),Z6068,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3184,Z6921,Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3446,(R Z7087 u104 104),(R u65 Z24 65)⟩,⟨(R u91 Z971 91),Z4448,Z7848,(R u91 Z971 91)⟩,⟨(R u16 Z1620 16),Z5154,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R Z2588 u116 116),Z6457,(R Z2588 u116 116),(R Z2588 u116 116)⟩⟩,⟨⟨Z185,Z3696,(R (R Z7236 u10 10) u74 74),Z185⟩,⟨Z1139,(R Z4616 u126 126),Z1139,Z1139⟩,⟨(R u108 Z1859 108),(R Z5410 u126 126),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R (R Z2802 u102 102) u120 120),(R Z6723 u104 104),(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩⟩,⟨⟨(R u91 Z546 91),(R Z3986 u8 8),(R Z7371 u104 104),(R u91 Z546 91)⟩,⟨Z1307,(R Z4777 u8 8),Z1307,Z1307⟩,⟨(R Z2194 u44 44),(R Z5814 u126 126),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u57 Z2951 57),Z6847,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z770,Z4178,Z7675,Z770⟩,⟨(R Z1499 u85 85),(R Z4888 u8 8),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R Z2377 u102 102),Z6125,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3263,Z6957,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3521,Z7131,(R u1 Z42 1)⟩,⟨Z1010,Z4496,Z1010,Z1010⟩,⟨(R Z1656 u80 80),Z5193,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R Z2641 u116 116),Z6545,(R Z2641 u116 116),(R Z2641 u116 116)⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z3754,(R (R Z7256 u10 10) u74 74),(R (R Z272 u5 5) u38 38)⟩,⟨Z1181,Z4662,Z1181,Z1181⟩,⟨Z1958,Z5463,Z1958,Z1958⟩,⟨(R Z2855 u120 120),Z6746,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z628,(R Z4024 u8 8),Z7510,Z628⟩,⟨(R u27 Z1369 27),(R (R Z4797 u8 8) u126 126),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u108 Z2257 108),(R (R Z5963 u10 10) u74 74),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6876,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u16 Z796 16),(R Z4248 u126 126),Z7739,(R u16 Z796 16)⟩,⟨Z1515,Z5074,Z1515,Z1515⟩,⟨Z2424,(R (R Z6189 u10 10) u74 74),Z2424,Z2424⟩,⟨Z3280,Z6995,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3579,Z7165,(R u1 Z101 1)⟩,⟨(R u21 Z1051 21),Z4544,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨Z1752,(R Z5283 u126 126),Z1752,Z1752⟩,⟨(R u56 (R u52 Z2659 52) 56),(R Z6605 u104 104),(R u56 (R u52 Z2659 52) 56),(R u56 (R u52 Z2659 52) 56)⟩⟩,⟨⟨Z332,Z3833,(R (R Z7284 u10 10) u74 74),Z332⟩,⟨(R u56 Z1208 56),Z4708,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u101 Z2000 101),(R Z5579 u126 126),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u56 (R u52 Z2872 52) 56),Z6769,(R u56 (R u52 Z2872 52) 56),(R u56 (R u52 Z2872 52) 56)⟩⟩,⟨⟨(R u16 Z673 16),Z4084,Z7537,(R u16 Z673 16)⟩,⟨(R u91 Z1393 91),(R Z4827 u8 8),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2274 108),Z6010,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u121 Z3142 121),Z6899,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z904,(R Z4308 u126 126),Z7768,Z904⟩,⟨Z1540,Z5093,Z1540,Z1540⟩,⟨(R u16 Z2450 16),(R (R Z6221 u10 10) u74 74),(R u16 Z2450 16),(R u16 Z2450 16)⟩,⟨Z3321,Z7022,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3382,(R (R Z7051 u10 10) u74 74),(R u1 Z9 1)⟩,⟨Z932,(R Z4416 u126 126),(R Z7810 u104 104),Z932⟩,⟨(R u91 Z1586 91),Z5131,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u52 Z2554 52),Z6357,(R u52 Z2554 52),(R u52 Z2554 52)⟩⟩,⟨⟨(R Z166 u8 8),Z3645,(R (R Z7209 u10 10) u74 74),(R Z166 u8 8)⟩,⟨Z1111,Z4587,Z1111,Z1111⟩,⟨(R u52 Z1821 52),Z5376,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u101 Z2738 101),Z6702,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z3879,Z7351,(R (R Z405 u80 80) u104 104)⟩,⟨(R Z1251 u120 120),(R Z4762 u8 8),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u108 Z2144 108),(R Z5752 u126 126),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 Z2938 121),Z6824,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z724,Z4140,Z7647,Z724⟩,⟨(R u91 Z1430 91),(R Z4867 u8 8),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2329,Z6080,Z2329,Z2329⟩,⟨Z3234,Z6927,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3470,Z7093,(R u65 Z28 65)⟩,⟨(R u91 Z980 91),(R Z4462 u126 126),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u16 Z1626 16),(R Z5163 u126 126),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨Z2592,Z6473,Z2592,Z2592⟩⟩,⟨⟨Z189,Z3713,(R (R (R Z7240 u10 10) u74 74) u104 104),Z189⟩,⟨(R Z1143 u85 85),Z4626,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u37 Z1885 37),Z5420,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2806,Z6729,Z2806,Z2806⟩⟩,⟨⟨(R u91 Z557 91),(R Z3995 u8 8),(R Z7376 u104 104),(R u91 Z557 91)⟩,⟨(R Z1331 u10 10),(R Z4784 u8 8),(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u108 Z2201 108),(R Z5866 u126 126),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u57 Z2956 57),Z6853,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z774 u80 80),Z4194,Z7688,(R Z774 u80 80)⟩,⟨Z1503,(R (R Z4896 u8 8) u126 126),Z1503,Z1503⟩,⟨Z2382,Z6145,Z2382,Z2382⟩,⟨Z3267,(R Z6974 u104 104),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3538,Z7136,(R u65 Z65 65)⟩,⟨Z1026,Z4514,Z1026,Z1026⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5208,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2646,Z6551,Z2646,Z2646⟩⟩,⟨⟨Z294,Z3773,(R (R Z7262 u10 10) u74 74),Z294⟩,⟨Z1193,Z4670,Z1193,Z1193⟩,⟨(R u37 Z1962 37),Z5478,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u56 (R u52 Z2860 52) 56),(R (R Z6752 u10 10) u74 74),(R u56 (R u52 Z2860 52) 56),(R u56 (R u52 Z2860 52) 56)⟩⟩,⟨⟨(R Z643 u5 5),(R Z4038 u8 8),Z7521,(R Z643 u5 5)⟩,⟨(R u91 Z1380 91),(R Z4802 u8 8),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2261 108),Z5976,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R Z3075 u44 44),Z6883,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R u16 (R Z801 u8 8) 16),Z4268,(R Z7745 u104 104),(R u16 (R Z801 u8 8) 16)⟩,⟨Z1519,Z5078,Z1519,Z1519⟩,⟨Z2431,(R (R Z6197 u10 10) u74 74),Z2431,Z2431⟩,⟨Z3296,Z7000,Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3596,(R (R Z7174 u10 10) u74 74),(R u65 Z115 65)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z4552,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨Z1762,Z5317,Z1762,Z1762⟩,⟨(R u52 Z2663 52),(R Z6610 u104 104),(R u52 Z2663 52),(R u52 Z2663 52)⟩⟩,⟨⟨Z343,Z3841,(R (R Z7291 u10 10) u74 74),Z343⟩,⟨(R u56 Z1216 56),Z4728,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u57 Z2067 57),Z5598,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u56 (R u52 Z2876 52) 56),Z6777,(R u56 (R u52 Z2876 52) 56),(R u56 (R u52 Z2876 52) 56)⟩⟩,⟨⟨Z680,Z4096,(R Z7543 u104 104),Z680⟩,⟨(R u27 Z1397 27),(R Z4838 u8 8),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u37 Z2281 37),Z6024,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z3150 121),(R (R Z6905 u10 10) u74 74),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z908,Z4328,(R Z7774 u104 104),Z908⟩,⟨(R Z1550 u126 126),(R Z5100 u126 126),(R Z1550 u126 126),(R Z1550 u126 126)⟩,⟨Z2464,(R (R Z6226 u10 10) u74 74),Z2464,Z2464⟩,⟨Z3333,Z7028,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3388,Z7057,(R u1 Z16 1)⟩,⟨Z936,Z4428,(R Z7817 u104 104),Z936⟩,⟨(R u91 Z1596 91),Z5138,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2560,(R Z6371 u104 104),Z2560,Z2560⟩⟩,⟨⟨Z175,Z3663,(R (R Z7214 u10 10) u74 74),Z175⟩,⟨Z1115,Z4594,Z1115,Z1115⟩,⟨(R u52 Z1828 52),Z5381,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u56 Z2755 56),Z6713,(R u56 Z2755 56),(R u56 Z2755 56)⟩⟩,⟨⟨(R u65 Z443 65),Z3883,Z7356,(R u65 Z443 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z4768 u8 8),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2155 108),Z5773,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z2942 121),Z6830,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u16 Z732 16),Z4148,Z7654,(R u16 Z732 16)⟩,⟨(R u21 Z1467 21),(R Z4875 u8 8),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2345,Z6094,Z2345,Z2345⟩,⟨Z3245,Z6947,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3489,(R Z7110 u104 104),(R u65 Z32 65)⟩,⟨(R u52 Z999 52),Z4472,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨Z1641,(R Z5176 u126 126),Z1641,Z1641⟩,⟨(R u52 Z2597 52),Z6525,(R u52 Z2597 52),(R u52 Z2597 52)⟩⟩,⟨⟨Z193,Z3724,(R (R Z7246 u10 10) u74 74),Z193⟩,⟨Z1148,Z4640,Z1148,Z1148⟩,⟨(R u101 Z1896 101),(R Z5441 u126 126),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u56 Z2815 56),Z6734,(R u56 Z2815 56),(R u56 Z2815 56)⟩⟩,⟨⟨(R u16 Z570 16),(R Z4002 u8 8),Z7395,(R u16 Z570 16)⟩,⟨(R Z1354 u74 74),(R Z4788 u8 8),(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2222,(R Z5922 u104 104),Z2222,Z2222⟩,⟨(R u121 Z2980 121),(R Z6858 u104 104),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u16 Z780 16),Z4210,Z7703,(R u16 Z780 16)⟩,⟨Z1507,Z4988,Z1507,Z1507⟩,⟨Z2398,(R (R Z6169 u10 10) u74 74),Z2398,Z2398⟩,⟨(R u56 Z3272 56),Z6980,(R u56 Z3272 56),(R u56 Z3272 56)⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3563,Z7142,(R Z87 u74 74)⟩,⟨Z1036,Z4522,Z1036,Z1036⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5215,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u52 Z2651 52),Z6564,(R u52 Z2651 52),(R u52 Z2651 52)⟩⟩,⟨⟨(R Z298 u102 102),Z3813,(R (R (R Z7267 u10 10) u74 74) u104 104),(R Z298 u102 102)⟩,⟨(R Z1197 u85 85),Z4682,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u37 Z1972 37),(R Z5492 u126 126),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u56 (R u52 Z2864 52) 56),(R (R (R Z6756 u10 10) u74 74) u104 104),(R u56 (R u52 Z2864 52) 56),(R u56 (R u52 Z2864 52) 56)⟩⟩,⟨⟨Z648,(R Z4046 u8 8),Z7526,Z648⟩,⟨(R u91 Z1384 91),(R Z4806 u8 8),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2265 108),Z5990,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R Z3100 u116 116),Z6889,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u65 Z859 65),Z4284,Z7756,(R u65 Z859 65)⟩,⟨Z1525,Z5083,Z1525,Z1525⟩,⟨Z2435,(R (R (R Z6203 u10 10) u74 74) u104 104),Z2435,Z2435⟩,⟨(R (R Z3311 u120 120) u126 126),Z7006,(R (R Z3311 u120 120) u126 126),(R (R Z3311 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3615,(R (R Z7179 u10 10) u74 74),(R u65 Z125 65)⟩,⟨(R u21 Z1097 21),Z4560,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨Z1787,Z5328,Z1787,Z1787⟩,⟨(R u52 Z2667 52),(R Z6621 u104 104),(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨Z349,Z3860,Z7311,Z349⟩,⟨Z1229,(R Z4745 u8 8),Z1229,Z1229⟩,⟨(R u121 Z2100 121),Z5611,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2918 57),Z6796,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u16 Z687 16),Z4104,Z7554,(R u16 Z687 16)⟩,⟨(R u27 Z1401 27),(R Z4846 u8 8),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u37 Z2290 37),Z6030,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3173,(R (R (R Z6909 u10 10) u74 74) u104 104),Z3173,Z3173⟩⟩,⟨⟨Z914,Z4346,Z7785,Z914⟩,⟨(R u27 Z1558 27),Z5108,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2488,Z6245,Z2488,Z2488⟩,⟨Z3343,Z7035,Z3343,Z3343⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3437,Z7067,(R u65 Z20 65)⟩,⟨Z959,Z4438,Z7840,Z959⟩,⟨Z1606,Z5147,Z1606,Z1606⟩,⟨Z2584,Z6393,Z2584,Z2584⟩⟩,⟨⟨Z181,Z3690,(R (R (R Z7230 u10 10) u74 74) u104 104),Z181⟩,⟨Z1135,Z4604,Z1135,Z1135⟩,⟨(R u52 Z1837 52),Z5389,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨Z2771,Z6719,Z2771,Z2771⟩⟩,⟨⟨(R u27 Z522 27),(R Z3978 u8 8),(R Z7362 u104 104),(R u27 Z522 27)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4772 u8 8),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2170,Z5780,Z2170,Z2170⟩,⟨Z2946,Z6842,Z2946,Z2946⟩⟩,⟨⟨Z761,Z4162,(R Z7661 u104 104),Z761⟩,⟨(R Z1494 u85 85),(R Z4883 u8 8),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R Z2354 u38 38),(R (R Z6101 u10 10) u74 74),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3258,(R Z6951 u104 104),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3501,Z7118,(R u1 Z36 1)⟩,⟨(R u52 Z1004 52),Z4482,(R u52 Z1004 52),(R u52 Z1004 52)⟩,⟨Z1650,(R Z5185 u126 126),Z1650,Z1650⟩,⟨Z2613,(R Z6537 u104 104),Z2613,Z2613⟩⟩,⟨⟨Z247,Z3747,(R (R Z7251 u10 10) u74 74),Z247⟩,⟨(R u21 Z1162 21),Z4648,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u101 Z1901 101),(R Z5452 u126 126),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2845,Z6739,Z2845,Z2845⟩⟩,⟨⟨(R u108 Z611 108),(R Z4010 u8 8),(R Z7504 u104 104),(R u108 Z611 108)⟩,⟨(R Z1358 u74 74),(R Z4792 u8 8),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u108 Z2253 108),Z5958,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6871,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u16 Z787 16),Z4230,(R Z7733 u104 104),(R u16 Z787 16)⟩,⟨Z1511,Z5065,Z1511,Z1511⟩,⟨Z2406,(R (R Z6178 u10 10) u74 74),Z2406,Z2406⟩,⟨Z3276,Z6990,Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3570,Z7158,(R u1 Z91 1)⟩,⟨(R Z1040 u116 116),Z4530,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R Z1733 u38 38),(R Z5233 u126 126),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u52 Z2655 52),(R Z6572 u104 104),(R u52 Z2655 52),(R u52 Z2655 52)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3820,(R (R Z7278 u10 10) u74 74),(R (R Z323 u5 5) u8 8)⟩,⟨Z1201,Z4690,Z1201,Z1201⟩,⟨(R u101 Z1996 101),Z5507,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u56 Z2868 56),(R (R Z6762 u10 10) u74 74),(R u56 Z2868 56),(R u56 Z2868 56)⟩⟩,⟨⟨Z668,Z4070,(R Z7531 u104 104),Z668⟩,⟨(R u91 Z1389 91),(R Z4812 u8 8),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2269 108),(R Z5998 u104 104),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u57 Z3112 57),(R Z6893 u104 104),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z894,Z4296,Z7761,Z894⟩,⟨Z1531,Z5089,Z1531,Z1531⟩,⟨Z2443,(R (R Z6212 u10 10) u74 74),Z2443,Z2443⟩,⟨(R Z3315 u120 120),(R Z7011 u104 104),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3632,(R (R Z7185 u10 10) u74 74),(R u65 Z130 65)⟩,⟨(R u21 Z1101 21),Z4568,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1801,Z5341,Z1801,Z1801⟩,⟨(R u37 Z2708 37),Z6665,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z382,Z3864,Z7333,Z382⟩,⟨Z1235,(R Z4754 u8 8),Z1235,Z1235⟩,⟨Z2112,Z5677,Z2112,Z2112⟩,⟨(R u121 Z2930 121),Z6801,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z707,(R Z4116 u126 126),Z7559,Z707⟩,⟨(R u91 Z1422 91),(R Z4856 u8 8),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u101 Z2310 101),(R (R Z6036 u10 10) u74 74),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3180,(R (R Z6915 u10 10) u74 74),Z3180,Z3180⟩⟩,⟨⟨Z922,(R Z4364 u126 126),Z7794,Z922⟩,⟨(R u27 Z1565 27),Z5114,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u121 Z2519 121),(R Z6261 u104 104),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3355,(R (R Z7041 u10 10) u74 74),Z3355,Z3355⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3376,(R (R Z7047 u10 10) u74 74),(R u1 Z5 1)⟩,⟨Z929,Z4400,(R Z7806 u104 104),Z929⟩,⟨(R u91 Z1580 91),(R Z5125 u126 126),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2541,Z6285,Z2541,Z2541⟩⟩,⟨⟨(R Z163 u8 8),Z3641,(R (R Z7205 u10 10) u74 74),(R Z163 u8 8)⟩,⟨Z1106,(R Z4582 u126 126),Z1106,Z1106⟩,⟨Z1817,Z5360,Z1817,Z1817⟩,⟨(R u101 Z2729 101),Z6679,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R Z402 u104 104),Z3875,Z7343,(R Z402 u104 104)⟩,⟨Z1248,(R Z4759 u8 8),Z1248,Z1248⟩,⟨(R (R Z2140 u10 10) u44 44),Z5716,(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,⟨(R u121 Z2935 121),Z6820,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z721 u80 80),Z4134,Z7643,(R Z721 u80 80)⟩,⟨(R u91 Z1427 91),(R Z4863 u8 8),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u101 Z2320 101),(R Z6070 u104 104),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3211,Z6922,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3447,Z7089,(R u65 Z25 65)⟩,⟨(R u91 Z973 91),Z4450,Z7852,(R u91 Z973 91)⟩,⟨Z1621,(R Z5155 u126 126),Z1621,Z1621⟩,⟨(R Z2589 u116 116),Z6460,(R Z2589 u116 116),(R Z2589 u116 116)⟩⟩,⟨⟨Z186,Z3707,(R (R Z7237 u10 10) u74 74),Z186⟩,⟨Z1140,Z4620,Z1140,Z1140⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z5415 u126 126),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R (R (R Z2803 u102 102) u120 120) u126 126),Z6725,(R (R (R Z2803 u102 102) u120 120) u126 126),(R (R (R Z2803 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R u91 Z550 91),(R Z3988 u8 8),(R Z7372 u104 104),(R u91 Z550 91)⟩,⟨Z1318,(R Z4781 u8 8),Z1318,Z1318⟩,⟨(R u108 Z2197 108),Z5815,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u57 Z2952 57),(R Z6848 u104 104),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z771 u80 80),Z4180,Z7676,(R Z771 u80 80)⟩,⟨Z1500,(R Z4891 u8 8),Z1500,Z1500⟩,⟨(R (R Z2379 u102 102) u126 126),Z6132,(R (R Z2379 u102 102) u126 126),(R (R Z2379 u102 102) u126 126)⟩,⟨Z3264,Z6958,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3522,Z7132,(R u1 Z45 1)⟩,⟨Z1016,Z4502,Z1016,Z1016⟩,⟨(R Z1657 u80 80),Z5196,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R Z2642 u116 116),Z6546,(R Z2642 u116 116),(R Z2642 u116 116)⟩⟩,⟨⟨Z285,Z3756,(R (R (R Z7257 u10 10) u74 74) u104 104),Z285⟩,⟨Z1182,Z4664,Z1182,Z1182⟩,⟨(R u37 Z1959 37),(R Z5471 u126 126),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R Z2856 u120 120),Z6747,(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨(R Z639 u5 5),(R Z4026 u8 8),Z7512,(R Z639 u5 5)⟩,⟨(R u27 Z1377 27),(R Z4798 u8 8),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2258 108),Z5966,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6877,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z4256,Z7740,(R u16 (R Z798 u8 8) 16)⟩,⟨Z1516,Z5075,Z1516,Z1516⟩,⟨Z2427,(R (R Z6190 u10 10) u74 74),Z2427,Z2427⟩,⟨(R u56 Z3281 56),Z6996,(R u56 Z3281 56),(R u56 Z3281 56)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3589,Z7170,(R u1 Z103 1)⟩,⟨(R u21 (R Z1063 u5 5) 21),(R Z4546 u126 126),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R Z1759 u102 102),(R Z5305 u126 126),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u56 (R u52 Z2660 52) 56),(R Z6607 u104 104),(R u56 (R u52 Z2660 52) 56),(R u56 (R u52 Z2660 52) 56)⟩⟩,⟨⟨Z334,Z3835,(R (R Z7285 u10 10) u74 74),Z334⟩,⟨(R u56 Z1210 56),(R Z4722 u126 126),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u56 Z2017 56),(R Z5584 u126 126),(R u56 Z2017 56),(R u56 Z2017 56)⟩,⟨(R u56 Z2873 56),Z6770,(R u56 Z2873 56),(R u56 Z2873 56)⟩⟩,⟨⟨(R u16 Z674 16),Z4086,Z7538,(R u16 Z674 16)⟩,⟨Z1394,(R Z4828 u8 8),Z1394,Z1394⟩,⟨(R u108 Z2275 108),Z6018,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u121 Z3143 121),Z6900,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z905,Z4312,(R Z7770 u104 104),Z905⟩,⟨Z1543,Z5095,Z1543,Z1543⟩,⟨(R u16 Z2451 16),(R (R Z6222 u10 10) u74 74),(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3322,Z7024,Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3384,(R (R Z7052 u10 10) u74 74),(R u1 Z10 1)⟩,⟨Z933,Z4420,(R Z7811 u104 104),Z933⟩,⟨(R u91 Z1590 91),Z5133,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u52 Z2555 52),Z6368,(R u52 Z2555 52),(R u52 Z2555 52)⟩⟩,⟨⟨(R Z167 u8 8),Z3649,(R (R Z7210 u10 10) u74 74),(R Z167 u8 8)⟩,⟨Z1112,Z4588,Z1112,Z1112⟩,⟨Z1822,Z5377,Z1822,Z1822⟩,⟨(R u101 Z2740 101),Z6704,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z406,Z3880,Z7352,Z406⟩,⟨(R Z1252 u120 120),(R Z4763 u8 8),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u108 Z2145 108),(R Z5759 u126 126),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z2939 121),Z6826,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u16 Z726 16),Z4142,Z7649,(R u16 Z726 16)⟩,⟨Z1447,(R Z4869 u8 8),Z1447,Z1447⟩,⟨Z2330,Z6084,Z2330,Z2330⟩,⟨Z3239,Z6929,Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3472,Z7094,(R u65 Z29 65)⟩,⟨(R u91 Z982 91),(R Z4464 u126 126),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1628,Z5165,Z1628,Z1628⟩,⟨(R Z2593 u116 116),Z6498,(R Z2593 u116 116),(R Z2593 u116 116)⟩⟩,⟨⟨Z190,Z3716,(R (R Z7242 u10 10) u74 74),Z190⟩,⟨(R Z1144 u85 85),Z4630,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z5428,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R u56 Z2808 56),Z6730,(R u56 Z2808 56),(R u56 Z2808 56)⟩⟩,⟨⟨(R u91 Z558 91),(R Z3996 u8 8),Z7383,(R u91 Z558 91)⟩,⟨(R Z1332 u10 10),(R Z4785 u8 8),(R Z1332 u10 10),(R Z1332 u10 10)⟩,⟨(R u108 Z2203 108),(R Z5872 u126 126),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z2974 121),Z6854,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z775 u80 80),Z4196,Z7691,(R Z775 u80 80)⟩,⟨Z1504,(R (R Z4901 u8 8) u126 126),Z1504,Z1504⟩,⟨Z2388,Z6160,Z2388,Z2388⟩,⟨Z3268,Z6976,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3539,(R Z7137 u104 104),(R u65 Z67 65)⟩,⟨Z1027,Z4516,Z1027,Z1027⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5210,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u56 (R u52 Z2648 52) 56),Z6558,(R u56 (R u52 Z2648 52) 56),(R u56 (R u52 Z2648 52) 56)⟩⟩,⟨⟨(R Z295 u102 102),Z3799,(R (R Z7263 u10 10) u74 74),(R Z295 u102 102)⟩,⟨Z1194,Z4672,Z1194,Z1194⟩,⟨(R u37 Z1969 37),(R Z5479 u126 126),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u56 Z2861 56),(R (R Z6753 u10 10) u74 74),(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨(R Z644 u5 5),(R Z4040 u8 8),Z7522,(R Z644 u5 5)⟩,⟨(R u91 Z1381 91),(R Z4803 u8 8),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2262 108),Z5984,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u108 Z3090 108),(R (R Z6884 u10 10) u74 74),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z4272,(R Z7746 u104 104),(R u16 (R Z803 u8 8) 16)⟩,⟨Z1520,Z5079,Z1520,Z1520⟩,⟨Z2432,(R (R Z6198 u10 10) u74 74),Z2432,Z2432⟩,⟨Z3297,(R Z7001 u104 104),Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3603,(R (R Z7176 u10 10) u74 74),(R u65 Z116 65)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z4554,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R Z1763 u102 102),Z5318,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u56 (R u52 Z2664 52) 56),(R Z6612 u104 104),(R u56 (R u52 Z2664 52) 56),(R u56 (R u52 Z2664 52) 56)⟩⟩,⟨⟨Z346,Z3854,(R (R Z7292 u10 10) u74 74),Z346⟩,⟨(R u56 Z1219 56),(R Z4732 u126 126),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u57 Z2070 57),Z5605,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u56 (R u52 Z2877 52) 56),Z6778,(R u56 (R u52 Z2877 52) 56),(R u56 (R u52 Z2877 52) 56)⟩⟩,⟨⟨Z681,Z4098,(R Z7544 u104 104),Z681⟩,⟨(R u27 Z1398 27),(R Z4839 u8 8),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u37 Z2284 37),Z6025,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R Z3155 u126 126),(R (R Z6906 u10 10) u74 74),(R Z3155 u126 126),(R Z3155 u126 126)⟩⟩,⟨⟨Z909,Z4332,(R Z7775 u104 104),Z909⟩,⟨(R Z1551 u126 126),Z5101,(R Z1551 u126 126),(R Z1551 u126 126)⟩,⟨(R u108 Z2467 108),(R (R Z6227 u10 10) u74 74),(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3337,Z7029,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3390,Z7058,(R u1 Z17 1)⟩,⟨(R u27 Z941 27),Z4430,Z7834,(R u27 Z941 27)⟩,⟨(R u91 Z1597 91),Z5141,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2573,Z6377,Z2573,Z2573⟩⟩,⟨⟨Z176,Z3665,(R (R Z7227 u10 10) u74 74),Z176⟩,⟨Z1132,Z4596,Z1132,Z1132⟩,⟨(R u52 Z1830 52),Z5385,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u56 Z2764 56),(R (R Z6714 u10 10) u74 74),(R u56 Z2764 56),(R u56 Z2764 56)⟩⟩,⟨⟨(R u65 Z450 65),Z3886,Z7357,(R u65 Z450 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z4769 u8 8),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2157 108),Z5774,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z2943 121),Z6833,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u16 Z733 16),Z4150,Z7655,(R u16 Z733 16)⟩,⟨Z1470,(R Z4876 u8 8),Z1470,Z1470⟩,⟨Z2348,Z6096,Z2348,Z2348⟩,⟨Z3246,Z6948,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3491,Z7112,(R u65 Z33 65)⟩,⟨Z1001,Z4474,Z1001,Z1001⟩,⟨Z1643,Z5177,Z1643,Z1643⟩,⟨(R u52 Z2600 52),Z6533,(R u52 Z2600 52),(R u52 Z2600 52)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3742,(R (R Z7247 u10 10) u74 74),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u21 Z1151 21),(R Z4642 u126 126),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u101 Z1897 101),Z5442,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2824,Z6736,Z2824,Z2824⟩⟩,⟨⟨(R u16 Z582 16),(R Z4004 u8 8),Z7396,(R u16 Z582 16)⟩,⟨Z1355,(R Z4789 u8 8),Z1355,Z1355⟩,⟨(R u108 Z2250 108),Z5946,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 Z2981 121),(R Z6860 u104 104),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u16 Z781 16),Z4218,Z7720,(R u16 Z781 16)⟩,⟨Z1508,Z5020,Z1508,Z1508⟩,⟨Z2401,(R (R Z6170 u10 10) u74 74),Z2401,Z2401⟩,⟨(R u56 Z3273 56),Z6982,(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩⟩,⟨⟨⟨Z88,Z3564,Z7143,Z88⟩,⟨(R Z1037 u116 116),Z4524,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5219,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u56 (R u52 Z2652 52) 56),Z6566,(R u56 (R u52 Z2652 52) 56),(R u56 (R u52 Z2652 52) 56)⟩⟩,⟨⟨Z300,Z3814,(R (R (R Z7269 u10 10) u74 74) u104 104),Z300⟩,⟨(R Z1198 u85 85),Z4684,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u37 Z1973 37),Z5493,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u56 (R u52 Z2865 52) 56),(R (R Z6758 u10 10) u74 74),(R u56 (R u52 Z2865 52) 56),(R u56 (R u52 Z2865 52) 56)⟩⟩,⟨⟨Z657,(R Z4048 u8 8),Z7528,Z657⟩,⟨(R u91 Z1385 91),(R Z4807 u8 8),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2266 108),Z5994,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨Z3105,Z6890,Z3105,Z3105⟩⟩,⟨⟨(R u65 Z866 65),Z4286,Z7757,(R u65 Z866 65)⟩,⟨Z1527,Z5085,Z1527,Z1527⟩,⟨Z2437,(R (R (R Z6204 u10 10) u74 74) u104 104),Z2437,Z2437⟩,⟨(R (R Z3312 u120 120) u126 126),Z7007,(R (R Z3312 u120 120) u126 126),(R (R Z3312 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3616,(R (R (R Z7180 u10 10) u74 74) u104 104),(R u65 Z126 65)⟩,⟨(R u21 Z1098 21),Z4562,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨Z1788,Z5331,Z1788,Z1788⟩,⟨(R u52 Z2671 52),(R Z6624 u104 104),(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨Z350,Z3861,(R Z7312 u104 104),Z350⟩,⟨Z1230,(R Z4751 u8 8),Z1230,Z1230⟩,⟨(R u121 Z2102 121),Z5616,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2924 57),Z6797,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z691,Z4110,Z7555,Z691⟩,⟨(R u27 Z1403 27),(R (R Z4847 u8 8) u126 126),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u37 Z2291 37),Z6031,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3174,(R (R Z6911 u10 10) u74 74),Z3174,Z3174⟩⟩,⟨⟨Z916,Z4348,Z7788,Z916⟩,⟨(R u27 Z1559 27),Z5110,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u57 Z2493 57),Z6249,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3351,Z7036,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3441,Z7083,(R u65 Z21 65)⟩,⟨(R u91 Z964 91),Z4442,Z7841,(R u91 Z964 91)⟩,⟨(R u16 Z1614 16),Z5150,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨Z2585,Z6396,Z2585,Z2585⟩⟩,⟨⟨Z182,Z3691,(R (R Z7232 u10 10) u74 74),Z182⟩,⟨Z1136,Z4610,Z1136,Z1136⟩,⟨(R u108 Z1846 108),Z5403,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R Z2778 u38 38),Z6720,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u27 Z531 27),(R Z3980 u8 8),Z7364,(R u27 Z531 27)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z4773 u8 8),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2181,Z5782,Z2181,Z2181⟩,⟨(R u57 Z2947 57),Z6843,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z764,Z4164,(R Z7664 u104 104),Z764⟩,⟨(R Z1495 u85 85),(R Z4884 u8 8),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R Z2355 u38 38),(R (R Z6102 u10 10) u74 74),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3259,Z6953,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3512,Z7119,(R u1 Z38 1)⟩,⟨(R u52 Z1005 52),Z4486,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R Z1653 u80 80),(R Z5190 u126 126),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2632,(R Z6538 u104 104),Z2632,Z2632⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3749,(R (R Z7252 u10 10) u74 74),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u21 Z1164 21),Z4650,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u101 Z1902 101),Z5453,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2850,(R Z6740 u104 104),Z2850,Z2850⟩⟩,⟨⟨(R (R Z612 u74 74) u80 80),(R Z4012 u8 8),Z7506,(R (R Z612 u74 74) u80 80)⟩,⟨(R u27 Z1365 27),(R Z4793 u8 8),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2254 108),Z5960,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6872,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u16 Z789 16),Z4234,Z7735,(R u16 Z789 16)⟩,⟨Z1512,Z5066,Z1512,Z1512⟩,⟨Z2408,(R (R Z6185 u10 10) u74 74),Z2408,Z2408⟩,⟨Z3277,Z6991,Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3572,Z7160,(R u1 Z92 1)⟩,⟨(R Z1041 u116 116),Z4532,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R Z1734 u38 38),Z5235,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u52 Z2656 52),Z6580,(R u52 Z2656 52),(R u52 Z2656 52)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3823,(R (R Z7280 u10 10) u74 74),(R (R Z324 u5 5) u8 8)⟩,⟨Z1202,Z4692,Z1202,Z1202⟩,⟨(R u101 Z1997 101),(R Z5508 u126 126),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u56 Z2869 56),(R (R Z6763 u10 10) u74 74),(R u56 Z2869 56),(R u56 Z2869 56)⟩⟩,⟨⟨Z669,Z4078,Z7533,Z669⟩,⟨(R u91 Z1390 91),(R Z4815 u8 8),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2270 108),(R Z6000 u104 104),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u57 Z3117 57),Z6895,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z896,Z4302,Z7762,Z896⟩,⟨Z1534,Z5090,Z1534,Z1534⟩,⟨(R u16 Z2444 16),(R (R Z6213 u10 10) u74 74),(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨(R (R Z3316 u120 120) u126 126),(R Z7013 u104 104),(R (R Z3316 u120 120) u126 126),(R (R Z3316 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨Z139,Z3633,(R (R Z7186 u10 10) u74 74),Z139⟩,⟨(R u21 Z1102 21),Z4570,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z1812,Z5342,Z1812,Z1812⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6668,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨Z385,Z3866,Z7334,Z385⟩,⟨Z1238,(R Z4755 u8 8),Z1238,Z1238⟩,⟨Z2117,(R Z5678 u126 126),Z2117,Z2117⟩,⟨(R u121 Z2931 121),Z6803,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z717,Z4120,Z7560,Z717⟩,⟨(R u91 Z1423 91),(R (R Z4857 u8 8) u126 126),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u101 Z2311 101),Z6048,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3181,(R (R Z6916 u10 10) u74 74),Z3181,Z3181⟩⟩,⟨⟨Z924,Z4380,Z7795,Z924⟩,⟨(R u27 Z1566 27),Z5115,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u121 Z2525 121),(R Z6262 u104 104),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3359,(R (R Z7042 u10 10) u74 74),Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3378,(R (R Z7048 u10 10) u74 74),(R u1 Z6 1)⟩,⟨Z930,Z4404,(R Z7807 u104 104),Z930⟩,⟨(R u91 Z1584 91),Z5127,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u52 Z2544 52),Z6354,(R u52 Z2544 52),(R u52 Z2544 52)⟩⟩,⟨⟨(R Z164 u8 8),Z3642,(R (R Z7206 u10 10) u74 74),(R Z164 u8 8)⟩,⟨Z1107,(R Z4584 u126 126),Z1107,Z1107⟩,⟨Z1818,(R Z5361 u126 126),Z1818,Z1818⟩,⟨(R u101 Z2732 101),Z6681,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z3876,Z7347,(R (R Z403 u80 80) u104 104)⟩,⟨(R Z1249 u120 120),(R Z4760 u8 8),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R (R Z2141 u10 10) u44 44),(R Z5750 u126 126),(R (R Z2141 u10 10) u44 44),(R (R Z2141 u10 10) u44 44)⟩,⟨(R u121 Z2936 121),(R Z6821 u104 104),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z722 u74 74),Z4136,(R Z7644 u104 104),(R Z722 u74 74)⟩,⟨(R u91 Z1428 91),(R Z4865 u8 8),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u101 Z2322 101),(R Z6072 u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3219,(R Z6924 u104 104),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3449,Z7090,(R u65 Z26 65)⟩,⟨(R u91 Z977 91),Z4458,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u16 Z1622 16),Z5156,(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨(R Z2590 u116 116),(R Z6461 u104 104),(R Z2590 u116 116),(R Z2590 u116 116)⟩⟩,⟨⟨Z187,Z3708,(R (R Z7238 u10 10) u74 74),Z187⟩,⟨Z1141,Z4622,Z1141,Z1141⟩,⟨(R u37 Z1879 37),Z5416,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R (R Z2804 u102 102) u126 126),Z6726,(R (R Z2804 u102 102) u126 126),(R (R Z2804 u102 102) u126 126)⟩⟩,⟨⟨(R u91 Z554 91),(R Z3990 u8 8),(R Z7374 u104 104),(R u91 Z554 91)⟩,⟨Z1329,(R (R Z4782 u8 8) u126 126),Z1329,Z1329⟩,⟨(R u108 Z2198 108),(R Z5816 u126 126),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u57 Z2953 57),Z6850,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z772 u80 80),(R Z4184 u126 126),Z7680,(R Z772 u80 80)⟩,⟨Z1501,(R (R Z4892 u8 8) u126 126),Z1501,Z1501⟩,⟨(R (R Z2380 u102 102) u126 126),(R Z6137 u104 104),(R (R Z2380 u102 102) u126 126),(R (R Z2380 u102 102) u126 126)⟩,⟨Z3265,Z6972,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3524,Z7134,(R u65 Z62 65)⟩,⟨Z1018,Z4504,Z1018,Z1018⟩,⟨(R Z1658 u80 80),Z5198,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R Z2644 u116 116),Z6549,(R Z2644 u116 116),(R Z2644 u116 116)⟩⟩,⟨⟨Z287,Z3757,(R (R Z7259 u10 10) u74 74),Z287⟩,⟨Z1183,(R Z4666 u126 126),Z1183,Z1183⟩,⟨(R u37 Z1960 37),Z5472,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R Z2857 u120 120),(R (R Z6748 u10 10) u74 74),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R Z640 u5 5),(R Z4028 u8 8),Z7513,(R Z640 u5 5)⟩,⟨(R u91 Z1378 91),(R Z4800 u8 8),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2259 108),Z5968,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6881,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z4260,(R Z7742 u104 104),(R u16 (R Z799 u8 8) 16)⟩,⟨Z1517,Z5076,Z1517,Z1517⟩,⟨Z2429,(R (R Z6192 u10 10) u74 74),Z2429,Z2429⟩,⟨(R u56 Z3282 56),Z6998,(R u56 Z3282 56),(R u56 Z3282 56)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3591,Z7171,(R u1 Z104 1)⟩,⟨(R u21 (R Z1065 u5 5) 21),(R Z4548 u126 126),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R Z1760 u102 102),(R Z5312 u126 126),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u52 Z2661 52),(R Z6608 u104 104),(R u52 Z2661 52),(R u52 Z2661 52)⟩⟩,⟨⟨Z335,Z3837,(R (R Z7286 u10 10) u74 74),Z335⟩,⟨Z1212,(R Z4724 u126 126),Z1212,Z1212⟩,⟨(R u56 Z2028 56),Z5587,(R u56 Z2028 56),(R u56 Z2028 56)⟩,⟨(R u56 Z2874 56),(R Z6771 u104 104),(R u56 Z2874 56),(R u56 Z2874 56)⟩⟩,⟨⟨(R u16 Z675 16),Z4090,(R Z7540 u104 104),(R u16 Z675 16)⟩,⟨(R u27 Z1395 27),(R Z4831 u8 8),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2276,Z6021,Z2276,Z2276⟩,⟨(R u121 Z3144 121),(R (R Z6901 u10 10) u74 74),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z906,Z4320,(R Z7771 u104 104),Z906⟩,⟨(R Z1548 u126 126),Z5097,(R Z1548 u126 126),(R Z1548 u126 126)⟩,⟨(R u16 Z2455 16),(R (R Z6224 u10 10) u74 74),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3326,Z7025,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3385,Z7054,(R u1 Z11 1)⟩,⟨Z934,Z4424,(R Z7815 u104 104),Z934⟩,⟨(R u91 Z1591 91),Z5135,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u52 Z2556 52),(R Z6369 u104 104),(R u52 Z2556 52),(R u52 Z2556 52)⟩⟩,⟨⟨Z172,Z3651,(R (R Z7212 u10 10) u74 74),Z172⟩,⟨Z1113,Z4590,Z1113,Z1113⟩,⟨(R u52 Z1824 52),Z5379,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R Z2748 u85 85),Z6708,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R u1 Z417 1),Z3881,Z7353,(R u1 Z417 1)⟩,⟨(R Z1253 u120 120),(R Z4765 u8 8),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z2148,Z5760,Z2148,Z2148⟩,⟨(R u121 Z2940 121),Z6827,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u16 Z728 16),Z4144,Z7650,(R u16 Z728 16)⟩,⟨(R u21 Z1455 21),(R Z4873 u8 8),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2341,Z6090,Z2341,Z2341⟩,⟨Z3240,Z6930,Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3475,Z7108,(R u65 Z30 65)⟩,⟨Z985,Z4468,Z985,Z985⟩,⟨Z1634,Z5171,Z1634,Z1634⟩,⟨Z2594,Z6509,Z2594,Z2594⟩⟩,⟨⟨Z191,Z3718,(R (R Z7243 u10 10) u74 74),Z191⟩,⟨(R Z1145 u85 85),Z4632,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u101 Z1894 101),Z5431,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u56 Z2811 56),(R (R Z6731 u10 10) u74 74),(R u56 Z2811 56),(R u56 Z2811 56)⟩⟩,⟨⟨Z560,(R Z3998 u8 8),Z7385,Z560⟩,⟨Z1344,(R Z4786 u8 8),Z1344,Z1344⟩,⟨(R u108 Z2205 108),Z5874,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 Z2975 121),Z6855,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z776,Z4198,Z7699,Z776⟩,⟨Z1505,(R Z4902 u8 8),Z1505,Z1505⟩,⟨Z2389,Z6162,Z2389,Z2389⟩,⟨(R u56 Z3269 56),Z6977,(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3545,Z7139,(R u65 Z68 65)⟩,⟨Z1029,Z4518,Z1029,Z1029⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5212,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u52 Z2649 52),Z6561,(R u52 Z2649 52),(R u52 Z2649 52)⟩⟩,⟨⟨(R Z296 u102 102),Z3810,(R (R Z7264 u10 10) u74 74),(R Z296 u102 102)⟩,⟨(R Z1195 u85 85),Z4674,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u37 Z1970 37),Z5481,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u56 Z2862 56),(R (R Z6754 u10 10) u74 74),(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩,⟨⟨Z645,(R (R Z4042 u8 8) u126 126),(R Z7523 u104 104),Z645⟩,⟨(R u91 Z1382 91),(R Z4804 u8 8),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2263 108),Z5985,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u108 Z3094 108),Z6885,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4276,(R Z7747 u104 104),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1521,Z5081,Z1521,Z1521⟩,⟨Z2433,(R (R (R Z6201 u10 10) u74 74) u104 104),Z2433,Z2433⟩,⟨Z3300,Z7003,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3613,(R (R Z7177 u10 10) u74 74),(R u65 Z117 65)⟩,⟨Z1095,Z4556,Z1095,Z1095⟩,⟨Z1765,(R Z5325 u126 126),Z1765,Z1765⟩,⟨(R u56 (R u52 Z2665 52) 56),(R Z6618 u104 104),(R u56 (R u52 Z2665 52) 56),(R u56 (R u52 Z2665 52) 56)⟩⟩,⟨⟨Z347,Z3858,Z7308,Z347⟩,⟨(R Z1222 u8 8),(R Z4733 u8 8),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u121 Z2093 121),(R Z5606 u126 126),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u56 (R u52 Z2878 52) 56),Z6794,(R u56 (R u52 Z2878 52) 56),(R u56 (R u52 Z2878 52) 56)⟩⟩,⟨⟨(R u16 Z685 16),Z4100,(R Z7545 u104 104),(R u16 Z685 16)⟩,⟨(R u27 Z1399 27),(R Z4840 u8 8),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u37 Z2285 37),Z6026,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3161,(R (R Z6907 u10 10) u74 74),Z3161,Z3161⟩⟩,⟨⟨Z911,Z4336,Z7782,Z911⟩,⟨(R Z1552 u126 126),Z5104,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u108 Z2473 108),(R (R Z6228 u10 10) u74 74),(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3339,Z7030,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3432,(R Z7060 u104 104),(R (R u1 Z18 1) u5 5)⟩,⟨(R u27 Z945 27),Z4432,Z7835,(R u27 Z945 27)⟩,⟨(R u91 Z1598 91),Z5145,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2574,Z6380,Z2574,Z2574⟩⟩,⟨⟨Z178,Z3670,(R (R Z7228 u10 10) u74 74),Z178⟩,⟨Z1133,Z4598,Z1133,Z1133⟩,⟨Z1831,Z5387,Z1831,Z1831⟩,⟨(R u56 Z2766 56),Z6715,(R u56 Z2766 56),(R u56 Z2766 56)⟩⟩,⟨⟨(R Z455 u74 74),(R Z3974 u8 8),Z7359,(R Z455 u74 74)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z4770 u8 8),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2160,Z5776,Z2160,Z2160⟩,⟨(R u121 Z2944 121),Z6839,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z739,Z4152,Z7657,Z739⟩,⟨Z1476,(R Z4880 u8 8),Z1476,Z1476⟩,⟨(R Z2351 u38 38),Z6098,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3251,Z6949,Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3495,Z7113,(R u65 Z34 65)⟩,⟨(R u52 Z1002 52),Z4476,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨Z1645,Z5180,Z1645,Z1645⟩,⟨(R u52 Z2601 52),Z6534,(R u52 Z2601 52),(R u52 Z2601 52)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3743,(R (R Z7248 u10 10) u74 74),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u21 Z1152 21),(R Z4644 u126 126),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u101 Z1898 101),Z5443,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2832,Z6737,Z2832,Z2832⟩⟩,⟨⟨(R (R Z589 u10 10) u44 44),(R Z4006 u8 8),Z7502,(R (R Z589 u10 10) u44 44)⟩,⟨(R Z1356 u74 74),(R Z4790 u8 8),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u108 Z2251 108),Z5954,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 Z2982 121),(R Z6862 u104 104),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u16 Z783 16),Z4222,Z7721,(R u16 Z783 16)⟩,⟨Z1509,Z5058,Z1509,Z1509⟩,⟨Z2404,(R (R Z6172 u10 10) u74 74),Z2404,Z2404⟩,⟨Z3274,Z6983,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3566,(R Z7146 u104 104),(R u1 Z89 1)⟩,⟨(R Z1038 u116 116),Z4526,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1712,Z5221,Z1712,Z1712⟩,⟨(R u56 (R u52 Z2653 52) 56),(R Z6569 u104 104),(R u56 (R u52 Z2653 52) 56),(R u56 (R u52 Z2653 52) 56)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3816,(R (R (R Z7270 u10 10) u74 74) u104 104),(R (R Z321 u5 5) u8 8)⟩,⟨Z1199,(R Z4686 u126 126),Z1199,Z1199⟩,⟨(R u37 Z1974 37),Z5500,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u56 (R u52 Z2866 52) 56),(R (R Z6759 u10 10) u74 74),(R u56 (R u52 Z2866 52) 56),(R u56 (R u52 Z2866 52) 56)⟩⟩,⟨⟨Z665,Z4054,Z7529,Z665⟩,⟨(R u91 Z1387 91),(R Z4810 u8 8),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2267 108),Z5996,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u57 Z3106 57),Z6891,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R Z878 u85 85),Z4290,Z7758,(R Z878 u85 85)⟩,⟨Z1528,(R Z5086 u126 126),Z1528,Z1528⟩,⟨Z2438,(R (R Z6209 u10 10) u74 74),Z2438,Z2438⟩,⟨(R Z3313 u126 126),Z7008,(R Z3313 u126 126),(R Z3313 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3619,(R (R Z7182 u10 10) u74 74),(R u65 Z127 65)⟩,⟨(R u21 Z1099 21),Z4564,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z1789,Z5337,Z1789,Z1789⟩,⟨Z2700,(R Z6628 u104 104),Z2700,Z2700⟩⟩,⟨⟨Z352,Z3862,Z7315,Z352⟩,⟨Z1232,(R Z4752 u8 8),Z1232,Z1232⟩,⟨(R u121 Z2106 121),Z5666,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2925 57),(R Z6798 u104 104),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z705,Z4112,Z7556,Z705⟩,⟨(R u27 Z1404 27),(R Z4849 u8 8),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u101 Z2304 101),Z6032,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3178,(R (R Z6912 u10 10) u74 74),Z3178,Z3178⟩⟩,⟨⟨Z918,Z4358,Z7789,Z918⟩,⟨(R u27 Z1560 27),Z5112,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2511,Z6254,Z2511,Z2511⟩,⟨Z3352,(R (R Z7037 u10 10) u74 74),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3443,Z7085,(R u65 Z22 65)⟩,⟨(R u91 Z967 91),Z4444,Z7842,(R u91 Z967 91)⟩,⟨(R u16 Z1616 16),Z5151,(R u16 Z1616 16),(R u16 Z1616 16)⟩,⟨Z2586,Z6449,Z2586,Z2586⟩⟩,⟨⟨Z183,Z3692,(R (R Z7233 u10 10) u74 74),Z183⟩,⟨Z1137,Z4612,Z1137,Z1137⟩,⟨Z1848,Z5405,Z1848,Z1848⟩,⟨Z2786,Z6721,Z2786,Z2786⟩⟩,⟨⟨(R u91 Z541 91),(R Z3982 u8 8),Z7367,(R u91 Z541 91)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z4774 u8 8),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2188,(R Z5788 u126 126),Z2188,Z2188⟩,⟨(R u57 Z2949 57),Z6845,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z765,Z4166,(R Z7665 u104 104),Z765⟩,⟨Z1496,(R Z4886 u8 8),Z1496,Z1496⟩,⟨Z2368,Z6113,Z2368,Z2368⟩,⟨Z3260,Z6954,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3517,Z7128,(R u1 Z39 1)⟩,⟨(R u52 Z1008 52),Z4488,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨Z1654,Z5191,Z1654,Z1654⟩,⟨Z2636,(R Z6539 u104 104),Z2636,Z2636⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3750,(R (R Z7254 u10 10) u74 74),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1173,Z4652,Z1173,Z1173⟩,⟨(R u101 Z1903 101),Z5461,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R Z2853 u120 120),Z6742,(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨Z618,(R Z4016 u8 8),Z7507,Z618⟩,⟨(R u27 Z1367 27),(R Z4794 u8 8),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u108 Z2255 108),(R (R Z5961 u10 10) u74 74),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6873,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u16 Z790 16),Z4242,Z7736,(R u16 Z790 16)⟩,⟨Z1513,Z5072,Z1513,Z1513⟩,⟨Z2412,(R (R Z6186 u10 10) u74 74),Z2412,Z2412⟩,⟨(R u56 Z3278 56),Z6992,(R u56 Z3278 56),(R u56 Z3278 56)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3574,Z7161,(R u1 Z99 1)⟩,⟨(R u21 Z1044 21),Z4536,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R Z1735 u38 38),Z5251,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u52 Z2657 52),Z6593,(R u52 Z2657 52),(R u52 Z2657 52)⟩⟩,⟨⟨(R Z326 u5 5),Z3824,(R (R Z7281 u10 10) u74 74),(R Z326 u5 5)⟩,⟨(R u56 Z1205 56),Z4700,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u101 Z1998 101),Z5550,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u56 (R u52 Z2870 52) 56),Z6765,(R u56 (R u52 Z2870 52) 56),(R u56 (R u52 Z2870 52) 56)⟩⟩,⟨⟨Z670,Z4080,Z7534,Z670⟩,⟨(R u91 Z1391 91),(R Z4816 u8 8),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2271 108),Z6006,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u57 Z3118 57),Z6896,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z898,Z4304,Z7766,Z898⟩,⟨Z1537,Z5091,Z1537,Z1537⟩,⟨(R u16 Z2445 16),(R (R Z6214 u10 10) u74 74),(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨Z3317,(R Z7014 u104 104),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z141,Z3635,(R (R Z7187 u10 10) u74 74),Z141⟩,⟨(R u21 Z1103 21),Z4572,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨Z1813,Z5353,Z1813,Z1813⟩,⟨(R u37 (R u21 Z2716 21) 37),Z6669,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨Z391,Z3868,(R Z7335 u104 104),Z391⟩,⟨Z1239,(R Z4756 u8 8),Z1239,Z1239⟩,⟨Z2122,(R Z5705 u126 126),Z2122,Z2122⟩,⟨(R u121 Z2932 121),Z6804,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R Z718 u74 74) u80 80),Z4126,Z7564,(R (R Z718 u74 74) u80 80)⟩,⟨(R u91 Z1424 91),(R Z4858 u8 8),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u101 Z2313 101),Z6058,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3182,Z6918,Z3182,Z3182⟩⟩,⟨⟨Z925,Z4384,Z7796,Z925⟩,⟨(R u27 Z1570 27),Z5116,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u121 Z2529 121),(R Z6264 u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3372,(R (R Z7043 u10 10) u74 74),Z3372,Z3372⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3380,(R (R Z7050 u10 10) u74 74),(R u1 Z7 1)⟩,⟨Z931,Z4412,(R Z7809 u104 104),Z931⟩,⟨(R u91 Z1585 91),Z5128,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u52 Z2553 52),Z6356,(R u52 Z2553 52),(R u52 Z2553 52)⟩⟩,⟨⟨Z165,Z3644,(R (R (R Z7207 u10 10) u74 74) u104 104),Z165⟩,⟨Z1109,Z4586,Z1109,Z1109⟩,⟨Z1819,Z5363,Z1819,Z1819⟩,⟨(R u101 Z2734 101),Z6688,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z3878,Z7350,(R (R Z404 u80 80) u104 104)⟩,⟨(R Z1250 u120 120),(R Z4761 u8 8),(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R (R Z2143 u10 10) u44 44),Z5751,(R (R Z2143 u10 10) u44 44),(R (R Z2143 u10 10) u44 44)⟩,⟨(R u121 Z2937 121),Z6823,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R Z723 u74 74) u80 80),Z4138,Z7646,(R (R Z723 u74 74) u80 80)⟩,⟨(R u91 Z1429 91),(R (R Z4866 u8 8) u126 126),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2325,Z6078,Z2325,Z2325⟩,⟨Z3233,Z6926,Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3469,Z7092,(R u65 Z27 65)⟩,⟨(R u91 Z979 91),Z4460,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u16 Z1623 16),Z5162,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R Z2591 u116 116),Z6469,(R Z2591 u116 116),(R Z2591 u116 116)⟩⟩,⟨⟨Z188,Z3710,(R (R Z7239 u10 10) u74 74),Z188⟩,⟨(R Z1142 u85 85),Z4624,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u37 Z1880 37),(R Z5417 u126 126),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R (R (R Z2805 u102 102) u120 120) u126 126),Z6728,(R (R (R Z2805 u102 102) u120 120) u126 126),(R (R (R Z2805 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R u91 Z555 91),(R Z3994 u8 8),(R Z7375 u104 104),(R u91 Z555 91)⟩,⟨(R Z1330 u10 10),(R Z4783 u8 8),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u108 Z2200 108),Z5854,(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨(R u57 Z2954 57),Z6851,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z773 u80 80),Z4188,Z7685,(R Z773 u80 80)⟩,⟨Z1502,(R Z4895 u8 8),Z1502,Z1502⟩,⟨(R (R Z2381 u102 102) u126 126),(R Z6138 u104 104),(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩,⟨(R u56 Z3266 56),Z6973,(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3525,Z7135,(R u65 Z64 65)⟩,⟨Z1021,(R Z4508 u126 126),Z1021,Z1021⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5205,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R Z2645 u116 116),Z6550,(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨Z290,Z3763,(R (R Z7260 u10 10) u74 74),Z290⟩,⟨Z1184,(R Z4668 u126 126),Z1184,Z1184⟩,⟨(R u37 Z1961 37),Z5474,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2858,(R (R Z6750 u10 10) u74 74),Z2858,Z2858⟩⟩,⟨⟨(R Z642 u5 5),(R Z4032 u8 8),Z7519,(R Z642 u5 5)⟩,⟨(R u91 Z1379 91),(R Z4801 u8 8),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2260 108),Z5973,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6882,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u16 Z800 16),Z4264,(R Z7743 u104 104),(R u16 Z800 16)⟩,⟨Z1518,Z5077,Z1518,Z1518⟩,⟨Z2430,(R (R Z6194 u10 10) u74 74),Z2430,Z2430⟩,⟨(R u56 Z3284 56),Z6999,(R u56 Z3284 56),(R u56 Z3284 56)⟩⟩⟩,⟨⟨⟨Z113,Z3593,Z7172,Z113⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4550,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R Z1761 u102 102),Z5315,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u52 Z2662 52),(R Z6609 u104 104),(R u52 Z2662 52),(R u52 Z2662 52)⟩⟩,⟨⟨Z336,Z3840,(R (R Z7290 u10 10) u74 74),Z336⟩,⟨(R u56 Z1214 56),Z4726,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R (R Z2033 u8 8) u38 38),(R Z5596 u126 126),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u56 Z2875 56),Z6774,(R u56 Z2875 56),(R u56 Z2875 56)⟩⟩,⟨⟨Z679,Z4094,(R Z7541 u104 104),Z679⟩,⟨(R u27 Z1396 27),(R (R Z4836 u8 8) u126 126),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u37 Z2278 37),Z6022,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z3149 121),(R (R Z6903 u10 10) u74 74),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z907,Z4324,(R Z7773 u104 104),Z907⟩,⟨(R Z1549 u126 126),Z5099,(R Z1549 u126 126),(R Z1549 u126 126)⟩,⟨(R u108 Z2462 108),(R (R Z6225 u10 10) u74 74),(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3331,Z7026,Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3386,Z7056,(R u1 Z15 1)⟩,⟨Z935,Z4426,(R Z7816 u104 104),Z935⟩,⟨(R u91 Z1592 91),(R Z5136 u126 126),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u52 Z2557 52),(R Z6370 u104 104),(R u52 Z2557 52),(R u52 Z2557 52)⟩⟩,⟨⟨Z174,Z3661,(R (R Z7213 u10 10) u74 74),Z174⟩,⟨Z1114,Z4592,Z1114,Z1114⟩,⟨Z1825,(R Z5380 u126 126),Z1825,Z1825⟩,⟨Z2753,Z6709,Z2753,Z2753⟩⟩,⟨⟨(R u1 Z424 1),Z3882,(R Z7354 u104 104),(R u1 Z424 1)⟩,⟨Z1254,(R (R Z4766 u8 8) u126 126),Z1254,Z1254⟩,⟨(R u108 Z2154 108),Z5767,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u121 Z2941 121),Z6829,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u16 Z729 16),Z4146,(R Z7652 u104 104),(R u16 Z729 16)⟩,⟨(R u21 Z1461 21),(R (R Z4874 u8 8) u126 126),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2342,Z6092,Z2342,Z2342⟩,⟨Z3241,Z6931,Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3488,Z7109,(R u65 Z31 65)⟩,⟨Z989,Z4470,Z989,Z989⟩,⟨Z1636,Z5175,Z1636,Z1636⟩,⟨(R u52 Z2595 52),Z6514,(R u52 Z2595 52),(R u52 Z2595 52)⟩⟩,⟨⟨Z192,Z3719,(R (R Z7245 u10 10) u74 74),Z192⟩,⟨(R Z1146 u85 85),Z4638,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u101 Z1895 101),Z5432,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u56 Z2813 56),Z6732,(R u56 Z2813 56),(R u56 Z2813 56)⟩⟩,⟨⟨Z565,(R Z4000 u8 8),Z7389,Z565⟩,⟨Z1351,(R Z4787 u8 8),Z1351,Z1351⟩,⟨Z2207,Z5918,Z2207,Z2207⟩,⟨(R u121 Z2976 121),(R Z6857 u104 104),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u16 Z778 16),Z4206,Z7702,(R u16 Z778 16)⟩,⟨Z1506,(R (R Z4903 u8 8) u126 126),Z1506,Z1506⟩,⟨Z2392,Z6164,Z2392,Z2392⟩,⟨Z3271,Z6979,Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3550,Z7140,(R u65 Z71 65)⟩,⟨Z1032,Z4520,Z1032,Z1032⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5214,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u52 Z2650 52),Z6562,(R u52 Z2650 52),(R u52 Z2650 52)⟩⟩,⟨⟨(R Z297 u102 102),Z3811,(R (R (R Z7266 u10 10) u74 74) u104 104),(R Z297 u102 102)⟩,⟨(R Z1196 u85 85),Z4676,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u37 Z1971 37),Z5487,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u56 Z2863 56),(R (R Z6755 u10 10) u74 74),(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨Z647,(R (R Z4044 u8 8) u126 126),Z7525,Z647⟩,⟨(R u91 Z1383 91),(R Z4805 u8 8),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2264 108),Z5986,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u108 Z3097 108),Z6887,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4280,Z7754,(R u21 (R u1 Z849 1) 21)⟩,⟨Z1524,Z5082,Z1524,Z1524⟩,⟨Z2434,(R (R (R Z6202 u10 10) u74 74) u104 104),Z2434,Z2434⟩,⟨Z3309,Z7004,Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3614,(R (R Z7178 u10 10) u74 74),(R u65 Z118 65)⟩,⟨(R u21 Z1096 21),Z4558,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z1773,Z5326,Z1773,Z1773⟩,⟨(R u56 (R u52 Z2666 52) 56),(R Z6620 u104 104),(R u56 (R u52 Z2666 52) 56),(R u56 (R u52 Z2666 52) 56)⟩⟩,⟨⟨Z348,Z3859,Z7310,Z348⟩,⟨Z1228,(R Z4738 u8 8),Z1228,Z1228⟩,⟨(R u121 Z2096 121),Z5607,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2915 57),Z6795,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u16 Z686 16),Z4102,Z7552,(R u16 Z686 16)⟩,⟨(R u27 Z1400 27),(R Z4842 u8 8),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u37 Z2287 37),Z6029,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨Z3172,(R (R Z6908 u10 10) u74 74),Z3172,Z3172⟩⟩,⟨⟨Z913,Z4344,Z7784,Z913⟩,⟨(R u27 Z1554 27),Z5105,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6237,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3341,Z7034,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3433,Z7065,(R u65 Z19 65)⟩,⟨(R u27 Z954 27),Z4436,Z7836,(R u27 Z954 27)⟩,⟨Z1603,(R Z5146 u126 126),Z1603,Z1603⟩,⟨Z2577,Z6383,Z2577,Z2577⟩⟩,⟨⟨Z180,Z3689,(R (R Z7229 u10 10) u74 74),Z180⟩,⟨Z1134,Z4600,Z1134,Z1134⟩,⟨(R u52 Z1834 52),(R Z5388 u126 126),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u56 Z2768 56),Z6717,(R u56 Z2768 56),(R u56 Z2768 56)⟩⟩,⟨⟨(R u27 Z518 27),(R Z3976 u8 8),Z7361,(R u27 Z518 27)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z4771 u8 8),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2168 u74 74),Z5778,(R Z2168 u74 74),(R Z2168 u74 74)⟩,⟨(R u121 Z2945 121),(R Z6840 u104 104),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z740,Z4156,Z7658,Z740⟩,⟨Z1483,(R Z4882 u8 8),Z1483,Z1483⟩,⟨(R Z2353 u38 38),Z6100,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3257,Z6950,Z3257,Z3257⟩⟩⟩,⟨⟨⟨Z35,Z3496,Z7116,Z35⟩,⟨Z1003,Z4480,Z1003,Z1003⟩,⟨Z1647,Z5184,Z1647,Z1647⟩,⟨(R u52 Z2604 52),Z6536,(R u52 Z2604 52),(R u52 Z2604 52)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3746,(R (R (R Z7249 u10 10) u74 74) u104 104),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1158,Z4646,Z1158,Z1158⟩,⟨(R u101 Z1899 101),Z5451,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2843,Z6738,Z2843,Z2843⟩⟩,⟨⟨(R u108 Z600 108),(R Z4008 u8 8),Z7503,(R u108 Z600 108)⟩,⟨(R Z1357 u74 74),(R Z4791 u8 8),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u108 Z2252 108),Z5956,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R Z2998 u126 126),Z6869,(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩,⟨⟨(R u16 Z784 16),Z4226,Z7724,(R u16 Z784 16)⟩,⟨Z1510,Z5061,Z1510,Z1510⟩,⟨Z2405,(R (R Z6177 u10 10) u74 74),Z2405,Z2405⟩,⟨(R u56 Z3275 56),Z6986,(R u56 Z3275 56),(R u56 Z3275 56)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3569,(R Z7147 u104 104),(R u1 Z90 1)⟩,⟨(R Z1039 u116 116),Z4528,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z1726,Z5228,Z1726,Z1726⟩,⟨(R u56 (R u52 Z2654 52) 56),(R Z6570 u104 104),(R u56 (R u52 Z2654 52) 56),(R u56 (R u52 Z2654 52) 56)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3817,(R (R (R Z7271 u10 10) u74 74) u104 104),(R (R Z322 u5 5) u8 8)⟩,⟨(R Z1200 u85 85),(R Z4688 u126 126),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u101 Z1995 101),(R Z5506 u126 126),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u56 Z2867 56),(R (R Z6761 u10 10) u74 74),(R u56 Z2867 56),(R u56 Z2867 56)⟩⟩,⟨⟨Z666,Z4060,Z7530,Z666⟩,⟨(R u91 Z1388 91),(R (R Z4811 u8 8) u126 126),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2268 108),(R Z5997 u104 104),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u57 Z3110 57),Z6892,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z883,Z4292,Z7760,Z883⟩,⟨Z1529,Z5087,Z1529,Z1529⟩,⟨(R u16 Z2439 16),(R (R Z6210 u10 10) u74 74),(R u16 Z2439 16),(R u16 Z2439 16)⟩,⟨(R (R Z3314 u120 120) u126 126),(R Z7010 u104 104),(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3620,(R (R Z7183 u10 10) u74 74),(R u65 Z129 65)⟩,⟨(R u21 Z1100 21),Z4566,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z1791,(R Z5338 u126 126),Z1791,Z1791⟩,⟨(R u37 Z2703 37),Z6653,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z380,Z3863,Z7319,Z380⟩,⟨Z1233,(R Z4753 u8 8),Z1233,Z1233⟩,⟨(R u121 Z2109 121),Z5671,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 Z2929 57),Z6800,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z706,(R Z4114 u126 126),Z7558,Z706⟩,⟨(R u91 Z1421 91),(R Z4853 u8 8),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2307 101),(R (R Z6034 u10 10) u74 74),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3179,(R (R Z6914 u10 10) u74 74),Z3179,Z3179⟩⟩,⟨⟨Z920,Z4360,Z7790,Z920⟩,⟨(R u27 Z1564 27),(R Z5113 u126 126),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u121 Z2516 121),Z6257,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3353,(R (R Z7039 u10 10) u74 74),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3445,Z7086,(R u65 Z23 65)⟩,⟨(R u91 Z970 91),Z4446,Z7846,(R u91 Z970 91)⟩,⟨(R u16 Z1618 16),Z5152,(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨Z2587,Z6456,Z2587,Z2587⟩⟩,⟨⟨Z184,Z3694,(R (R Z7235 u10 10) u74 74),Z184⟩,⟨Z1138,(R Z4614 u126 126),Z1138,Z1138⟩,⟨(R u108 Z1853 108),Z5409,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R (R (R Z2800 u102 102) u120 120) u126 126),Z6722,(R (R (R Z2800 u102 102) u120 120) u126 126),(R (R (R Z2800 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R u91 Z544 91),(R Z3984 u8 8),Z7369,(R u91 Z544 91)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z4776 u8 8),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2193 u44 44),Z5808,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u57 Z2950 57),Z6846,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z768,Z4168,Z7673,Z768⟩,⟨(R Z1498 u85 85),(R (R Z4887 u8 8) u126 126),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R (R Z2376 u102 102) u126 126),Z6121,(R (R Z2376 u102 102) u126 126),(R (R Z2376 u102 102) u126 126)⟩,⟨Z3262,Z6956,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3519,(R Z7129 u104 104),(R u1 Z41 1)⟩,⟨(R u52 Z1009 52),Z4490,(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨(R Z1655 u80 80),(R Z5192 u126 126),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2639,(R Z6540 u104 104),Z2639,Z2639⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3752,(R (R Z7255 u10 10) u74 74),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1180,Z4656,Z1180,Z1180⟩,⟨(R (R u101 Z1904 101) u102 102),(R Z5462 u126 126),(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,⟨(R Z2854 u120 120),Z6745,(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨Z621,(R Z4022 u8 8),Z7509,Z621⟩,⟨(R u27 Z1368 27),(R Z4796 u8 8),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u108 Z2256 108),(R (R Z5962 u10 10) u74 74),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6875,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u16 Z793 16),Z4244,Z7738,(R u16 Z793 16)⟩,⟨Z1514,Z5073,Z1514,Z1514⟩,⟨Z2418,(R (R Z6188 u10 10) u74 74),Z2418,Z2418⟩,⟨(R u56 Z3279 56),(R Z6993 u104 104),(R u56 Z3279 56),(R u56 Z3279 56)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3575,Z7164,(R u1 Z100 1)⟩,⟨(R u21 Z1046 21),Z4542,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R Z1737 u38 38),Z5276,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u56 (R u52 Z2658 52) 56),Z6596,(R u56 (R u52 Z2658 52) 56),(R u56 (R u52 Z2658 52) 56)⟩⟩,⟨⟨Z331,Z3830,(R (R Z7282 u10 10) u74 74),Z331⟩,⟨Z1206,(R Z4704 u126 126),Z1206,Z1206⟩,⟨(R u101 Z1999 101),Z5556,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u56 (R u52 Z2871 52) 56),Z6767,(R u56 (R u52 Z2871 52) 56),(R u56 (R u52 Z2871 52) 56)⟩⟩,⟨⟨Z671,Z4082,Z7536,Z671⟩,⟨(R u91 Z1392 91),(R Z4826 u8 8),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2273 108),Z6009,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u57 Z3123 57),Z6898,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨Z901,(R Z4306 u126 126),Z7767,Z901⟩,⟨Z1538,Z5092,Z1538,Z1538⟩,⟨Z2449,(R (R Z6216 u10 10) u74 74),Z2449,Z2449⟩,⟨Z3319,(R Z7015 u104 104),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z150,Z3637,(R (R Z7203 u10 10) u74 74),Z150⟩,⟨(R u21 Z1104 21),Z4578,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z1814,Z5354,Z1814,Z1814⟩,⟨(R u37 (R u21 Z2719 21) 37),Z6672,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨(R Z400 u80 80),Z3873,Z7337,(R Z400 u80 80)⟩,⟨Z1241,(R Z4757 u8 8),Z1241,Z1241⟩,⟨Z2134,Z5711,Z2134,Z2134⟩,⟨(R u121 Z2933 121),Z6805,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R Z719 u74 74) u80 80),Z4128,Z7565,(R (R Z719 u74 74) u80 80)⟩,⟨(R u91 Z1425 91),(R Z4861 u8 8),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u101 Z2316 101),Z6066,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3183,Z6920,Z3183,Z3183⟩⟩,⟨⟨Z927,Z4390,(R Z7803 u104 104),Z927⟩,⟨(R u27 Z1571 27),Z5117,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u121 Z2532 121),Z6269,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3373,(R (R Z7044 u10 10) u74 74),Z3373,Z3373⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37887 ok37887)
