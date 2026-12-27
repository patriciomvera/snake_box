import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s30592 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473785) (lf 57349) (lf 57349)) (node (lf 31339370061833) (lf 9371954901322555981888) (lf 31339370061833) (lf 31339370061833)) (node (lf 1794243) (lf 7305793433487435923464) (lf 1794243) (lf 1794243)) (lf 111830139851395718072385586)) (node (node (lf 684626317392527492) (lf 954870336271843392) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11745419407) (lf 806222408020246540) (lf 11745419407) (lf 11745419407)) (node (lf 122609976533143) (lf 8781650055176219508748) (lf 122609976533143) (lf 122609976533143)) (lf 8658067573)) (node (node (lf 10671562903) (lf 1116998270368809024) (lf 10671562903) (lf 10671562903)) (node (lf 1564839) (lf 98417297588260) (lf 1564839) (lf 1564839)) (node (lf 794719) (lf 8191237158922709663770) (lf 794719) (lf 794719)) (lf 3211535)) (node (node (lf 2080612377) (lf 1008893184392626206) (lf 2080612377) (lf 2080612377)) (node (lf 12819325087) (lf 1071978765091717214) (lf 12819325087) (lf 12819325087)) (node (lf 8255283307) (lf 999907975236206652) (lf 8255283307) (lf 8255283307)) (lf 3211591))) (node (node (node (lf 1597575) (lf 13087408240) (lf 1597575) (lf 1597575)) (node (lf 6789194545579406164104) (lf 139646433361992) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 7449731087) (lf 6051171644292049518604) (lf 7449731087) (lf 7449731087)) (lf 8121131093)) (node (node (lf 918828891648401540) (lf 138546787188747) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 62126769446957) (lf 1112519959240359948) (lf 62126769446957) (lf 62126769446957)) (node (lf 136354475966616) (lf 7305649321597894688782) (lf 136354475966616) (lf 136354475966616)) (lf 140204578824415)) (node (node (lf 12416393353) (lf 1135032460087623780) (lf 12416393353) (lf 12416393353)) (node (lf 12416622761) (lf 1112518862144634928) (lf 12416622761) (lf 12416622761)) (node (lf 13134604257418382426148) (lf 8707655926492527198244) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3440927)) (node (node (lf 11208532131) (lf 6862999537914772619308) (lf 11208532131) (lf 11208532131)) (node (lf 12953567416) (lf 6051162634893771505672) (lf 12953567416) (lf 12953567416)) (node (lf 68727060930661) (lf 999906878006476868) (lf 68727060930661) (lf 68727060930661)) (lf 3473751))) (node (node (node (lf 1155205) (lf 107212987826206) (lf 1155205) (lf 1155205)) (node (lf 33538124849165) (lf 1144052852273938544) (lf 33538124849165) (lf 33538124849165)) (node (lf 123159128408208) (lf 8781343810401557757964) (lf 123159128408208) (lf 123159128408208)) (lf 16443416757)) (node (node (lf 97316511015053) (lf 1117018065000661092) (lf 97316511015053) (lf 97316511015053)) (node (lf 797232803100295312) (lf 1112511163281424398) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 6107602973) (lf 1071934784022216718) (lf 6107602973) (lf 6107602973)) (lf 70926889590897)) (node (node (lf 4093878299) (lf 9298167903037351002136) (lf 4093878299) (lf 4093878299)) (node (lf 35738222026781) (lf 129754385449020) (lf 35738222026781) (lf 35738222026781)) (node (lf 134706081079493) (lf 8707863092075386617892) (lf 134706081079493) (lf 134706081079493)) (lf 3408169)) (node (node (lf 88255274414894044227608580) (lf 1135001672419770412) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1026937276964839618) (lf 8781289765007005958152) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 1135037413930401964) (lf 3375461))) (node (node (node (lf 11208302727) (lf 107214061240366) (lf 11208302727) (lf 11208302727)) (node (lf 26941189316623) (lf 891787497708085256) (lf 26941189316623) (lf 26941189316623)) (node (lf 14295916741) (lf 882782497342455820) (lf 14295916741) (lf 14295916741)) (lf 8523849851)) (node (node (lf 1728659) (lf 86871082860574) (lf 1728659) (lf 1728659)) (node (lf 11363716797751741530148) (lf 1062934182441615386) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 105785658228184424395685918) (lf 1071934785230585870) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3416479)) (node (node (lf 6375596047) (lf 9297969746852769595420) (lf 6375596047) (lf 6375596047)) (node (lf 95509714830349899919622172) (lf 107764153057348) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 131407143526599) (lf 882802292578353200) (lf 131407143526599) (lf 131407143526599)) (lf 3506487)) (node (node (lf 3154452519) (lf 102262098165818) (lf 3154452519) (lf 3154452519)) (node (lf 180324806475844) (lf 8707601867903835865096) (lf 180324806475844) (lf 180324806475844)) (lf 110621361578709332567638062) (lf 3162479)))) (node (node (node (node (lf 286727) (lf 3375485) (lf 286727) (lf 286727)) (node (lf 92919941079177) (lf 1035933474928508992) (lf 92919941079177) (lf 92919941079177)) (node (lf 1679557) (lf 882780302345797640) (lf 1679557) (lf 1679557)) (lf 2007251)) (node (node (lf 756688309946753156) (lf 1035935129564659776) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 16040452239) (lf 806241099718197260) (lf 16040452239) (lf 16040452239)) (node (lf 14430150809) (lf 1071933685718958092) (lf 14430150809) (lf 14430150809)) (lf 8389566573)) (node (node (lf 14429708439) (lf 125353990062152) (lf 14429708439) (lf 14429708439)) (node (lf 2023591) (lf 98418102337584) (lf 2023591) (lf 2023591)) (node (lf 6913040483) (lf 8191246166121964421146) (lf 6913040483) (lf 6913040483)) (lf 3326223)) (node (node (lf 6509813785) (lf 864783492264230952) (lf 6509813785) (lf 6509813785)) (node (lf 17114325151) (lf 1071986461069115443) (lf 17114325151) (lf 17114325151)) (node (lf 15906726115) (lf 1062971565098647612) (lf 15906726115) (lf 15906726115)) (lf 3457353))) (node (node (node (lf 873787397950718084) (lf 878307490654584856) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 102266259734690) (lf 8412724220483030745172) (lf 102266259734690) (lf 102266259734690)) (node (lf 1695887) (lf 7305550241306580729868) (lf 1695887) (lf 1695887)) (lf 8389566517)) (node (node (lf 9961593097067773902854) (lf 116561319690324) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 11216124835161333678124) (lf 806234502782550030) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1007707) (lf 738668412804562958) (lf 1007707) (lf 1007707)) (lf 1148555360443547838)) (node (node (lf 85232590957989897477251082) (lf 139647641436272) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12953526425) (lf 98418102894640) (lf 12953526425) (lf 12953526425)) (node (lf 15906676963) (lf 891802890870947876) (lf 15906676963) (lf 15906676963)) (lf 3293473)) (node (node (lf 1859747) (lf 7084387488397454164012) (lf 1859747) (lf 1859747)) (node (lf 565315) (lf 7305541231908302716936) (lf 565315) (lf 565315)) (node (lf 13429788193594314408036) (lf 8707863110767084290118) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3195229))) (node (node (node (lf 1613957) (lf 107213658914856) (lf 1613957) (lf 1613957)) (node (lf 11879686309) (lf 806222407751811080) (lf 11879686309) (lf 11879686309)) (node (lf 5704933395) (lf 7231862344203410636812) (lf 5704933395) (lf 5704933395)) (lf 974951)) (node (node (lf 11879456911) (lf 1135033563021803622) (lf 11879456911) (lf 11879456911)) (node (lf 1466419) (lf 1112518859862933518) (lf 1466419) (lf 1466419)) (node (lf 8389304349) (lf 8707745986390446866446) (lf 8389304349) (lf 8389304349)) (lf 70926889525313)) (node (node (lf 4093878285) (lf 7084261378811794538524) (lf 4093878285) (lf 4093878285)) (node (lf 68723570860085) (lf 130853897093180) (lf 68723570860085) (lf 68723570860085)) (node (lf 1892455) (lf 1062939680603734052) (lf 1892455) (lf 1892455)) (lf 3244337)) (node (node (lf 99517413531813) (lf 95665028399150) (lf 99517413531813) (lf 99517413531813)) (node (lf 56630687899719) (lf 693629113432489992) (lf 56630687899719) (lf 56630687899719)) (lf 62129856929895) (lf 3539301))) (node (node (node (lf 13355835527) (lf 1144021519413788718) (lf 13355835527) (lf 13355835527)) (node (lf 61026184060943) (lf 999897532694511624) (lf 61026184060943) (lf 61026184060943)) (node (lf 16443416773) (lf 1071933684510588940) (lf 16443416773) (lf 16443416773)) (lf 17114833147)) (node (node (lf 12147990681) (lf 94567664255020) (lf 12147990681) (lf 12147990681)) (node (lf 16443154597) (lf 806241101328810020) (lf 16443154597) (lf 16443154597)) (node (lf 140202833862871) (lf 7231916395095520575514) (lf 140202833862871) (lf 140202833862871)) (lf 3178761)) (node (node (lf 87421577519247) (lf 7822284264148849655836) (lf 87421577519247) (lf 87421577519247)) (node (lf 4362592315) (lf 999907976914124870) (lf 4362592315) (lf 4362592315)) (node (lf 15504023721) (lf 891809491833110576) (lf 15504023721) (lf 15504023721)) (lf 3277117)) (node (node (lf 15503532199) (lf 1008911876090298432) (lf 15503532199) (lf 15503532199)) (node (lf 876623) (lf 7231916385199915925512) (lf 876623) (lf 876623)) (lf 140203773255855) (lf 3342703)))) (node (node (node (node (lf 548899) (lf 3408255) (lf 548899) (lf 548899)) (node (lf 97318121808009) (lf 9298276011418640646208) (lf 97318121808009) (lf 97318121808009)) (node (lf 13758931085) (lf 891787501600555016) (lf 13758931085) (lf 13758931085)) (lf 2023603)) (node (node (lf 1155085) (lf 1135014321366990912) (lf 1155085) (lf 1155085)) (node (lf 1450033) (lf 1112496869495832588) (lf 1450033) (lf 1450033)) (node (lf 16711950549) (lf 7231817309306648477710) (lf 16711950549) (lf 16711950549)) (lf 16980590836)) (node (node (lf 1677910025) (lf 139647641436232) (lf 1677910025) (lf 1677910025)) (node (lf 3825639465) (lf 882802291974373424) (lf 3825639465) (lf 3825639465)) (node (lf 8634112179769926238370) (lf 8707863086577828479002) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3408153)) (node (node (lf 1297071879068287000) (lf 92366493515816) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 4362575921) (lf 129754385612908) (lf 4362575921) (lf 4362575921)) (node (lf 16846282987) (lf 129750962896956) (lf 16846282987) (lf 16846282987)) (lf 3260747))) (node (node (node (lf 4630585349) (lf 878288799225069596) (lf 4630585349) (lf 4630585349)) (node (lf 128655344124066) (lf 9298185957018279116896) (lf 128655344124066) (lf 128655344124066)) (node (lf 16040845519) (lf 639588121490604044) (lf 16040845519) (lf 16040845519)) (lf 16980582645)) (node (node (lf 96216999387271) (lf 117660831318102) (lf 96216999387271) (lf 96216999387271)) (node (lf 106114751783085) (lf 98415820636174) (lf 106114751783085) (lf 106114751783085)) (node (lf 14967070931) (lf 8191147080333092323342) (lf 14967070931) (lf 14967070931)) (lf 70927023841393)) (node (node (lf 120409073901723) (lf 5829873772398985314328) (lf 120409073901723) (lf 120409073901723)) (node (lf 9150449853405299277976) (lf 135802839924796) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 130307497681061) (lf 90168543903780) (lf 130307497681061) (lf 130307497681061)) (lf 3522851)) (node (node (lf 55528357437477) (lf 864785693971841068) (lf 55528357437477) (lf 55528357437477)) (node (lf 1630403) (lf 630578723212591112) (lf 1630403) (lf 1630403)) (node (lf 13429788193594314358828) (lf 1062958372301406278) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3342685))) (node (node (node (lf 1543577607) (lf 878300894926897196) (lf 1543577607) (lf 1543577607)) (node (lf 15906218149) (lf 1112479277041090568) (lf 15906218149) (lf 15906218149)) (node (lf 14698602707) (lf 738667313292935180) (lf 14698602707) (lf 14698602707)) (lf 2023655)) (node (node (lf 792713258540826760) (lf 1135043458626453624) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 417811) (lf 98415821193230) (lf 417811) (lf 417811)) (node (lf 1567320846086340636) (lf 8707754993589701623822) (lf 1567320846086340636) (lf 1567320846086340636)) (lf 70926620958785)) (node (node (lf 10537361549) (lf 9297870667660967264284) (lf 10537361549) (lf 10537361549)) (node (lf 35738221977629) (lf 8590909500) (lf 35738221977629) (lf 35738221977629)) (node (lf 13208400238163494748198) (lf 999895880608219184) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3391797)) (node (node (lf 125906229436549) (lf 9297996781644673400884) (lf 125906229436549) (lf 125906229436549)) (node (lf 98531217821732469624815622) (lf 8707556831907562078216) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 62129856897071) (lf 3506535))) (node (node (node (lf 1122313) (lf 1026927929504596020) (lf 1122313) (lf 1122313)) (node (lf 12819243183) (lf 1062947927477813256) (lf 12819243183) (lf 12819243183)) (node (lf 12618104422856248672278) (lf 8707745985290935238668) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 17114816747)) (node (node (lf 954862087519273106) (lf 1135001673762045996) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 1515699) (lf 891802890870874148) (lf 1515699) (lf 1515699)) (node (lf 9371954918371161194702) (lf 8781442897289941483546) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3326217)) (node (node (lf 122608365592731) (lf 9298023790048298139676) (lf 122608365592731) (lf 122608365592731)) (node (lf 4228243487) (lf 1071965574978715718) (lf 4228243487) (lf 4228243487)) (node (lf 136354878750888) (lf 8781713125362212110384) (lf 136354878750888) (lf 136354878750888)) (lf 3547567)) (node (node (lf 15503581351) (lf 1144019866924679232) (lf 15503581351) (lf 15503581351)) (node (lf 12175328519692063621130) (lf 8781442887394336833544) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 1144045712696787118) (lf 3424627)))) (node (node (node (node (lf 1335429) (lf 3309953) (lf 1335429) (lf 1335429)) (node (lf 11342749833) (lf 1135030259721961544) (lf 11342749833) (lf 11342749833)) (node (lf 7449731143) (lf 8781713103371979554824) (lf 7449731143) (lf 7449731143)) (lf 1859763)) (node (node (lf 9887652997285959254020) (lf 125357412614216) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 62125695688745) (lf 1062947927746248716) (lf 62125695688745) (lf 62125695688745)) (node (lf 123159665344664) (lf 693632416530776078) (lf 123159665344664) (lf 123159665344664)) (lf 2089087)) (node (node (lf 1253527) (lf 1026943870007279712) (lf 1253527) (lf 1253527)) (node (lf 4362543129) (lf 999895880608145456) (lf 4362543129) (lf 4362543129)) (node (lf 55531981545509) (lf 1071941382300352538) (lf 55531981545509) (lf 55531981545509)) (lf 3195163)) (node (node (lf 1297089473536032792) (lf 1144006672785473576) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 8657575985) (lf 130853897240686) (lf 8657575985) (lf 8657575985)) (node (lf 1941613) (lf 8781541999571487998020) (lf 1941613) (lf 1941613)) (lf 3391829))) (node (node (node (lf 9463472261) (lf 1116999920441557020) (lf 9463472261) (lf 9463472261)) (node (lf 59926672416805) (lf 9298276029010826690656) (lf 59926672416805) (lf 59926672416805)) (node (lf 15101173905) (lf 7231817308207136849932) (lf 15101173905) (lf 15101173905)) (lf 16980549845)) (node (node (lf 927828394321764486) (lf 1117015865977405536) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 106114751783057) (lf 1112496869630050318) (lf 106114751783057) (lf 106114751783057)) (node (lf 16846119067) (lf 882783596854083598) (lf 16846119067) (lf 16846119067)) (lf 70927023808577)) (node (node (lf 981886983818403986) (lf 8265006119719660945432) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 16845856923) (lf 122057803939900) (lf 16845856923) (lf 16845856923)) (node (lf 15906676901) (lf 8191246171619522560036) (lf 15906676901) (lf 15906676901)) (lf 3260709)) (node (node (lf 88255274414894044227608610) (lf 94565516771372) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 55531042054213) (lf 639585917903945736) (lf 55531042054213) (lf 55531042054213)) (node (lf 139104127590573) (lf 1071978765695696990) (lf 139104127590573) (lf 139104127590573)) (lf 3293535))) (node (node (node (lf 2617368583) (lf 1116999921515298860) (lf 2617368583) (lf 2617368583)) (node (lf 130304007577741) (lf 1112485874110955528) (lf 130304007577741) (lf 130304007577741)) (node (lf 7852433477) (lf 8191147079233580695564) (lf 7852433477) (lf 7852433477)) (lf 2040053)) (node (node (lf 5570256915) (lf 711654512695427100) (lf 5570256915) (lf 5570256915)) (node (lf 1466515) (lf 98416625942554) (lf 1466515) (lf 1466515)) (node (lf 105785658228184424664186958) (lf 8781650056275731136526) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 3162371)) (node (node (lf 6375596059) (lf 774704905331245084) (lf 6375596059) (lf 6375596059)) (node (lf 33538661785629) (lf 999906881429028932) (lf 33538661785629) (lf 33538661785629)) (node (lf 15504007335) (lf 7305793455477668479024) (lf 15504007335) (lf 15504007335)) (lf 3359031)) (node (node (lf 8412526037914533249156) (lf 9298167918430513791028) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1035941177349128326) (lf 738665109706276872) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 69826438291503) (lf 3244397))) (node (node (node (lf 9740061028098481635332) (lf 107214866874426) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 131403519221927) (lf 1112519958971924488) (lf 131403519221927) (lf 131403519221927)) (node (lf 14430134471) (lf 8707754992490189996044) (lf 14430134471) (lf 14430134471)) (lf 9372081034554964132026)) (node (node (lf 2080579607) (lf 105562780532800) (lf 2080579607) (lf 2080579607)) (node (lf 2023609) (lf 1062939679999754276) (lf 2023609) (lf 2023609)) (node (lf 9371954918370892693662) (lf 999883785980313626) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3260685)) (node (node (lf 999886538786652302) (lf 864777994706092062) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953575599) (lf 1062971569863491678) (lf 12953575599) (lf 12953575599)) (node (lf 16644866216) (lf 999906875724562492) (lf 16644866216) (lf 16644866216)) (lf 3260741)) (node (node (lf 22542605918217) (lf 963875880890449984) (lf 22542605918217) (lf 22542605918217)) (node (lf 1925325) (lf 999873890375663624) (lf 1925325) (lf 1925325)) (lf 62129856946225) (lf 3252619))))) (node (node (node (node (node (lf 155653) (lf 3506553) (lf 155653) (lf 155653)) (node (lf 10920724719606218145828) (lf 1026926275673751616) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1925315) (lf 8191237149027105013768) (lf 1925315) (lf 1925315)) (lf 2023669)) (node (node (lf 756683911430455428) (lf 963877535526600768) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 16040452263) (lf 1112467182681440268) (lf 16040452263) (lf 16040452263)) (node (lf 9076798001593970114710) (lf 999876091680899084) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 8658067565)) (node (node (lf 10671546515) (lf 1135012668878323776) (lf 10671546515) (lf 10671546515)) (node (lf 1564823) (lf 90168544387108) (lf 1564823) (lf 1564823)) (node (lf 8657838175) (lf 8707745992987516633114) (lf 8657838175) (lf 8657838175)) (lf 3244303)) (node (node (lf 4362330141) (lf 7084324435803647606824) (lf 4362330141) (lf 4362330141)) (node (lf 17114325179) (lf 1112519964743286878) (lf 17114325179) (lf 17114325179)) (node (lf 7449960547) (lf 1062958370958917692) (lf 7449960547) (lf 7449960547)) (lf 3227975))) (node (node (node (lf 1335443) (lf 136352529252472) (lf 1335443) (lf 1335443)) (node (lf 12550791341) (lf 1135043453861691464) (lf 12550791341) (lf 12550791341)) (node (lf 1695943) (lf 6493893502061884063756) (lf 1695943) (lf 1695943)) (lf 8121131061)) (node (node (lf 918828892453707908) (lf 138551552344136) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 62126769446953) (lf 98415686975500) (lf 62126769446953) (lf 62126769446953)) (node (lf 1794139) (lf 8191093037137563779086) (lf 1794139) (lf 1794139)) (lf 140203773386943)) (node (node (lf 1269787) (lf 1144039659342381156) (lf 1269787) (lf 1269787)) (node (lf 12416622745) (lf 1071953475719815216) (lf 12416622745) (lf 12416622745)) (node (lf 13134568224772871192612) (lf 8781442902787499622436) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3178785)) (node (node (lf 1351843) (lf 7084360466799689891884) (lf 1351843) (lf 1351843)) (node (lf 12953567408) (lf 6493884492663606050824) (lf 12953567408) (lf 12953567408)) (node (lf 62129722662957) (lf 8781713136357328388164) (lf 62129722662957) (lf 62129722662957)) (lf 3490135))) (node (node (node (lf 11074117765) (lf 1135014319085289502) (lf 11074117765) (lf 11074117765)) (node (lf 59927477723173) (lf 9372081032898448162936) (lf 59927477723173) (lf 59927477723173)) (node (lf 15034073232) (lf 693631317019148300) (lf 15034073232) (lf 15034073232)) (lf 9298276040562678857908)) (node (node (lf 9731956877) (lf 1135032463510175844) (lf 9731956877) (lf 9731956877)) (node (lf 864788446912544912) (lf 1062927584633184270) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 8389402709) (lf 78073915998222) (lf 8389402709) (lf 8389402709)) (lf 70926889590881)) (node (node (lf 237595) (lf 1134990677303492632) (lf 237595) (lf 237595)) (node (lf 68723839311931) (lf 129750358917180) (lf 68723839311931) (lf 68723839311931)) (node (lf 134706081079461) (lf 8781650068370359042084) (lf 134706081079461) (lf 134706081079461)) (lf 3457321)) (node (node (lf 99517145063587) (lf 1144008871808729132) (lf 99517145063587) (lf 99517145063587)) (node (lf 954875284410613892) (lf 639585922467348488) (lf 954875284410613892) (lf 954875284410613892)) (lf 9298226494919463764140) (lf 3391845))) (node (node (node (lf 13355786375) (lf 107214061568046) (lf 13355786375) (lf 13355786375)) (node (lf 61026184060967) (lf 891811141637423112) (lf 61026184060967) (lf 61026184060967)) (node (lf 16443416773) (lf 891789696731414540) (lf 16443416773) (lf 16443416773)) (lf 8389615723)) (node (node (lf 10403111059) (lf 774711504548495400) (lf 10403111059) (lf 10403111059)) (node (lf 12416622757) (lf 1071941381091909658) (lf 12416622757) (lf 12416622757)) (node (lf 123710025195735) (lf 8191093043734633545754) (lf 123710025195735) (lf 123710025195735)) (lf 3514795)) (node (node (lf 6375858207) (lf 7084387479601361141788) (lf 6375858207) (lf 6375858207)) (node (lf 95509714816837451367415836) (lf 135802840416324) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 131407143297191) (lf 8191246178216592326704) (lf 131407143297191) (lf 131407143297191)) (lf 3522871)) (node (node (lf 6912548903) (lf 9298167921729048674362) (lf 6912548903) (lf 6912548903)) (node (lf 180324806475784) (lf 8781388844198808289288) (lf 180324806475784) (lf 180324806475784)) (lf 110621361578709332299202606) (lf 3211631)))) (node (node (node (node (lf 548871) (lf 3416479) (lf 548871) (lf 548871)) (node (lf 11342766245) (lf 1116998268758130752) (lf 11342766245) (lf 11342766245)) (node (lf 1941709) (lf 8191246156226359771144) (lf 1941709) (lf 1941709)) (lf 2007219)) (node (node (lf 106507) (lf 107215269527616) (lf 106507) (lf 106507)) (node (lf 131403384938639) (lf 98415686418444) (lf 131403384938639) (lf 131403384938639)) (node (lf 16711950551) (lf 6051225688587089690638) (lf 16711950551) (lf 16711950551)) (lf 8389500989)) (node (node (lf 14429642887) (lf 9664593992) (lf 14429642887) (lf 14429642887)) (node (lf 2023575) (lf 135801497681968) (lf 2023575) (lf 2023575)) (node (lf 7181475939) (lf 8707755000186771390490) (lf 7181475939) (lf 7181475939)) (lf 3358995)) (node (node (lf 6510092319) (lf 864783494948585512) (lf 6510092319) (lf 6510092319)) (node (lf 1581121) (lf 1071986465699643500) (lf 1581121) (lf 1581121)) (node (lf 16846266603) (lf 1071978764487606332) (lf 16846266603) (lf 16846266603)) (lf 3490121))) (node (node (node (lf 1089541) (lf 107212584845336) (lf 1089541) (lf 1089541)) (node (lf 128654538801314) (lf 9298167936022699835476) (lf 128654538801314) (lf 128654538801314)) (node (lf 14966972615) (lf 8190993956846249820172) (lf 14966972615) (lf 14966972615)) (lf 7852564565)) (node (node (lf 9961593105863866925062) (lf 1117009268907638868) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 11216124835161333678120) (lf 806241099852414990) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 745499) (lf 792711603769704462) (lf 745499) (lf 745499)) (lf 1148553160883421374)) (node (node (lf 85232590957988797898440714) (lf 1135043455203901560) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 16711688377) (lf 96765614153776) (lf 16711688377) (lf 16711688377)) (node (lf 15369789637) (lf 999889283538452516) (lf 15369789637) (lf 15369789637)) (lf 3326241)) (node (node (lf 1351717) (lf 9297996777246626889772) (lf 1351717) (lf 1351717)) (node (lf 581699) (lf 8190984947447971807240) (lf 581699) (lf 581699)) (node (lf 13429734148749317144620) (lf 8781650087062056714310) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3244381))) (node (node (node (lf 13221798021) (lf 1116999921246863400) (lf 13221798021) (lf 13221798021)) (node (lf 11879686285) (lf 1112467182413004808) (lf 11879686285) (lf 11879686285)) (node (lf 102157552558725185994768402) (lf 8191093036038052151308) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 974935)) (node (node (lf 9731940489) (lf 136352529055856) (lf 9731940489) (lf 9731940489)) (node (lf 434227) (lf 1071955127135223822) (lf 434227) (lf 434227)) (node (lf 1567320846489043028) (lf 8781532962685419290638) (lf 1567320846489043028) (lf 1567320846489043028)) (lf 70926889394241)) (node (node (lf 237581) (lf 711654507863588892) (lf 237581) (lf 237581)) (node (lf 33539064438813) (lf 135805658841148) (lf 33539064438813) (lf 33539064438813)) (node (lf 61029808365639) (lf 1071946879858491428) (lf 61029808365639) (lf 61029808365639)) (lf 3309873)) (node (node (lf 125905692598437) (lf 1008901981559586862) (lf 125905692598437) (lf 125905692598437)) (node (lf 98531217821735768226848834) (lf 7231817306008113594376) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 69826572574827) (lf 3359079))) (node (node (node (lf 13355901063) (lf 878307492533633076) (lf 13355901063) (lf 13355901063)) (node (lf 61026049777679) (lf 999873892053663752) (lf 61026049777679) (lf 61026049777679)) (node (lf 1761367) (lf 76974404370444) (lf 1761367) (lf 1761367)) (lf 16980599019)) (node (node (lf 14295670941) (lf 1026915282704957484) (lf 14295670941) (lf 14295670941)) (node (lf 1098979476296319140) (lf 90163980427300) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 140202833862815) (lf 7305703371390492999706) (lf 140202833862815) (lf 140202833862815)) (lf 3211529)) (node (node (lf 122606218076311) (lf 8265006121918684200988) (lf 122606218076311) (lf 122606218076311)) (node (lf 4362592303) (lf 1062958375723958342) (lf 4362592303) (lf 4362592303)) (node (lf 16711999657) (lf 8707863098672456384560) (lf 16711999657) (lf 16711999657)) (lf 3309885)) (node (node (lf 11745419427) (lf 105560633049152) (lf 11745419427) (lf 11745419427)) (node (lf 876611) (lf 7305703361494888349704) (lf 876611) (lf 876611)) (lf 1144045712696983758) (lf 3482023)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441023) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879653541) (lf 9372062987713613070400) (lf 11879653541) (lf 11879653541)) (node (lf 15906480269) (lf 8707863076682223829000) (lf 15906480269) (lf 15906480269)) (lf 2056419)) (node (node (lf 1206980094170578948) (lf 1144021520621748288) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 26941189365801) (lf 891811141905858572) (lf 26941189365801) (lf 26941189365801)) (node (lf 15101239449) (lf 8191048001141289992206) (lf 15101239449) (lf 15101239449)) (lf 16980590828)) (node (node (lf 3825410057) (lf 1008922874427998292) (lf 3825410057) (lf 3825410057)) (node (lf 3825639449) (lf 1112496871911751728) (lf 3825639449) (lf 3825639449)) (node (lf 1876069) (lf 8781650062872800903194) (lf 1876069) (lf 1876069)) (lf 3490073)) (node (node (lf 1297089471254331416) (lf 9298167911833444024360) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 70922862567473) (lf 129750962987116) (lf 70922862567473) (lf 70922862567473)) (node (lf 1958123) (lf 130850474541116) (lf 1958123) (lf 1958123)) (lf 3293515))) (node (node (node (lf 2483134469) (lf 878307490923020316) (lf 2483134469) (lf 2483134469)) (node (lf 1417261) (lf 1117015860944175200) (lf 1417261) (lf 1417261)) (node (lf 14966972559) (lf 6051225687487578062860) (lf 14966972559) (lf 14966972559)) (lf 16712114405)) (node (node (lf 96217938927759) (lf 1135024766928781398) (lf 96217938927759) (lf 96217938927759)) (node (lf 97318524526737) (lf 78073312018446) (lf 97318524526737) (lf 97318524526737)) (node (lf 16846151899) (lf 8707655914397899292686) (lf 16846151899) (lf 16846151899)) (lf 70927023841377)) (node (node (lf 837756402579759250) (lf 7084252369413516525592) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1531963) (lf 108856349261875) (lf 1531963) (lf 1531963)) (node (lf 125909316706469) (lf 8191237164420267802660) (lf 125909316706469) (lf 125909316706469)) (lf 3178789)) (node (node (lf 55528894308389) (lf 9298023798844391161900) (lf 55528894308389) (lf 55528894308389)) (node (lf 1728707) (lf 5682236760618164142088) (lf 1728707) (lf 1728707)) (node (lf 139104127639781) (lf 1071965571556163654) (lf 139104127639781) (lf 139104127639781)) (lf 3162463))) (node (node (node (lf 2617319431) (lf 878307491996762156) (lf 2617319431) (lf 2617319431)) (node (lf 15906218125) (lf 792708304630841352) (lf 15906218125) (lf 15906218125)) (node (lf 8043744303020015894674) (lf 792710504258076684) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 2023639)) (node (node (lf 1204243) (lf 1144050657881211000) (lf 1204243) (lf 1204243)) (node (lf 1482931) (lf 78073916481550) (lf 1482931) (lf 1482931)) (node (lf 1567320846488993820) (lf 8781541969884674048014) (lf 1567320846488993820) (lf 1567320846488993820)) (lf 70926084087873)) (node (node (lf 10537353356) (lf 6641602571436743295004) (lf 10537353356) (lf 10537353356)) (node (lf 68723839311925) (lf 16576938044) (lf 68723839311925) (lf 68723839311925)) (node (lf 13208400242012120989734) (lf 1062946276330930224) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3473717)) (node (node (lf 6641602578041397330052) (lf 8265006135112823734324) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 98531217821735768159698950) (lf 8781343808202534502408) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 69826572574767) (lf 3539303))) (node (node (node (lf 22541666164743) (lf 107214464221236) (lf 22541666164743) (lf 22541666164743)) (node (lf 11879702671) (lf 1112518859460280328) (lf 11879702671) (lf 11879702671)) (node (lf 12618104419007622332438) (lf 8781532961585907662860) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 17114816731)) (node (node (lf 954862087250788484) (lf 1144008873016803372) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 1564857) (lf 999889283538378788) (lf 1564857) (lf 1564857)) (node (lf 8265145767599913156766) (lf 792718205402873882) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3178765)) (node (node (lf 122606218043535) (lf 1008892084880998428) (lf 122606218043535) (lf 122606218043535)) (node (lf 8523341871) (lf 1112519963132674118) (lf 8523341871) (lf 8523341871)) (node (lf 15436906664) (lf 1062946277673500720) (lf 15436906664) (lf 15436906664)) (lf 3178821)) (node (node (lf 15503515783) (lf 954868681635692608) (lf 15503515783) (lf 15503515783)) (node (lf 1695949) (lf 792708309798223880) (lf 1695949) (lf 1695949)) (lf 1144045712428351662) (lf 3473779)))) (node (node (node (node (lf 1597573) (lf 107213927612460) (lf 1597573) (lf 1597573)) (node (lf 12416589993) (lf 1135032458745249864) (lf 12416589993) (lf 12416589993)) (node (lf 5302181903) (lf 1062924287440945160) (lf 5302181903) (lf 5302181903)) (lf 1728691)) (node (node (lf 95118293082253) (lf 126456924258376) (lf 95118293082253) (lf 95118293082253)) (node (lf 62126769446959) (lf 1112518859728715788) (lf 62126769446959) (lf 62126769446959)) (node (lf 1117015867253227672) (lf 6493992582353198022670) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 70927023726687)) (node (node (lf 12416393353) (lf 1135030261064368224) (lf 12416393353) (lf 12416393353)) (node (lf 3825541145) (lf 999897535378866224) (lf 3825541145) (lf 3825541145)) (node (lf 64328745918533) (lf 792723698397610020) (lf 64328745918533) (lf 64328745918533)) (lf 3277083)) (node (node (lf 1335331) (lf 9372080988917983051816) (lf 1335331) (lf 1335331)) (node (lf 96718788228421268288241712) (lf 130850474614894) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 68727060930667) (lf 891820486949388356) (lf 68727060930667) (lf 68727060930667)) (lf 3490133))) (node (node (node (lf 1122437) (lf 1135014318951071772) (lf 1122437) (lf 1122437)) (node (lf 33538393350157) (lf 9372081019704308629600) (lf 33538393350157) (lf 33538393350157)) (node (lf 15034073292) (lf 7305604284502109274124) (lf 15034073292) (lf 15034073292)) (lf 16980549813)) (node (node (lf 927837190414786694) (lf 1135030264486920288) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 97318390276241) (lf 891811142040076302) (lf 97318390276241) (lf 97318390276241)) (node (lf 1126021967331868826) (lf 891790796243042318) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 70927023743073)) (node (node (lf 981886983952621714) (lf 864774698855563288) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1126004372998078618) (lf 122053777408060) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16443547845) (lf 8707755005684329529380) (lf 16443547845) (lf 16443547845)) (lf 3309861)) (node (node (lf 88255274378863047984037892) (lf 954857686519414828) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 11953868501719538221060) (lf 7231763262812585050120) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1135037413930598604) (lf 1071986462277091436) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3318163))) (node (node (node (lf 4764852231) (lf 1135014320024813612) (lf 4764852231) (lf 4764852231)) (node (lf 130303739076749) (lf 74770817638408) (lf 130303739076749) (lf 130303739076749)) (node (lf 1531287650685304900) (lf 8707655913298387664908) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 16712114361)) (node (node (lf 10109185075051814371347) (lf 864776900026302492) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 1482805) (lf 882803943590625306) (lf 1482805) (lf 1482805)) (node (lf 105784551419033653416149022) (lf 999877191192526862) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3195139)) (node (node (lf 2080563215) (lf 7084333436405832597532) (lf 2080563215) (lf 2080563215)) (node (lf 68723570810925) (lf 999906877402497092) (lf 68723570810925) (lf 68723570810925)) (node (lf 16040911047) (lf 8191237171017337569328) (lf 16040911047) (lf 16040911047)) (lf 3408183)) (node (node (lf 8412526040113556504708) (lf 9298185932829023305780) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1035945575395639430) (lf 7231862342004387381256) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 110621361578709332567834702) (lf 3260781))) (node (node (node (lf 9740205143286557491204) (lf 1135014320964337722) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 105015240155279) (lf 74775381041160) (lf 105015240155279) (lf 105015240155279)) (node (lf 14967038151) (lf 8781541968785162420236) (lf 14967038151) (lf 14967038151)) (lf 2072701)) (node (node (lf 5838675991) (lf 1008911879311720512) (lf 5838675991) (lf 5838675991)) (node (lf 1564851) (lf 1071946878650048548) (lf 1564851) (lf 1564851)) (node (lf 9371950412022486253726) (lf 1062934181703024666) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3293453)) (node (node (lf 999903581552459926) (lf 8265006123018195828766) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953575583) (lf 1062971565836959838) (lf 12953575583) (lf 12953575583)) (node (lf 1925227) (lf 1062957271447273532) (lf 1925227) (lf 1925227)) (lf 3293509)) (node (node (lf 26940786663433) (lf 1008911877164236864) (lf 26940786663433) (lf 26940786663433)) (node (lf 1695939) (lf 1062924286098374664) (lf 1695939) (lf 1695939)) (lf 70926084202545) (lf 3375481))))) (node (node (node (node (node (lf 286725) (lf 3187075) (lf 286725) (lf 286725)) (node (lf 10920724715757726105608) (lf 9150611986836148224064) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1925339) (lf 8707745983091911983112) (lf 1925339) (lf 1925339)) (lf 2056437)) (node (node (lf 756688309476966532) (lf 1008913531800387648) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 12819226767) (lf 806229005090111500) (lf 12819226767) (lf 12819226767)) (node (lf 15101255893) (lf 8781713105571002810380) (lf 15101255893) (lf 15101255893)) (lf 70926889492541)) (node (node (lf 14429642899) (lf 1144019868133081152) (lf 14429642899) (lf 14429642899)) (node (lf 2023615) (lf 135800692932644) (lf 2023615) (lf 2023615)) (node (lf 1056865) (lf 8781532969282489057306) (lf 1056865) (lf 1056865)) (lf 3260687)) (node (node (lf 6509813789) (lf 774711499716657192) (lf 6509813789) (lf 6509813789)) (node (lf 12819226783) (lf 122057804218462) (lf 12819226783) (lf 12819226783)) (node (lf 8255299691) (lf 1071965570347876412) (lf 8255299691) (lf 8255299691)) (lf 3342663))) (node (node (node (lf 1597587) (lf 138551552508028) (lf 1597587) (lf 1597587)) (node (lf 12550774947) (lf 1144050653250650184) (lf 12550774947) (lf 12550774947)) (node (lf 1827023) (lf 639588116927201292) (lf 1827023) (lf 1827023)) (lf 8389566565)) (node (node (lf 1171471) (lf 139651063988296) (lf 1171471) (lf 1171471)) (node (lf 11215908654132681343016) (lf 135799082319884) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 778331) (lf 8707601871202370748430) (lf 778331) (lf 778331)) (lf 1148555360443678942)) (node (node (lf 85231410240267290920763402) (lf 136349106503792) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 16711622837) (lf 1071955129416925232) (lf 16711622837) (lf 16711622837)) (node (lf 13134604253569890156580) (lf 792723702961012772) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3211553)) (node (node (lf 15235063971) (lf 810742495758942252) (lf 15235063971) (lf 15235063971)) (node (lf 106115624272048) (lf 630578718649188360) (lf 106115624272048) (lf 106115624272048)) (node (lf 68727060930605) (lf 1062957272789778500) (lf 68727060930605) (lf 68727060930605)) (lf 3539287))) (node (node (node (lf 13221601413) (lf 878307491728326696) (lf 13221601413) (lf 13221601413)) (node (lf 59926403915789) (lf 135805658841139) (lf 59926403915789) (lf 59926403915789)) (node (lf 15034056848) (lf 6493992581253686394892) (lf 15034056848) (lf 15034056848)) (lf 991351)) (node (node (lf 97316511015049) (lf 1144039662764933220) (lf 97316511015049) (lf 97316511015049)) (node (lf 864788446912512144) (lf 1062947927880466446) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 6510256157) (lf 7305793436785970806798) (lf 6510256157) (lf 6510256157)) (lf 70926889590849)) (node (node (lf 1946378253) (lf 1143997876692451352) (lf 1946378253) (lf 1946378253)) (node (lf 33539064504365) (lf 135805524607036) (lf 33539064504365) (lf 33539064504365)) (node (lf 130307497435301) (lf 999889285820432420) (lf 130307497435301) (lf 130307497435301)) (lf 3178801)) (node (node (lf 99517413499043) (lf 9372080991117006307372) (lf 99517413499043) (lf 99517413499043)) (node (lf 1026932878448541828) (lf 6051225685288554807304) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 1135037413527748780) (lf 3457381))) (node (node (node (lf 10134610055) (lf 1116999921649516590) (lf 10134610055) (lf 10134610055)) (node (lf 34637904994319) (lf 891787500996575240) (lf 34637904994319) (lf 34637904994319)) (node (lf 1745093) (lf 999876089398919180) (lf 1745093) (lf 1745093)) (lf 8389615707)) (node (node (lf 14161240211) (lf 1134999474738790440) (lf 14161240211) (lf 14161240211)) (node (lf 134702591025317) (lf 1071955127940530202) (lf 134702591025317) (lf 134702591025317)) (node (lf 140202833862875) (lf 8781388854094412939290) (lf 140202833862875) (lf 140202833862875)) (lf 3547567)) (node (node (lf 52228882915343) (lf 9297996768450533867548) (lf 52228882915343) (lf 52228882915343)) (node (lf 95509714830349899516968988) (lf 999907975236206643) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 9076870067985174806694) (lf 8707755012281399296048) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3522875)) (node (node (lf 6912598055) (lf 9298185936127558189114) (lf 6912598055) (lf 6912598055)) (node (lf 180324806459400) (lf 738665114269679624) (lf 180324806459400) (lf 180324806459400)) (lf 140203773485231) (lf 3285391)))) (node (node (node (node (lf 286739) (lf 3359103) (lf 286739) (lf 286739)) (node (lf 11879653543) (lf 1135012667536048192) (lf 11879653543) (lf 11879653543)) (node (lf 1679501) (lf 8707754990291166740488) (lf 1679501) (lf 1679501)) (lf 2056439)) (node (node (lf 122891) (lf 1116999922857476160) (lf 122891) (lf 122891)) (node (lf 131404458745999) (lf 135799081762828) (lf 131404458745999) (lf 131404458745999)) (node (lf 15101255833) (lf 6493947546356924235790) (lf 15101255833) (lf 15101255833)) (lf 114852675792889672658419772)) (node (node (lf 7895918115861830975622) (lf 136349106503752) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9076653869361316282518) (lf 882802288551682096) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 7181492323) (lf 8781541976481743814682) (lf 7181492323) (lf 7181492323)) (lf 3391763)) (node (node (lf 4362313753) (lf 9298023796645367906344) (lf 4362313753) (lf 4362313753)) (node (lf 4362592305) (lf 1112519965682810988) (lf 4362592305) (lf 4362592305)) (node (lf 1941739) (lf 122054381387836) (lf 1941739) (lf 1941739)) (lf 3162443))) (node (node (node (lf 872488965) (lf 107212585173016) (lf 872488965) (lf 872488965)) (node (lf 128655344124076) (lf 9298185950421209350228) (lf 128655344124076) (lf 128655344124076)) (node (lf 16040714439) (lf 8707502790911056789516) (lf 16040714439) (lf 16040714439)) (lf 7852564533)) (node (node (lf 9961593105864873598986) (lf 1135023667417153620) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 11216124835161333661736) (lf 1112485874513608718) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 8255168603) (lf 7231916388498450808846) (lf 8255168603) (lf 8255168603)) (lf 9408965512754617893054)) (node (node (lf 102815008792731) (lf 1144050654458658936) (lf 102815008792731) (lf 102815008792731)) (node (lf 12416524441) (lf 135801498239024) (lf 12416524441) (lf 12416524441)) (node (lf 15369789605) (lf 1062939679261163556) (lf 15369789605) (lf 15369789605)) (lf 3391779)) (node (node (lf 55528088969251) (lf 864785691287486508) (lf 55528088969251) (lf 55528088969251)) (node (lf 680003) (lf 8707493781512778776584) (lf 680003) (lf 680003)) (node (lf 13429788193594314407980) (lf 999907977518104646) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3277149))) (node (node (node (lf 1105927) (lf 1135014319756378152) (lf 1105927) (lf 1105927)) (node (lf 15906250925) (lf 806229004821676040) (lf 15906250925) (lf 15906250925)) (node (lf 14430150867) (lf 8707601870102859120652) (lf 14430150867) (lf 14430150867)) (lf 2040055)) (node (node (lf 11879456909) (lf 138551552344176) (lf 11879456909) (lf 11879456909)) (node (lf 483379) (lf 1112519959374577678) (lf 483379) (lf 483379)) (node (lf 1567305452923551772) (lf 882783600880680974) (lf 1567305452923551772) (lf 1567305452923551772)) (lf 70926621089889)) (node (node (lf 499741) (lf 8264852999531353325596) (lf 499741) (lf 499741)) (node (lf 68723570860077) (lf 8590426163) (lf 68723570860077) (lf 68723570860077)) (node (lf 61029808136231) (lf 882802288551755824) (lf 61029808136231) (lf 61029808136231)) (lf 3326257)) (node (node (lf 125906229469349) (lf 7084387492795500675124) (lf 125906229469349) (lf 125906229469349)) (node (lf 98530627489893313900199942) (lf 7305604282303086018568) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 62129856929839) (lf 3408231))) (node (node (node (lf 13356032135) (lf 107214463893556) (lf 13356032135) (lf 13356032135)) (node (lf 61027123585039) (lf 1112511162878771208) (lf 61027123585039) (lf 61027123585039)) (node (lf 52232641470535) (lf 7305793435686459179020) (lf 52232641470535) (lf 52232641470535)) (lf 16980599003)) (node (node (lf 810733705035399300) (lf 94567664582700) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 319511) (lf 98417297031204) (lf 319511) (lf 319511)) (node (lf 140202699612319) (lf 8191147086930162090010) (lf 140202699612319) (lf 140202699612319)) (lf 3227913)) (node (node (lf 105014032031887) (lf 8412580074508629049372) (lf 105014032031887) (lf 105014032031887)) (node (lf 8523358271) (lf 1062958371697426502) (lf 8523358271) (lf 8523358271)) (node (lf 16711983273) (lf 8781650074967428808752) (lf 16711983273) (lf 16711983273)) (lf 3350935)) (node (node (lf 15503515811) (lf 1116998268757803072) (lf 15503515811) (lf 15503515811)) (node (lf 876635) (lf 8191147077034557440008) (lf 876635) (lf 876635)) (lf 1144045712696983726) (lf 3359091)))) (node (node (node (node (lf 1106053) (lf 3178881) (lf 1106053) (lf 1106053)) (node (lf 101716168319113) (lf 9372081002112122585152) (lf 101716168319113) (lf 101716168319113)) (node (lf 1695823) (lf 8781650052977196253192) (lf 1695823) (lf 1695823)) (lf 2056403)) (node (node (lf 1206988890263601156) (lf 117660831105096) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 62125695688749) (lf 999897532962947084) (lf 62125695688749) (lf 62125695688749)) (node (lf 16711950489) (lf 8707556835206096961550) (lf 16711950489) (lf 16711950489)) (lf 139105000128748)) (node (node (lf 1261038683667218440) (lf 1144030863249358932) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 8120639541) (lf 891809487940640816) (lf 8120639541) (lf 8120639541)) (node (lf 59930162520133) (lf 999883788262293530) (lf 59930162520133) (lf 59930162520133)) (lf 3522841)) (node (node (lf 1297089473536049180) (lf 1116985074618597416) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 8657575997) (lf 135805524770924) (lf 8657575997) (lf 8657575997)) (node (lf 1925347) (lf 8191246189211708604484) (lf 1925347) (lf 1925347)) (lf 3342667))) (node (node (node (lf 4630618117) (lf 1008913529384468508) (lf 4630618117) (lf 4630618117)) (node (lf 33538393350181) (lf 1135030259722092640) (lf 33538393350181) (lf 33538393350181)) (node (lf 16040714383) (lf 6493947545257412608012) (lf 16040714383) (lf 16040714383)) (lf 16712114357)) (node (node (lf 113810124972175) (lf 1026943873429831776) (lf 113810124972175) (lf 113810124972175)) (node (lf 106114751783081) (lf 135799215980558) (lf 106114751783081) (lf 106114751783081)) (node (lf 14967070875) (lf 8781442890692871716878) (lf 14967070875) (lf 14967070875)) (lf 70927023841345)) (node (node (lf 981871590655615122) (lf 8264843990133075312664) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11585104751532957909018) (lf 108863664209980) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16443613413) (lf 8707745998485074772004) (lf 16443613413) (lf 16443613413)) (lf 3195173)) (node (node (lf 55528894341157) (lf 9371810775139363586092) (lf 55528894341157) (lf 55528894341157)) (node (lf 1859779) (lf 6051171642093026263048) (lf 1859779) (lf 1859779)) (node (lf 139104127639725) (lf 8781713150650979549278) (lf 139104127639725) (lf 139104127639725)) (lf 3211615))) (node (node (node (lf 4764803079) (lf 107213927022636) (lf 4764803079) (lf 4764803079)) (node (lf 97318390243469) (lf 806241099449761800) (lf 97318390243469) (lf 97318390243469)) (node (lf 1744981) (lf 7231916387398939181068) (lf 1744981) (lf 1744981)) (lf 2039929)) (node (node (lf 1812127763) (lf 1144052856904466556) (lf 1812127763) (lf 1812127763)) (node (lf 1532083) (lf 135799216537614) (lf 1532083) (lf 1532083)) (node (lf 1826911) (lf 891790800135438350) (lf 1826911) (lf 1826911)) (lf 116061638510497148122693696)) (node (node (lf 1302559) (lf 6862963500321660567580) (lf 1302559) (lf 1302559)) (node (lf 35738221912093) (lf 891820490371940420) (lf 35738221912093) (lf 35738221912093)) (node (lf 16040911075) (lf 1071953475719888944) (lf 16040911075) (lf 16040911075)) (lf 3506485)) (node (node (lf 8412526040113757855906) (lf 9298023803242437673012) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1035945575865442498) (lf 693629117995892744) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 69826438324327) (lf 3178861))) (node (node (node (lf 40134925950983) (lf 1135014320561684532) (lf 40134925950983) (lf 40134925950983)) (node (lf 16040468655) (lf 1071931485487259656) (lf 16040468655) (lf 16040468655)) (node (lf 12618104422856248573974) (lf 882782501369053196) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 17114816699)) (node (node (lf 954862087519223940) (lf 1026919680751468596) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 1515687) (lf 999897534573559844) (lf 1515687) (lf 1515687)) (node (lf 9371954918371161194654) (lf 882790193923850266) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3195149)) (node (node (lf 122608365592719) (lf 1026906484464451612) (lf 122608365592719) (lf 122608365592719)) (node (lf 8523341855) (lf 108863664685126) (lf 8523341855) (lf 8523341855)) (node (lf 136354878750888) (lf 1071953476928258096) (lf 136354878750888) (lf 136354878750888)) (lf 3195205)) (node (node (lf 8486285992611741450374) (lf 9150539929242110165056) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1679555) (lf 882780298319200264) (lf 1679555) (lf 1679555)) (lf 9372022478413690945710) (lf 3506547)))) (node (node (node (node (lf 1204359) (lf 107215269789760) (lf 1204359) (lf 1204359)) (node (lf 11879653513) (lf 136347495825480) (lf 11879653513) (lf 11879653513)) (node (lf 7449862223) (lf 1071931486695702536) (lf 7449862223) (lf 7449862223)) (lf 9224480056518695862450)) (node (node (lf 774704907479523460) (lf 13087146056) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 35737416605737) (lf 1071933684510515212) (lf 35737416605737) (lf 35737416605737)) (node (lf 136353804877976) (lf 738668408241160206) (lf 136353804877976) (lf 136353804877976)) (lf 115457138711704186634747966)) (node (node (lf 1253513) (lf 1035953268285292644) (lf 1253513) (lf 1253513)) (node (lf 8120639529) (lf 1112511165563125808) (lf 8120639529) (lf 8120639529)) (node (lf 59930162274341) (lf 7231916400593078714404) (lf 59930162274341) (lf 59930162274341)) (lf 3293467)) (node (node (lf 2617548835) (lf 7084333445201925619756) (lf 2617548835) (lf 2617548835)) (node (lf 106115624272048) (lf 5239505895649074839560) (lf 106115624272048) (lf 106115624272048)) (node (lf 68726792478821) (lf 8707863109667572662340) (lf 68726792478821) (lf 68726792478821)) (lf 3359063))) (node (node (node (lf 11074084997) (lf 1144021518205829148) (lf 11074084997) (lf 11074084997)) (node (lf 59927477755949) (lf 1135043453861691504) (lf 59927477755949) (lf 59927477755949)) (node (lf 123159128408208) (lf 8191048000041778364428) (lf 123159128408208) (lf 123159128408208)) (lf 16443547861)) (node (node (lf 927837191354318991) (lf 1144037463741677664) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 106114751766673) (lf 891790799531458574) (lf 106114751766673) (lf 106114751766673)) (node (lf 6510305365) (lf 999877188910546958) (lf 6510305365) (lf 6510305365)) (lf 70927023743041)) (node (node (lf 1286173) (lf 9298023787849274884120) (lf 1286173) (lf 1286173)) (node (lf 35738222026805) (lf 135804584968252) (lf 35738222026805) (lf 35738222026805)) (node (lf 16443547813) (lf 8781541981979301953572) (lf 16443547813) (lf 16443547813)) (lf 3326245)) (node (node (lf 88255274414891845003001860) (lf 1026915280557473836) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 11953940559313576148996) (lf 8190993954647226564616) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 1135037413930598572) (lf 3342687))) (node (node (node (lf 9597689991) (lf 1144021519279570988) (lf 9597689991) (lf 9597689991)) (node (lf 1062946280693858444) (lf 882803942382665736) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14295916741) (lf 8781442889593360089100) (lf 14295916741) (lf 14295916741)) (lf 16712114361)) (node (node (lf 1237139) (lf 85771571232796) (lf 1237139) (lf 1237139)) (node (lf 93091568025198314593337380) (lf 999883785980239898) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 105785658228184424664186910) (lf 8781713106670514438158) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (lf 3227907)) (node (node (lf 6375596055) (lf 6862999529118679597084) (lf 6375596055) (lf 6375596055)) (node (lf 95507501207548606221221916) (lf 1071964470836232243) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 16040911015) (lf 8707746005082144538672) (lf 16040911015) (lf 16040911015)) (lf 3424567)) (node (node (lf 8412526040113757855876) (lf 8265006138411358617658) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8486466157489704943750) (lf 7305649318299359805448) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 110621361578709332567834670) (lf 3309933))) (node (node (node (lf 9740205152082650513412) (lf 105557948629003) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 131404458762415) (lf 98415418540040) (lf 131404458762415) (lf 131404458762415)) (node (lf 14967038103) (lf 891789700623810572) (lf 14967038103) (lf 14967038103)) (lf 8658067579)) (node (node (lf 2080563219) (lf 1026926277821235264) (lf 2080563219) (lf 2080563219)) (node (lf 1466535) (lf 1071955128611618852) (lf 1466535) (lf 1466535)) (node (lf 1843297) (lf 1071941381091983386) (lf 1843297) (lf 1843297)) (lf 3326221)) (node (node (lf 999903581552459918) (lf 864777997390446622) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 17114341567) (lf 1071978764487606323) (lf 17114341567) (lf 17114341567)) (node (lf 7449976939) (lf 1071964470836232252) (lf 7449976939) (lf 7449976939)) (lf 3342661)) (node (node (lf 26940786647049) (lf 9150593972437638709312) (lf 26940786647049) (lf 26940786647049)) (node (lf 1794255) (lf 1071931485487333384) (lf 1794255) (lf 1794255)) (lf 70926084186161) (lf 3408249))))) (node (node (node (node (node (lf 155655) (lf 3219847) (lf 155655) (lf 155655)) (node (lf 10920724719606218145800) (lf 9371972915721065496640) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1053962173398220994) (lf 8781532959386884407304) (lf 1053962173398220994) (lf 1053962173398220994)) (lf 2007267)) (node (node (lf 756688309946753158) (lf 1026927930309902400) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 16040583343) (lf 806234502648332300) (lf 16040583343) (lf 16040583343)) (node (lf 16711868629) (lf 1062926486464200716) (lf 16711868629) (lf 16711868629)) (lf 8658067517)) (node (node (lf 10671546503) (lf 123154966773832) (lf 10671546503) (lf 10671546503)) (node (lf 1368215) (lf 96761050193968) (lf 1368215) (lf 1368215)) (node (lf 1843423) (lf 882790197950447642) (lf 1843423) (lf 1843423)) (lf 3293455)) (node (node (lf 4362330137) (lf 783718698971414568) (lf 4362330137) (lf 4362330137)) (node (lf 17114325167) (lf 135804585246814) (lf 17114325167) (lf 17114325167)) (node (lf 16040960235) (lf 108860241657916) (lf 16040960235) (lf 16040960235)) (lf 3375433))) (node (node (node (lf 1597603) (lf 139651064135806) (lf 1597603) (lf 1597603)) (node (lf 15772115117) (lf 1144052852273938504) (lf 15772115117) (lf 15772115117)) (node (lf 1958095) (lf 7231763265011608305676) (lf 1958095) (lf 1958095)) (lf 8389566549)) (node (node (lf 9961448981879698046982) (lf 1008922877850550356) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 11216124826914795126824) (lf 738668407637180430) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 745555) (lf 8781388847497343172622) (lf 745555) (lf 745555)) (lf 1148555360443678910)) (node (node (lf 85232590831888008332066826) (lf 138548129792112) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953526441) (lf 96765613596720) (lf 12953526441) (lf 12953526441)) (node (lf 13134604257418382180388) (lf 882795691481989156) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3277089)) (node (node (lf 1368227) (lf 9297969755648862617644) (lf 1368227) (lf 1368227)) (node (lf 12953518256) (lf 7231754255613330292744) (lf 12953518256) (lf 12953518256)) (node (lf 68726792429613) (lf 1071964472044535876) (lf 68726792429613) (lf 68726792429613)) (lf 3178845))) (node (node (node (lf 1351813) (lf 1008913530189774888) (lf 1351813) (lf 1351813)) (node (lf 59927477723149) (lf 806221308240166920) (lf 59927477723149) (lf 59927477723149)) (node (lf 5839167571) (lf 738667308729532428) (lf 5839167571) (lf 5839167571)) (lf 1040503)) (node (node (lf 9731956873) (lf 126456924340326) (lf 9731956873) (lf 9731956873)) (node (lf 864788446778294416) (lf 1062927585371848718) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 8389402653) (lf 8191237152325639897102) (lf 8389402653) (lf 8389402653)) (lf 70926889525345)) (node (node (lf 4093878299) (lf 9372080980121890029592) (lf 4093878299) (lf 4093878299)) (node (lf 33539064504349) (lf 130849266171955) (lf 33539064504349) (lf 33539064504349)) (node (lf 9003074083391570215076) (lf 8781713118765142343716) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3211569)) (node (node (lf 125906229436579) (lf 864786790799114286) (lf 125906229436579) (lf 125906229436579)) (node (lf 1630279) (lf 6493947543058389352456) (lf 1630279) (lf 1630279)) (lf 1957999) (lf 3506533))) (node (node (node (lf 11208351879) (lf 1135014320159031342) (lf 11208351879) (lf 11208351879)) (node (lf 61027123601455) (lf 999873890375589896) (lf 61027123601455) (lf 61027123601455)) (node (lf 2007253) (lf 1062926485121630220) (lf 2007253) (lf 2007253)) (lf 8523833451)) (node (node (lf 12147990675) (lf 864785696119324716) (lf 12147990675) (lf 12147990675)) (node (lf 16443187381) (lf 792723697793630244) (lf 16443187381) (lf 16443187381)) (node (lf 123710025195679) (lf 792718200839471130) (lf 123710025195679) (lf 123710025195679)) (lf 3383707)) (node (node (lf 86441664369572064459407374) (lf 864776895194464284) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1564735) (lf 999907980940656710) (lf 1564735) (lf 1564735)) (node (lf 16711999717) (lf 8781541988576371720240) (lf 16711999717) (lf 16711999717)) (lf 3178813)) (node (node (lf 11745435815) (lf 963875879145504832) (lf 11745435815) (lf 11745435815)) (node (lf 745551) (lf 792708305234821128) (lf 745551) (lf 745551)) (lf 140203773452463) (lf 3309935)))) (node (node (node (node (lf 548883) (lf 3383707) (lf 548883) (lf 548883)) (node (lf 11342766217) (lf 1144019866925006912) (lf 11342766217) (lf 11342766217)) (node (lf 15906480325) (lf 8781541966586139164680) (lf 15906480325) (lf 15906480325)) (lf 2023651)) (node (node (lf 221195) (lf 1135012667535679552) (lf 221195) (lf 221195)) (node (lf 8781505959783715618958) (lf 882803942651101196) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16711868569) (lf 693632411967373326) (lf 16711868569) (lf 16711868569)) (lf 139105000128748)) (node (node (lf 1253401) (lf 138548129792072) (lf 1253401) (lf 1253401)) (node (lf 4362543157) (lf 882803945067020336) (lf 4362543157) (lf 4362543157)) (node (lf 15504023779) (lf 891797397205205018) (lf 15504023779) (lf 15504023779)) (lf 3375385)) (node (node (lf 6510092313) (lf 9371810772940340330536) (lf 6510092313) (lf 6510092313)) (node (lf 4362575929) (lf 129750962896947) (lf 4362575929) (lf 4362575929)) (node (lf 16040943843) (lf 1071986461069115452) (lf 16040943843) (lf 16040943843)) (lf 3195211))) (node (node (node (lf 2483101701) (lf 1135014318682636312) (lf 2483101701) (lf 2483101701)) (node (lf 128655344107682) (lf 1135023662652325972) (lf 128655344107682) (lf 128655344107682)) (node (lf 13893165199) (lf 8781289767206029213708) (lf 13893165199) (lf 13893165199)) (lf 7852433461)) (node (node (lf 81605370723245044522893318) (lf 1144030866671910996) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 97318524526761) (lf 78069352521742) (lf 97318524526761) (lf 97318524526761)) (node (lf 6376087579) (lf 7305703364793423233038) (lf 6376087579) (lf 6376087579)) (lf 70927023841401)) (node (node (lf 120409073885339) (lf 1144052853481914492) (lf 120409073885339) (lf 120409073885339)) (node (lf 16711622825) (lf 107764152565820) (lf 16711622825) (lf 16711622825)) (node (lf 130307497681093) (lf 1071946878650122276) (lf 130307497681093) (lf 130307497681093)) (lf 3457315)) (node (node (lf 29140078370853) (lf 8265006130714777223212) (lf 29140078370853) (lf 29140078370853)) (node (lf 1614019) (lf 8781280757807751200776) (lf 1614019) (lf 1614019)) (node (lf 13429788191944845590572) (lf 8781713137456840015942) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3293533))) (node (node (node (lf 1006706695) (lf 1144021519011135528) (lf 1006706695) (lf 1006706695)) (node (lf 11611185293) (lf 806234502379896840) (lf 11611185293) (lf 11611185293)) (node (lf 14698586323) (lf 8781388846397831544844) (lf 14698586323) (lf 14698586323)) (lf 2089207)) (node (node (lf 11879456905) (lf 139651063988336) (lf 11879456905) (lf 11879456905)) (node (lf 417827) (lf 78073915924494) (lf 417827) (lf 417827)) (node (lf 1567320846489042972) (lf 8191246159524894654478) (lf 1567320846489042972) (lf 1567320846489042972)) (lf 70926621089857)) (node (node (lf 4093878285) (lf 711654510547943452) (lf 4093878285) (lf 4093878285)) (node (lf 35738221977645) (lf 12013535292) (lf 35738221977645) (lf 35738221977645)) (node (lf 13208400242012121219110) (lf 891809487940714544) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3375413)) (node (node (lf 125906229502117) (lf 8264979113515059462196) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217785703672605851654) (lf 8191047997842755108872) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 69826572574823) (lf 3457383))) (node (node (node (lf 7305658333200028598407) (lf 954870335466537012) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11879702695) (lf 1062924286098300936) (lf 11879702695) (lf 11879702695)) (node (lf 52232641372183) (lf 8191237151226128269324) (lf 52232641372183) (lf 52232641372183)) (lf 16980598971)) (node (node (lf 954848893111255172) (lf 1116987275252531244) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 93696104730989123072213014) (lf 1112496871106445348) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 140202699579551) (lf 8707655920994969059354) (lf 140202699579551) (lf 140202699579551)) (lf 3293449)) (node (node (lf 122606218076303) (lf 864776897878818844) (lf 122606218076303) (lf 122606218076303)) (node (lf 4228341807) (lf 1071965570347876403) (lf 4228341807) (lf 4228341807)) (node (lf 16644882660) (lf 999895882890199088) (lf 16644882660) (lf 16644882660)) (lf 3408193)) (node (node (lf 11745419399) (lf 1135012667535720512) (lf 11745419399) (lf 11745419399)) (node (lf 745483) (lf 8707655911099364409352) (lf 745483) (lf 745483)) (lf 1076488969238724782) (lf 3391859)))) (node (node (node (node (lf 1204357) (lf 3277185) (lf 1204357) (lf 1204357)) (node (lf 12416524453) (lf 123152819290184) (lf 12416524453) (lf 12416524453)) (node (lf 6375989319) (lf 999873892657643528) (lf 6375989319) (lf 6375989319)) (lf 2056371)) (node (node (lf 1206988891270258698) (lf 123151745351691) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 35737416622121) (lf 1112511163147206668) (lf 35737416622121) (lf 35737416622121)) (node (lf 136354475983060) (lf 8781343811501069385742) (lf 136354475983060) (lf 136354475983060)) (lf 16980541676)) (node (node (lf 10268893321) (lf 1026938372449140822) (lf 10268893321) (lf 10268893321)) (node (lf 4362543145) (lf 891811144321777712) (lf 4362543145) (lf 4362543145)) (node (lf 59930162520101) (lf 8781713113267584204826) (lf 59930162520101) (lf 59930162520101)) (lf 3162395)) (node (node (lf 1297089473536049176) (lf 1134999473396514856) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 4362543153) (lf 130850474541107) (lf 4362543153) (lf 4362543153)) (node (lf 2056427) (lf 8707755023276515573828) (lf 2056427) (lf 2056427)) (lf 3342675))) (node (node (node (lf 4630814725) (lf 107212853608476) (lf 4630814725) (lf 4630814725)) (node (lf 26941055082509) (lf 1144037459111051360) (lf 26941055082509) (lf 26941055082509)) (node (lf 15101190289) (lf 693631312455745548) (lf 15101190289) (lf 15101190289)) (lf 16980549861)) (node (node (lf 783713206245908614) (lf 123158389456992) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 97318524493969) (lf 882803942785318926) (lf 97318524493969) (lf 97318524493969)) (node (lf 14698569883) (lf 792711608333107214) (lf 14698569883) (lf 14698569883)) (lf 70927023808625)) (node (node (lf 981886983952629915) (lf 8264852997332330070040) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12819325083) (lf 122052099407923) (lf 12819325083) (lf 12819325083)) (node (lf 15906676933) (lf 882795695508586532) (lf 15906676933) (lf 15906676933)) (lf 3227941)) (node (node (lf 88253503491431971867082756) (lf 1008900880974020652) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1613893) (lf 6493893499862860808200) (lf 1613893) (lf 1613893)) (node (lf 139104127590605) (lf 1062971566440939614) (lf 139104127590605) (lf 139104127590605)) (lf 3277151))) (node (node (node (lf 1543626759) (lf 107213927350316) (lf 1543626759) (lf 1543626759)) (node (lf 130304007577765) (lf 792708309194244104) (lf 130304007577765) (lf 130304007577765)) (node (lf 5704933445) (lf 7305703363693911605260) (lf 5704933445) (lf 5704933445)) (lf 1693419988264583224)) (node (node (lf 5570224147) (lf 774702708455473176) (lf 5570224147) (lf 5570224147)) (node (lf 1466531) (lf 806241100657721370) (lf 1466531) (lf 1466531)) (node (lf 69825364451359) (lf 8707863079980758712334) (lf 69825364451359) (lf 69825364451359)) (lf 116061638501487749844697152)) (node (node (lf 2080595983) (lf 7084324429206577840156) (lf 2080595983) (lf 2080595983)) (node (lf 68723839311917) (lf 999906875724562483) (lf 68723839311917) (lf 68723839311917)) (node (lf 15504007367) (lf 96765613670448) (lf 15504007367) (lf 15504007367)) (lf 3522869)) (node (node (lf 8412490009117514285188) (lf 1008905279020531764) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 963883583311200390) (lf 6493992579054663139336) (lf 963883583311200390) (lf 963883583311200390)) (lf 69826438324271) (lf 3195245))) (node (node (node (lf 40134926082057) (lf 878307492936286266) (lf 40134926082057) (lf 40134926082057)) (node (lf 97318524477583) (lf 1071955126732570632) (lf 97318524477583) (lf 97318524477583)) (node (lf 14967038163) (lf 8191246158425383026700) (lf 14967038163) (lf 14967038163)) (lf 16846119099)) (node (node (lf 954862087519273092) (lf 1026922979286351930) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 1515671) (lf 1062939679261089828) (lf 1515671) (lf 1515671)) (node (lf 9371954918371161129118) (lf 891797393312808986) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3244301)) (node (node (lf 855771350710796430) (lf 7084324430306089467934) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953575611) (lf 135802974634054) (lf 12953575611) (lf 12953575611)) (node (lf 16644882600) (lf 891820483057057852) (lf 16644882600) (lf 16644882600)) (lf 3227973)) (node (node (lf 1384489) (lf 9371900858127027437632) (lf 1384489) (lf 1384489)) (node (lf 1794253) (lf 891787497708158984) (lf 1794253) (lf 1794253)) (lf 70926084202605) (lf 3539315)))) (node (node (node (node (lf 1335431) (lf 126456924602470) (lf 1335431) (lf 1335431)) (node (lf 12416524425) (lf 138546787516488) (lf 12416524425) (lf 12416524425)) (node (lf 6375989263) (lf 5682236762817187397644) (lf 6375989263) (lf 6375989263)) (lf 8389599349)) (node (node (lf 918820095555379332) (lf 136352529055816) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 62125695672361) (lf 1071955127001006092) (lf 62125695672361) (lf 62125695672361)) (node (lf 136354475983000) (lf 7231862345302922264590) (lf 136354475983000) (lf 136354475983000)) (lf 115457138711704186634616894)) (node (node (lf 1515673) (lf 125353990160484) (lf 1515673) (lf 1515673)) (node (lf 12953526453) (lf 1062947930162167856) (lf 12953526453) (lf 12953526453)) (node (lf 64328208785445) (lf 8191147092427720228900) (lf 64328208785445) (lf 64328208785445)) (lf 3326235)) (node (node (lf 10699552943005363372067) (lf 783720897994670124) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 106115624272048) (lf 5682227753418909384712) (lf 106115624272048) (lf 106115624272048)) (node (lf 68726792478765) (lf 8781650085962545086532) (lf 68726792478765) (lf 68726792478765)) (lf 3408215))) (node (node (node (lf 13221568645) (lf 878307491057238046) (lf 13221568645) (lf 13221568645)) (node (lf 59926672416781) (lf 1144050653250650224) (lf 59926672416781) (lf 59926672416781)) (node (lf 13826097296) (lf 8707556834106585333772) (lf 13826097296) (lf 13826097296)) (lf 16443547829)) (node (node (lf 927837191354310790) (lf 125357412712548) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 106114751733905) (lf 999897533097164814) (lf 106114751733905) (lf 106114751733905)) (node (lf 8389353557) (lf 1062927584633257998) (lf 8389353557) (lf 8389353557)) (lf 70927023611969)) (node (node (lf 1946378253) (lf 9371810764144247308312) (lf 1946378253) (lf 1946378253)) (node (lf 35738222026797) (lf 129749620326451) (lf 35738222026797) (lf 35738222026797)) (node (lf 15369543845) (lf 891802894763343908) (lf 15369543845) (lf 15369543845)) (lf 3375401)) (node (node (lf 88255274414894044026257412) (lf 9298185928430976794668) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 11953940565910645915652) (lf 8707502788712033533960) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 1067481769849749676) (lf 3514795))) (node (node (node (lf 10134560903) (lf 878307492130979886) (lf 10134560903) (lf 10134560903)) (node (lf 1433647) (lf 1112496869227397128) (lf 1433647) (lf 1433647)) (node (lf 1745107) (lf 792710508821479436) (lf 1745107) (lf 1745107)) (lf 2039993)) (node (node (lf 1269907) (lf 864777999537930270) (lf 1269907) (lf 1269907)) (node (lf 11363716799950966136882) (lf 999883787658313754) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 105785658228184424664121374) (lf 1062927585975828494) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3252619)) (node (node (lf 4228112399) (lf 7084360458003596869660) (lf 4228112399) (lf 4228112399)) (node (lf 95509714830349899919687708) (lf 1071964475467087940) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 15503777959) (lf 8781532981377116962864) (lf 15503777959) (lf 15503777959)) (lf 3473719)) (node (node (lf 2751782947) (lf 9298023806540972556346) (lf 2751782947) (lf 2751782947)) (node (lf 40136939708425) (lf 8191093033839028895752) (lf 40136939708425) (lf 40136939708425)) (lf 110620845065368920025317422) (lf 3342701))) (node (node (node (lf 92919001391241) (lf 107215269199936) (lf 92919001391241) (lf 92919001391241)) (node (lf 131403519221903) (lf 74775381598216) (lf 131403519221903) (lf 131403519221903)) (node (lf 14430036119) (lf 8707863078881247084556) (lf 14430036119) (lf 14430036119)) (lf 8389615725)) (node (node (lf 5838725143) (lf 105562780860480) (lf 5838725143) (lf 5838725143)) (node (lf 1466519) (lf 90168543830052) (lf 1466519) (lf 1466519)) (node (lf 8657838175) (lf 84670985764890) (lf 8657838175) (lf 8657838175)) (lf 3162383)) (node (node (lf 999903581552427150) (lf 9298023791147809767454) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 12819325103) (lf 1071978769118249054) (lf 12819325103) (lf 12819325103)) (node (lf 7315742819) (lf 107760730013756) (lf 7315742819) (lf 7315742819)) (lf 3162439)) (node (node (lf 31338833158153) (lf 9298167925027583557696) (lf 31338833158153) (lf 31338833158153)) (node (lf 1925327) (lf 74775381114888) (lf 1925327) (lf 1925327)) (lf 958563) (lf 3449251))))))
set_option maxRecDepth 524288 in
private def p30592 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x147436f4f418cde08ba79dc05f1e753cfe28981f71e7b15242b94f3b80c20c3279cc57d0bc137a6742807b063637a271bce3704053cde71185aa813f00e404f4f3588aa0222378c76d0de10226235810f0931021e043801501113cce2c9827504553cc634584ce9bdb0154742421785de18046f6875a83bb085c18641d583ba00640ea4f2f864203b2796c16906193cae39181949e531eec199876b06c1087e10f830c8ec70bbc3b887629e4f1ea42674719900e1c62792c4670c393b262ca8ec89c8f0c340338281017d1ea672387a89e4715e42bb850f0ac93c861d78409078530de0a58143186d3c7e37586f5900e1bd278ec6931e370e6434189029e330e643418a0c9e2f141c21d404b875e012c1e24f158d0635fa6e3c2d51b8d1eb63d687e50ef13c4e00e80b89e2319cc3544f0f8d1616b2786ce3f0be13c2e70e82a89e130a141864f0792ce026c4d6433b85aa0e0419d4f0585123712781c68b12053c0633d83609dff0f9c3438efd8a0a133a77dc2d506753be6144859304553bde28289fe9deb0b6c0794ef387220aa2778c5970c393bbe0d1822e8e9b1db43a64eed85c6074a775c44d0c393ba62c98e808fdf1fbc3004e999d3225c2773c04102a2037c07a4ee5803e075a766c2890b263b32771c6a10c393b8616d833306b93b7e37c872703313b76065843c9db7030c21e4ed9876a16542034ed58b2e3b5276bc05d018e02e276ac5950c393b4e1448ea88e571db43954ed18b22163c30e4ecf87220652766c231003e02fa3ccc3af007e0f12388c25f02aa02fa299c7110f3111a61e183c508c211a4299861d096616442034ecb821e03ba09bc4b5026d3b260d482309d5f010c7574ec7876a1872762c24f1c5d3b0e0d182289d83068c0e94ebf89fe133a75ec2db03813aee193839e9d730b8c0794eb7803e3a6a714c24f1c513a8e02181a31d453ad60618e289d6712d409d4eb180ba031c22247698fca1da237ec76d0df93abe12780a28e4f1f943934ead8b263a0e1188e8304593aae40387a89d53164c2f84ea78b2608c401384069d4b164c2034ea3849e074a750c14d099d3a7e07f831c9d3b0d841998e9b8b2608c274cc9b30136240a74bc02d01293a561fb83f31d27194c32784f09d2305d41c380be9d1f0fd41f98e249d1b068c0144e8b87f20fcc744c55b0bdd3a1e13f80ba8cb7196c30e4e85805a01f238dc7e50e353a0e0d1825c9d03068c1184e7f807e021273ec1a303ad39ee73780949cf31a2c123814f0b5a374c04b4e778b5a39d627c87ae9ce70fd4738c2d905ae00a2737cdd30b5939b60fe81b69cd7156c1ec4e69851202ea3a5c7bb0e95396601a8e589ccf104c0514dbd843e046c04247dd83c636f227cc7bb0fb913d627c83fd09e938fe32783831c7d1aa632786a88dff1bfc40286e88f2b1e541f846ed8ff21bb2732c7010faf201c3eb476f8ede0b7a731c2f705e605da406c80f101939862578165024d397e72b80949cbb1c043bac8070ee9396e38b86f29cb3024c1dd8e578dfa1db43be4e55860e05da729c7830ff21c0a728c6491b791d4608e80808dc31b843a882de9c9f14a430e4e4d81fe111c2394e4b88f613ca3cec37b074918861c385ee863b19143108dcd0cae0c743ce4de984061d5e1778de90e7d1b96372875685bf0b2c16f48018c9e19a4352431d901e1fea16ec31d0c8a0b723a1c7eb0e851ff631b869085bb081c32b87430fd620020d7c31d0c8a0b2c31181af0cae0b7472087fc82fb0e240bb417982f20c0c0be4e498dea391e40387249c8b184c3474e438c761a423f6c37d07491f3e3f587ce8e23202c38846e78dce1fb4300470f9c6a1c3a3b7c76f1c83202c3a84e3f8cea1aa23acc6e70eb20bba3e5c80f0f9538f6334861c8e27157418646e38dc61c4a71dc2d50c9e19d430e42eb85a60baa71cc11d010938de3e5880f0e7d38d6407879c9c6719a43534e318b1a38be0d1822a8d2f06840fa46938d2e181434943a78c721a521d1c3a705e60e8a51fca0b147a1ad451f4e2d81be04d2715c37d0d5138a60218dd09c4f010404f4e2588f60f5a711c7d90eef1fe43bb44758c9611d26e1c0451b850f661d883d884ab09540504e21806608dc04a8e1f854e387637a88070e8d386e13a85ee8dbf025437b86df0eee0ef270cc6f91c2f1f943d64e15875214741de4e138752147401b83bc9c2307b40f585ee9c1f16342034e0d8b0e101a705c2530b7d1cee3dd873a9c13161c2df4e0784d202aa702c429087d380e25a84069b9f00cc6e780949c031a2c2d74095811602526fdc0cd1bf537fe01b81fd07be015403e4dfd84a63742055c08d015537ee1258dd09bf309cc05d4df7803e00646fac21d010537ce25f85ae9be30cbc1104def88e218043cf8ded90161fba3bfc8050efd37ae2fc85aa9bd3203c3ac4de78422020a6f2c4a509bd375601380191ba9378e02d80aa9bc308640414ddf88163776213843e9b970e243348dca9bb71bcc6ecc8050dfd1c5e40287169baf1c6440387009bab10241e24dd38fba1eec37d4dd1881a02826e7c1bb0dee1cde3fc8736888b10a405d444388860fcc2224dcd888e11c26e5c64f09d61aa26e4c65103d20c326e3c3830cea0cea6e2c435017d370e20883c49b83193c2f38dbf83e21592106c21b041a0c321cdc30f067a0e6a6dec5090a9d) (ReplayFast.packedGroup 6 0x385c1f850299f1a3fd4813c7090f6140962cb8406a047177c3f387069ff3055c7304deb8a3a087e2be8dea841f083c10f412182423fe2810c1a3066e08c280fc41d0eb509de05c8277017540761dc8886a0370a2c146830c9e130a047844277870a09da7c6c5011f19406637586f51d11405e404868c838f071c01447658eca180275cc11f1d714056032806706193cb60b68f2ca0273f2c2034e3783c638dc3ee5011881e3df23d2c04f00fa01ec027841b0152056c08987a4a01f103c7b447a59fea106c6f183cd015207840af81890ec61e942388657094e1332806c33706191c6e25581570e36049a805c11b1e75402600f81d8a00f1d6439f8206a00b0cdc801c3390d4d400608f811906193ebe1d88fae9fff3fd40c98ffd8e4e1c127fdc537078138e601d8e389ff3045c1864ff780da0c327fac41f02c202a27f9c47708a53fc602d841b02ae3fbe09f8fed81523fae6ed80929e9b068c7a64e038b0e380a7f4c04f00f53f9e7e780929ca70f3c72980a89fcb164c7014fe3845608bc0f38fe186fe0a3a7efc4ff09953f5e2098fd69fbb01040514fdb8ab615ca7ecc41304b6010c0514fd784a6028a1edc55f07b53f5611b80949fa706a42884fcd9f9a378a320c0ed0c8203ba734c4351cd1201606f88049fa302547e7ce5707793f3638086f501293f2e2c58fc98b1218727e3c0ed01de19041754fc5879e097c7e1c5490bdd3af622a83b91d7a03c27e0c58b0b12118a7dfc28904613ef63af87b49f7718c43484fb59f6a17027dcc4b9067204e27dbc24d0b7d3ed629a86909f1f103c7c74fb38b0e39aa7d1c41f1f453ec607084529f5f161c7a440f7879e394c6f140f181ee005c0784fad83463d127d5c58d049a08aa7d4c4b70c393e9e3e687bb0a413e9611b8dff1e3e3a5a7c3c7010e061bd43ba86ed1f0e3a5a7d1c16501513e862c685be9f3f09442df4f9d84a602827cdc24d043a0b027c2c251034608647c24f998b1a09347ba4f978e021bd404b4f958de60262727c5351c9d1f1629087c50ec13e4e1f983ff0b7d3e463e787309f1f14dc232c46507813d7e2108f5e88c71174231861c825712ac0954f8d894a13327c5c77d1f131bf40494f87806a0f7c6f681b107793e1601e853903ad3e0e29c85be9f03097c7184f7f86fe3bea7bec03f1ed13dee3c08f798dea024a7bbc6390d213dd620785370b7d041e33b833a8207040c08380289ee73764054471b8e361c140544f718d0617f42d84f6f803a02027b6c55b07a93dae295861c9c0710c47014f6988ca0f0a7b3c06300513d9634185fd0b593d8e23d83d49e9f3d3c1de4f6187be0eea7afc04f1c0d14b60d2852c9ebb09d42f84f5b8f861f327acc46b07a53d5e13980bc9eab12943ca4f53834200a27a1c55d0bdd3bfe1f684ce9da700641154e8f8e2e12ac74781269d9b1cbc4094e8f801e1d6a746c5490d32176a744c02d012539ae2168e889cc3013c0544e59847e3a5a296c52d0aaa1442726c04f015538961ff822a9bd310bc03480be9b9b08640424dbd84d2378a40cc1650fca205e00380a8901f15f413485e0901710bc03480b8900f013c3798dd90155201603183b11d191ffe21a8ecc8ff3067c3b047f7805a37a23fac08b1cb11b7e01a86de8fe70ea47a147f1829a3bfa3f7c03b1b791fae3258e4c8fcb023c73047dd8c921f723f0c42b1c49154632485508aa719242a9454f8c92153a1ddc3a907750efe1d483be877b0ea41de4335859a0cd2238c64b08e1195e3258dcc8c8b191432b44738c9611ca34fc6470d3d1a76323869c87a70eac1e94125811e0492095c08f025504a6047812887970eac1e543d187560f421e7c3ab079d049e0478126815b023405642e185960b82053c08d014d02be04680ae8153023405443cd87560f321cdc3690735024e0458092812f022c04b4099811602623dfc4351da51e360318e8e8ee310b4735470d8ee21c323b2c7710ec91c563b887148edb1ffc3c6472f8ffe1cba39ec76d0e791c7e3b6871e8e131db4384475f900e1d7a009c80700251cd640387348f471efc3d1479b8f7e1e6a3c5c7bf0f15067e3f5819e8f8b1fac3e247898fd61e223e1c80b0fdd1c2e405870a8db7202c36d47bb90161f0a06dc80f01b51ece3dd88188ed71eec3b547978fca205a36ec7f90db91e0e3fc87828eb720143ad46d9900a1b623c9c8050fc11e4640287b28c031fdc300478f8fea18023c6c7f10c011d863f9860088971e5c22543f18f220fc23afc78f07e11d763c983f08eb71e341f842ef8ec20bba398c75f05dd1cbe3ae82ee8e5b1d6c177419f8e5e067a386c731033d1c2e396819e81b71c2c06d46db8e1a036a009c6db00251b7636e80128db31b640094de3883602346f14e338c9e38ca715c64f1c550f761d883dc87ab0ec41ea46a58c9e1a92356c64f0d591a9e32786a688a70ecc22943c3875e0f0a355c64f0d5536fe3288dbe8acb19442b243db87620f6a1ebc3b107ad14461da851087830ebc1e043c5875e0f12241c65309053b5e2148ed69c6309447184dc3875e370a7a8c069085e37e23dbc7e50f6d08960118225027138be1248e2e9e9f1dd43754f4d8492075a7a5c21303ad3d2621684069d1b00f47464e4b8856392a13bc27706191f9e3dd87e69e8f14ac29d861c9d0f10d47434f45808e075a7a1c035048a)) (q (ReplayFast.packedGroup 6 0x11ec25a801d09f5457e19b8228a2bb043c0cc515b87f208ba8acc233027a025a8abc4030051455613f90a68183092c060515380ae056c0545151823a021a841d08300f5453e349890ea29b1a6c48844e18842058434d84e11fe93b9600a8ee48bc31c1c3f385e0a297106488d5149807a3d328a3c42101554516211914380c60f628a0c7bd0e1202a289fc423087944f62558157025144ee02e8444a27300e46e844e18e0e1c143f387b709be13841f6846b0bb615241ea51378d0e0d8289ac157032a1c9439187191bb202b405383e72267001c0935131829a3b3a897c0690ee1150e70c80968a63150c298861ca11b0fdc846512d8d1615f4737455183c614242a8512b82c22552894c15f1cc1447620d911ca227102c21f505b8dee1bb4379877f00aa106403d808907993bbe1288eee809710240254fc58afa16143e24ed38a72104c12d8e089c4b016c6ec877f1f8a02aa060c0c104e63b4c05080150032389405d4ed384e60fcc1fc8ed320b5095620680cd04a943c628390f0a14300e406584232142444a893c4ab0286049a892c14d0a021294798512382920262890c0350775447e20483c09eb714242c08f5b1ca1410e25287911bb214047fa8161009a410a88ec77f1bb2016c86080a908d6434288dc055079d446611f8094a22f09142d551158a7216f2889c40d1db93e260a58453899e3e243d840e581ca114a888d0cf0131443e0a5910da19e025a32bc0ff0cad442e206809ea21343a40bf43db80da0f6a7fbc06b1fed441e20883c2a1f30e5487c5105871204ea502c69b0bb527d64fa83b914093aee15f8ebaa207109c21d5101823a128287fc05507be01ea87ec21303a943ee011801901e5125e23d8496940f109421d49f793ee281c1dc89f0a1f30e646a94f4987623d227b6c069085e0f5a4b6c42d1ed925a64b38969077225b287bc329074143d60d881b306c943ce00a9008a1e3109421e49a9857a0e8a4d1c04701e6008c0ec49a188d6255e20d90c092a704f40784919884610ea489c24101310d664838913077224621aac4eb06a30e24355434b86aa0d641a589cc868f0d441a08953067a255a1a0c35106820d1c4d14955809e420c03e435192aa26841a889a89357348462d49a7a1e226cc4d3833d135543c687889a90692268a878c34306a62682143c03501290a0e14182870619206638b8dd9083e206224dc6530c9a126a877c04f00b62ea27f3c0351fcd04160828028a1b7436c62950ed848e091468d4d21a1da354c1208d20a1db08ec11b8d2c989b08d462650eb809e029a874c38507023a6a873c05b083602ba872c23f047208f462350e3806a397c1dd50e1880a0ff486fc6510c9e17aa86ec04f00f9436e1218c44a1b3011c07646df87521b7a6ebc2a920ea378a3f2cdd70fc9419602380f101de0b4c83250d79e7602123f0c3b1207e1f8403480d0a1ab013c7b986f2a1a708fc2fc85aca1a305542794817902e049a867ce190999433602d83cea197103421f50c9806a4212863c0810106079c09050c5885210f2861c69b09bd39be7378098a183016c1e650bf8b1a08ba85ec7ad09a10a4e016804f1c9a02a4742807b06e203e414981e10fed42ee37d8707012a000405450b980aa0f3285bc145216b00d404945c5810a123c1eb45bd8b7a0fe42e242dd80ee0b72859c4e91c5507ae0148e7103d60c32335c66b0cda101a34ec3730d3942c60318770a15f164c71750ad8cd21a3a855c6230c8942a61bb8efaa14f01a421780baa14b198434e50a38c4e0c641a982dea143018c1eb848d0101427e2048798a13b161c2e0509b8cd21aa275fc40b087538de2528ebe9c2b1bdc37a87771c2a38dc1de4f879f0e393284cc033212f091404a50958002024a849c4531f9142467ad854ea11f15ec33d85c0a0931d6c3ea85ac84ab010c12a4e3780aa1bac3c0807b00fa0f3c18d8e36a067015425290489c5b40cc716508d880a16fa3a0c7bb0e81422e25a908982a238b2843c02d210b052c04950839ee61ba2840c3f120ff385c265507d8c9a15c27e4c5c50b7e19ac7e44ef58dba1bda39ec4050b751cd60ab80a88db71cf43ef41bd8db61cb2009c735002606f40698ef4a0f710cc279507989561d7a83bc2a7015a41d66ec8744a0e7107c0b080aca0e33764828506f803a0212836c4b502fd41ae22f861ca0d31f643ef86ed0e6e1d340dd82ad0012063403c50678062106c1ef8e611cba0ef2822c63f20893efe2c98fbea06b108481a506581ba0c32831c11f01dd3d3e1ef80311e9d41863378efaa0bf043c0795055847215f482a8deaa0b70304125905aa0bb1bc403e505b84e6028405d83f9003e08aa7a7cdff0a3a3d3a812c4b32049416625984b12059415e02084111ed1415627c875ca0a700dc28e83bea0a3016c20d80a8a09f11fc1eb504d80620eec826807aa09312a4253803107be0f3403d80fb2091167e2cf84cea09b1154765504b806e14742d784bf077d405e3739016a0930eec1de83cd079e11642848deea08f1ef43848ff4a08b073c175504389b611ac1eb504184d202b281fc0632071381e2108e06a07b1a0c28284d2a07701a481cc3b10fc140de33a83830d4d40d60aa8e6089f704ec80284faa0670e0409c425984b20282818c239043d40be2cb84629fff05842808ffea05b14bc2a0861ca057) (ReplayFast.packedGroup 6 0x35fc7108c6b0062025437b877722da46ea8e4c445017a0b04161806506f608328ddc40b002235fc018858d0b7e17042898637077a0f7c6c383b1084646ea8b6d1391a6200446bf80311c4231ac04a86f30f22376437d874b08161e9404583a90b1a09346ab8fa503fa3d7c6c38cc30762108c034840708760f5c25184fd08d6138c6c6841d0eb613642e585d7054d44e612885391f43102c7d04b51894a133a5a6c40b04ae16347c1453b81923d42098c0111afe3884635808b07522d345a8814b08ae12fc261853b083a10640984f35883a3632763c3b31d8d1e966c98427002235fc7108c6b00620ea42c987a52192052c66186f30dee0a243bf86ed0bde152479a912f0fea361c22a8055223601ec1e88417021e11ac6c691078a0e12627b5ce210f4a31aa79ac4271c4231ac0088d7f07be361c89791b49c43388420691391e6a1ba43bf86eb0eea00446bf8e21081a00c41ef83bd0a26440c6c98419229615240088d7f006210ec2b98429084a07dc661912b1b193cd60088d7f1c4200c476d8cc3009e3dac38087030eea1e0c8838d8707be106c03d83bb1e6a4302883ce21202f103448c4f6b9c423b6c661804f081a3fd45038d8c9db710342148eda9c4313f40088d7f07522d345a885071b1a12945a98cc3011a013c8a0841f02c23fd423587010e0a1d7c3db84df1c420f7c6c384230af60f5c1ea855b07b6007c6c9857d1b22444c129822f045603347f04e21894a107c1d4808d009e3fd4380875f0cce1c0c3c186ed0eea4504018912b07760ef403d845908ae142c088878f0ec21e8c3e784732236078c2ea8e5096a7030c5a7c429219514ee267875b0b3a142c33190168263363481d8d86802304c402280111bf6355a295d1990dd100467b58131008a3e3c6c8853f1b86441c69885130a7614ac11c81fd1c42364c008842922da330a008cf8f1b2200bc0fe8011026210445a98b4f1db1113e00481ba802315f411c8b53169e128c227861d096612e410f8d8d19fe1f6427c841d011e1cdc3ae8011037538860988045220e11546e1852b0a7610445a98b4f084e37740618e209ed704c420880451f1e36445a98b4f0bf2364c213843f1b86441c061853b0a561154710ccc3009e3884227861d096612e46c68cff028640a2710c13108220ebc75241319f1e36446358e210262355c2fc8d931ed6472a098c1311b0e108c8e48c6b019246d2710c1311b0e108c6358e212369473604a902f8de637647fa4e2198d600b47c78d91239203246ab91190df613e411f81311b0e108c2048b53169e14fc8978d3104ba364c0fe8e21043e097c2898dd5223e08ac2028ed89ec710bc0348273005202fc115822901be165c19d4e8d885611ec7b18e8d09e904c68178d5700aa472463580c9198604c46c691ad9fea1c0437a9086a05f3e3c6c88c6b005a08fc88c86fb09f2102429f8d311ed6364c8d6821e9db30ebc2038ed9205d386e2c98e1aa39331ac8e38d872392472e698853f8a7e012a8e4c40900aa3e3c6c8802d048a02543798dd9087e10a42128cc31fea36328e3c409238b108c21f51c3890a0f528e0c48507ad46fe1d584a5082e1d6a8dec51307813fee2078ffaa37719ac34851b98b1a08aa8dbc41f208546d63d28cc2826331ac21287a4820f04c408351b3846608aa860c3df218145060b0841f0a0212948a047a5809e421c37986f71bb21bb47fa8d8d0f4a364c2108e6102aa055c67f84b50a0e46c627b9005235f037c09d51ab88f612623d2c7a5235635fc2048f168f4b421c37c8e170dee1ddc379877f1bb2052c016804f169a2d4403d810f0f4a141c6c3847b087612642048455224235fa8d5c3df22d6361a82ed05d0ef9407e252901e9ed7109c20483af16a62d3c8d5814519fe01241e183c50c7a1184768840709723daa8d5d1af084e09140198409075e026437d86f909f2385c8d58427081210ec27e84cd08aa01241e151af881246b62898464a357087c6c984a31d4944ee8649087230235fc5ff823f046e427c6c885451a6144e648c8d868be7032c08e85f3010d431e06591628be72d3c5a98039019641dc661840d1bba364c89c81f7043a355c2f990f11b1941de02e8ed7218e44ea2f9c42104d208cc0b090770bf2094c6c845ed8be60ffc2f651a981be04ca7a9c3b100da3d4a8d3c47d09e517a62f285e9080d42be13a90ae986f053461b51a580ee081a8d1c62905bd468618f90d58c760baa34fc3870d55198635a86610d3d3a2686a8e88a12f050c89a45e18842178272bc035212e395c829519f9dea02528cec38721354066016804f203201f28c9c5131fcd049e8c98126a3370c9431a82eaa333106c71251978ed21be28cac6a90bd5464e1f380a8a323203439f518f8dda01e2863c385218d46360659138a31700ec3a85189855a387404b5141a282136a8c3c7090f794616144913aa3070e4c34386d4a303052c04b517f854e0c5c154517d9af608ec638517b846a3bca8bcc0331fa945de03b818913d145d603b8190a2e707f411b82aca2e3014403c516f80d200a2713c1511c4d45b67af826920e945ae23d896ca0eb41d41535169818638a289bc393226d459e1968220a2cb10bc034880b07ae055423584daa2c7103487846e18e5a18b437045f58b2617d28b0c42b1ec517862f080aa928f266c03b894689f7))) (q (q (ReplayFast.packedGroup 6 0x24be49689050d8a24ba5bec23b012a1bec3b5878c8b8b15cc2bc85c50ac906fe01a8241037e02525b7c21d019e021c16082c706f243da5b2c53915d52d760318e3892b310944ac4b338846444a591c0cf22252c661bc828e962b17e42ef4af39faa08dc0dfc6fb0e7606fa56ec58d0b812a7637e90b494df08640434a45894a136a402c0cf1bed0b261d884230816383a095c2c9024a10841d4808d0256129454e412b82562bcc56e8a6f023a00ec1d4808d2192052c37d86f30c421cec026805b1c7202045b281f7019e108c4028b19148a08dc6354af394de047401d83a9011a40fc864814b0df618843b5804d00b602040678b150f1a2cca54ed0c90a0205843798dd90f221d6c53ac0ad0bae137a537c3a9011a2a745378a7514c129be5918a6f08162bca591cb2314b52d1e27f90c29647053c12390b5232e35fa579c42305920494210843b0a0e299c86490430de52bc6068843e859302341648a750752052c31090b5009a1bec3b590b100762ccc3c68b1515c7033c6fa4a758752023453a42c9875202341648a7580b629d2164c3a9011a0b245308a9d809e29d60a58620859302343b88a75084e0ea4164801d002a0134310813d153a3fdc4b6855b09020fe421d8485091a03ba54ec55b0cbe15dc1968f2e94eb194c4b64a4595e240fc8db8af28feb00f45ff478d8476355a095c145216e396c16882cd0255188616882cf006a3bd485a44818c4217aa0e5c773077904960e58a9d05a20b3438e8b5d0fea42d4379871709022b8c0ab812489031c745ae83a903962a7401a808d05a20b3c3fa90b50de61b64026805b16de013c53a842307ae45141d88a45059200ec06f802903da1fbc3c6815502c22df425a8481201a04ea57dc5350c391e3638e8b5d0752072c54e8035011a0b4416787f5216a1bcc36c805b16de013c53a804d0df21c9c211803b168e2bec27e850108761e345be4afb832644c40878b23019e02023fac1cb02962a72399c0491ed11c7602484091ed106fe16782cb006606fa1f5c3a90fe9072e0e5804107d6104620680a287d70fac59182cd059604f40a88b4715c60e4489e871d0ed60d7c3438b9687d7072c066824b808237420e5c1cb1646092c54e824915f6052c0e58b2304962a74119803301321bec1f5824d17110fae3b582331afe2d1a0e5c2330396094c1278b4717122bec1f58a7500721ccc6c6803716ba10441e18455029a1a2c16682cb06c61dac3b487af0fb6364e26883ed0b5d36360e582531712093c57d8233168e0fac53a8733059e0b2c0df868b0e721da416682cb06c604f469847338a2614745ae84110f310fae04682d1059e013c0178d870e661cdc36c87d907520fac5ae8dc30a2616ac2fe8b96839708cc54e81cb14ea363437d8e969b1b00b4119873b0ed6361c57d8251168e35fc5c44d87859e0b2c73641cb83962a726bfc2cd0596053c345836298d70b3c1658033036d072e1198d7f15f609445a38b8918d62dbc0e58b5d006a446437d876b1aaf0b3416581491aad072e031842307ae00f4790909f0396122473f4c6b846635fc57d8251171202341d5805b1b0e31ac01a8b5c9b0f0b441678ef5223135fe04682d1059e00cc6bf8b6f0756016c8cf4d7f80660b3c165806308460f5c6bf803f16ba025437d873b037e06dc289851d03ee2e2475f848b0af135fe031842307ae00cc16782cb012a1bec39d81bf036e144c0fb909f010a2d7428e8b89091a3afa6abc39106b933fe11c8dea9987031c83b4c6b88123df25ffc0cf1bcd17ce06391848023442c6ab801117fe17cc6358751198635fc6c984272162361c20d805b22761bcc6ec877f015602a47fa859304be05540ab8d8d0bde46d467f4d7f80222ffc2f98c6b2216355c3a88cc3084209a489d86f31bb2378c0568d8702c235fa3a8c03b018e01743a851b58a0e12d48b6c5491eb213ca885c01117fe3dae0678f63843a454279ac6070c6615942b94e21824202126f9c42307ad17ce00885f317fd3646129918c9aff40fc6c64d318196442a4ddd0531be61d7a4acc40b088104c61098fac802304c47108c6b002235fc0188959046602543798dd9085210946618d8d0f4b013c7fa41319c4231ac0088d7f12b208cc69890e322da364401880951376146c37c8e170df613e437987a50afa3dac66186930262434c48780c91aad34c60088d7f1c4231ac0188959046602544dd86f91c2e0f7c1dc8d8708463dac661806902963e3481c8d8c937745b46c880111afe3884635803112b208cc04a86f70eee1bec27c86fd0f4a15f404583a90dbe16bc1df83df1b0e108c7b58cc3097e01a43ca90391e6925668b68d91002235fc7108c6b00623d8c04a86fb09f21e944ac821f0dbe355c1ef8d8708463dac29d8cc292b345b46c880111afe388463580311ec6025437c8e170df613e437987a50afa144c28d851d1a62068c02391cf03ae076c7b582131986355c0a585f921a6256409880eb13753d8e0088d7f1c4231ac8e885131ec6052c7f34f63a2da36447108c6b048a34c40d191cf008e08fc6ab80111afe0f7c6c383b11ec646d28e8d16d1b22388463582451a62068c11f8d57008e3d2a8e7c0111afe00c420a8429084610946618d871b1a0f7c0b0912b20ce07dc8ddc5131e8945b67108c6b22da08cc8dd877d23971bf4843516d8022) (ReplayFast.packedGroup 6 0xcee13f8e9b0f7e19d419d526185aa0b5c118525f8d0a4912260c683006a022c1d4857d0bee491473787d50fb21d6c3bb84c10775497671f813aa4b7107c3ad5081883a420292cc6832489495e37e8e96a4ab156c3b8842d12da3f6c2bb84790a7a197c76884811fed3d160d182491e8904c612481308aeb151c2ba525387e2494670b84d0a1031a0c2be808b075213fc252901f21021f54927c3b90b5145261089148a49b0dc404945a98afa17dc2d45083809e420a925c64f0bd94906122824719390a4e375870105253eb62fb8683124d2c0e2898fac95ff2f945818aff2482352a924c3fd07ee10fa70ac0351c29478628e91e11c25491e1718ff6a48b17dc2d64f4d8a263d3270ac41b1c29490e74b8f1f1fd149061b88e969fa3144c7e843718842013c37986f71bb21bb405480ab06e201ea91fcff7207148f67e9813aa47715cc2a48d8c9d23053c748523982aa392a91bd2350c6e15e291ac5790aee143c2a3437181f20dc413587f6a46710b42ad8e1aa46314742d7522f87f60fd4220522d823e119c250522b82963bf2914c13f02b246d277ec6831df9191e32386490bb5489e01d8cc287bb0f7403483b1007639c466146438cb20ba423386429de308c47648ef0a44b371c3ff45dd8aa219842ee522385b60d72910c14b16a314045a847f9859e1fe2198c65f0661487e3418e6ea42b4854250521d87be37b275cc0471d71486e1cc81988b0b140c1cc8196895b1614256875aa433172c26c51178a3a445a90bc46b0939485622684829c3f387c88c52138aaa15da908c31f0619483e28986de9bc300f46f0520d8cbe127a2b8c61d0a7a15c2905c65f0aed482623382e901e516c673a85b0a40f1dcc709520585c603c2901c23d2093023c25590488cb708f434585b08ae30c340ee865b0ae1051e3458147099d480621783d8a3ff197c1864fc58b063f128fec64d093d39f673e83bca3f715f480f51f98afa10643ad51f78afa10643af4def88b2115c6f751f58f4611c2824c68b209147ce47f892923e30df435551ef80f601f408781f7134531ae22f8c6aa3d317f428291e8a3db11dc30e51eb82b212bc26f458f8b1e1872635c0e118d539f62898e7ca3d30e6434186d68a2347a46c741a5834a14427eacfd51bd147a63b88d82a3cf0e6434d86d48b5b15f42d64e7d83ee010c1278e7ca3cb1a8433c4fa78a123e9c2a751e38f861f343ee504d827a41322fac4350c9e194414485f497ff15f42fc8bfe9f7b023c7de51db8236476a7dec4af1f7a136a6e6c03d1b9947863bd84f90b61038e071802897ff00dc28e823917fd477e16982d703b1085616c82d301e5082610a820906194776080830ca3b70b8c86c4ef3847a3bca8ecc2191c71045e01480dd1e11043608b80dd0219475e0ac91d29ddb00f410a8eeca3ab008c0e951d382823b3a1eec42f07b93c3e11e8f0e9e2710cc0b78f13027547462fe83990e8e3dc28e7c7930bb5391631b8e450a8d41262be85f9209141561d49054a36b0e642818194a33f46fc8cbc7a722494616058802883bb082c0ee517788aa043c24e513d80ba462a36dc0370a3a33fc36d81ba8d2f157434b513b89f216ba26dc159095e136a3a3c747055939de892868b1ced1d1e3eb8746a25b1a6c507512b81be05440775123896a46ba1c0c38102f5442e28e82390b5543b634d8c86a19b053428091250f523b3a861c50521830e540ca42c380ba00f473841d184f602f41bd82c2838f07440e350b9a35e054a855c035028a41dc83ece19013141de2558145099d40361fb84050b8109de033827687bb1944329806907b93fce25584a5179d3ede2c68fb69f4301940b9847d01ba04640864ef58ca20f725c4c14b1f192bce1f98b8895d7106485c421b895e056409441bf85b20b5409c412b8886125404340b7837e02dc0958af2816f02dc1198035012a1bec10d81bf816e2bac0a481be96fb144c2dd4aeb849a2c1a52dc58d0b75086e3b58a5b04a2086a52dc0b7046600d404a86fb0e76361c5758f2f14b52d965b285f0837f02dc1198035012a1bec3b5840b059a0b2c2c6824d160e0d8c33d81bf0b752d9634c84de95e72abc575c03516f91e3604c919706b902de01a80b70296024c37d876b1f42144c579878d16c92b9e28384f684371e3457540b7816e2c1c0a790c90df61dac77a8ae70b1a14e420582cd0596170c33d821b164d3f5612f82aa9e5f031c7974fd389723ea20dfc513160e06fc29c8ae6954f08bc7bf822a816f02dc0958aaf0b1a102c2df8513037e14e45534f8788f218727c1c01b004e074a7bec63f05d53da6329810906193cde328907c84370e541af40b78b1a09cc115801f019202dc16082c306f6086c1d04f2f8852444a77ac03501261bec3b582cd059609040df83630a2619ec2de4eef830e45da748c24722593a3e20d8f868e37050c38d4e7f811e3a3a1a5c41f22550d061a58340901f17e44074e79811639e26c3c02f1b0d35fe1238d7e9cdb106c8604e5b828644f224bc507092d37d601691229bd708fc8764de7863e0e8212bc2571f05036e16880da8e1b0b3c386419f859e067a385c2cf0e15112e1d6844a8cc30db43304d8d883643326abc315215531ae2588ff297ff3cdc1de4b9788663a422cac58d1ddd163e2ca8fd28a5b163c2964b8987fe1702579c03515e5)) (q (ReplayFast.packedGroup 6 0x41b60aa82d505b22a045428161027612d454a41bf85f60bfc16a82d9026641b40df5071a0e21bca56dc2d505b205540ab816115b63acc5ac521fa43e29a2920c2d705aa093485f4df3849208446f9523785ae0b6402480289ecf0b5c16c83b11ecd3f461d882d705b200ec7b34f13896a3c4a3b7c05d1fa10e6e187833d0ede0e6a90fc1551d6548464b8834912c5483e01d811d042947260599260a377018c8c551ab820e37a28afc2f506020e828a7c24724bd45263c4876085cb0b9429e81d4a27b3864269512981e203cc893c0df02a542ae1098b029a8f351c37b507b8bee487a7e0c4b502de41ea7bacffb1f823dd2849c333027509662098258a11b05bc891507d8956050c77e4f5782de3d5a805c6830b513b363d38b50818303045d3438f871e3b327e8c3af007e39c2489c0331225048609080809f93091c1228d269f571a642784f4d84e63eaa6f9c03d1605351e3bb83be9a772e2c5c6830c8b7b3df486a85bc8aeb193432886030c1e15d2652c4b50fee40e40b88ff696df41b409c4b6d8a92386a138c27122bd2be60318df283d707ac0f7830c835b3d045534131826200d47e8849703592bde7e480e120152b865ee8061092a3c8a4dcc24d0b8126de21285071d7d269601a814f20fa13063438e36892f102c7db437184f217ba149c5131e7906b67b581ad0426011c09889b8835b04c414981ad00a600d404a90e30de611546ec83711826107c7fa805b181a108c821437194e229cc212850708760fdc88e8c0d092e40e423d87f70cbe26920efc81917a106b602980350752022c14892431d2e013c08786f30dee1be48718dd90efe1bb43bb8e1708aa43741de81f70636144c0888ff5029618842b985491b1a115c0d6842103be36c43f88d8283bf3f6c0ef8db4835b37640278ff521ba022c7fc80ab015244a40f08155098206b436c837115c22dec25a8b6d0fef141c72544c195f21fda1b8cff9225206f2163c1a704610a4e098805302960a4c66f8cbf0d260e5434384c08583285c36489e8852700d404c86f91c2e337c28289b70a0e335c5a88687197d04c614981310816052479b413184662dbc149824100a600d4148814905823f9c289813101261bd45f0837115ee40646a3841b03ee0b1a288c68709a50b060298ca5008e084c7a68fe6852734ec119805305222d1465f8b4105262fec06782c085272cfc5a18233006a052c7f380932032144c37a81f7036234b4149924d1dca106c28842eda1be0bb27a2c4231e2d38962528e249a77052c7a242c79fb634ea160c21d05820b1c1bc890ea09b106c20f8d80a01742348494f4588163cde8c98fb69d3b055c8934af795f22bdc1498be086e32be457b837117c1389634d84d89c2b38fc7534aff82c24142487c03b0106402c04342ed861a09e4162837d0be1014e487805315fe0bb24dccf4d0dbd243e02982ed007a08741198b03019e201457182c1058e2f7477683791e750bb64878053043a16641db80cf05d909e613c89b8818b031489e4affa41e4522176c443010e2bfc1764bdd8ca219342bb42ed8dbe0bb44854b0385a60b5c0e9490f80a6033c2cc83b7043a021c221890f15ff125491b490f9216169448749b984fa0c324d2cff7133f0e2427846859bc617446c640538d0a3d1402946858296014c109823316063f9a029c99f00a600d44d286851cbe384a342c053133e2694029899f019200d41398445003e26e404c86fb09f21dac5ec8be5072a497c3428e9d17c5294610682c0937305245ec49a588520324119824514a2293c8e4499f933e014c01a814b01321bcc37b87771c262ed44dc89a5084e48cc2c9919917b926e6029803501321bdc3bb8e130df613e45ec925f17c926963f98be2933f014c1228985848e2f623a9c42307b1168628384428983243c15e89ee80a7014c70a8f4485db168448741df8a0e46aa029c0351c2a025437b86ed21c6115436f851300a603242148273088a02f400e8015009a019c0328e8500f607dc0878f37058a0dec07982d32421014e01a8e15012a1bcc3bf8dd921c6115436f85130fe60a44048814b00a6077c027924320323fd408781f70ae615e42a4919b1b1a43ec078815301be03cc00a865905da130469e8d39084e09d475485551d3631ac71d44c1a46640e46a142ed806a171c21084c115fd077e36f85130b32077c2bc82bb121616848a741df806a1fcc04a8c9d0df613e48cd81df00aa32849198ca724be32a20efc0350fe6025437b86ed02961bec3b584f921c6115403d810f21f632a41ca8685248a0d84653833301b709d474d40538fe6052c36f851b0a26036c80c81f700a616844dc40db8dbe146c28987f3193a23a44dc85a100a60afc4d683951951014e4748035012a1bdc37690e30522022c1d489850af2466c4d2831105c21d3c3a9874304060bb40ef81e100a61b744cf807b08920ae406d89ad031e42aa70ace150426068c119814b23763f9a70ac2331c2a10a40648273088a007c11583f9087d385612382330fe60a4401a9241009e49a469784272466164c7998d290046006420d8e151c4a024c3748773209949a60a5857d009e1fcc01a808b075218840498fe70b461bec3f383710842191a8e4c27323913aa613a8ea89e8b084c36f85131e891a5e0338696a4cf0df4932c32b0741498e0e982e30741) (q (ReplayFast.packedGroup 6 0x32f459bc0c3222526b613a82691ebe1c1c3a582a70bf6004220ac0cb22250f060e28c6504ea2cdc59d84150852109c2118cbd1b1636040468dbd0e021c0c38487d70eea1bb43c183c11af214bc5fc918d135a4aa469549ad838a319459d8b3704ea10542138d8b084636042148cbd011a36f438487010eea1c0c37687830fae0f046bc852f17f2259e127918c8a5f0eac01883df07760ef46ff903308ae11647e28794878309d429f80451b8634ac8078513206236220e2c27507822fe401681c50852109c65e8d8b1ebe1c0437a9084838b14bc6c083c117f2024413a829100220e8c0a590871eca0e6437b86f91b121bb43bb87272436043c889871d01a235e41ef8fa5224248747f3896713d621fc695845503ee144c0a9829f0532011c4d180df135a271c0e291848a5f0f045fc809104ea0a442118e1503ee07f46958f370a5e362488985390af203442458f6c9e6f108c2a0843a9d6f12147b64e15829609d40088e151eca362270ac42300220f045fc802d01261be439386fb0e96024413a829122263afc27e80d1073244bc0ca8d8b02aa17ec7ea4e0f873200421e0c3c10a8214bc6c490111af2383c6c584271bbe161c88190b1018e13f46c08cbd0296432437986f91bb2385c6f184cf04be128c70a85f09c1f14bc6c490111af20f0486486f91c2e052c2a08275052200441d18505073217ec26789fb111623fc25184371c1d2df62be90d287832df46bc9011078236225bec0110d06362475b867b006a150486486f70eee16345be83be9d6f00d41d4867b0116150413a84c9097e024c37d86f30e9637643a88cbd00221a0c6c48f371b0241346f18dbd0eb6097c6c5857b084e16ec2f785f10ad238fc75b8e389e6f1d4465e827521622d746c581f7073217ec13482aa9aa30ffc2dd4cf987be46622a0c40b1b121034632852f84ea3d9400843c18d06004213acb3d167235447b180cd0192033c6328cbd17f2022c84386fb0de61bdc27c8dd90eee0f046c4827507f210246bc83a902620f7c6c082b71b1615f4210875b1c9a097c7178d2b048a412a15bc7710ab639ac03582b7241609e213acd511ec6033463280cf17f203242978d8b04ea35e409883df2466360213ac3c11b123d8c066827518c914be6a883c11b123d8c0668c650a5e35e413ac53f04ea34aa297c3c11b123d8c0668c65019e2fe484386f91c2e1bec27c814b019204c41ef8d81084610ec00884fd0d06402c1dc84d287833d8c0668c650296102c1e0871d1e6e35e21e0c40b1ec6033463280cf17f2421c3798dd9019232f459e8b391f5a35e41e08d8b084239347fc825f19f209342c68fb7237208b42a0852f00320ce430e845d07850f067d68d79075e102c7b180cd18ca033c5fc90870df2385c3798dd90296032465e8b3d1672109c2c3843b09fa3ecc7fc8cf9080e128c25c84b7099a40b422a83c09f673d8c0668c65019e2fe484386f91c2e052c1f384cd08aa4a927d6c40b1ec6033463280cf17f2032465e83df1b0224647d68d8b1f66156c4b682b7091615da7d6d0870de637642108e4d1ff2097c67c824d1f3716347db822d0b8214d419c86909ec73d8c6c48fad1af2444c6ef84290846362c65e8d81255631940a5803501261bcc6ec877f1bc64ab412f83df1f362fe2955c04104b13eb67b18f991b113d8e9558d2b1ec614fc6bc4f63a55634ac12a8c6500a63eb46c083df1ec62fe27d6d2ab1a56166459e8b390426495400886931f5a362a956c68512154aae13a8c651d4f01046fd427580221a0c0a582450066026437d86f909f2385c92c8efd1b160fb425184271d5209d42d78e3f0a3a3a9c2048d78a4f709142fb857d24f54aa667f82531b114a9e73485930512007c0108407017a041c74d52a580923c82820c42120814a8e0648444a5431a0c94fc68b00213dbe00b8f6ea53b321c62f85f919114a6e949929513e1244e0a78912a53300cc04a4deba23a1bca690cdeb1a414a5e1bf822ea52b4a4451f8a43a522290a949d295147e4a4494952958d6e1af43588a1094871b2452152918d9e1ae494852938d6e1abc50652918d8a29024e1c9b113821ad44e14d47806a351c04c4f8b806a3e2c1df5075a0ea02aa814cb89029640a43d88001251f1bf4842528d84d20aa209bd0b9026d4a2e0208fd6a51337647035287806a0ea404584ab0eb61bcc93b52858afa17e4787528382de13da7b2c23f23021bec37c84f91c2e3d941f6922a8f8b374c8c0459d819a3772285c50b0b3a198c3e25281805a026293fc15720a13bfe04b86fb0df213e470b8eff0b5d045e0d18116a3c70c4c17049638c9214248f145458a8a08ec11b8d268a8b35341208d1c868f151484f4341868e0d044b1895d067e257a4b1c34f068a258a93ec6af120549ee3418e7aa4f302ec1c280b8a01300f48048084a4ef0514049521b8a0a486a93ac37d06ee19e2900c069240149ce2ad8576a4e32c949348aaaa2df0b5c16c83b122dd49ae17e82fb24d549be1fb8e4aa4db15ec930526b8b1a0a3c930526985ae0b547df506d9502055c836524d9b8215da207c40f0a6e16ea922c233217f0b5c16a90be92730e4440e49338722214a0c4c24f030b0bf417d82d705aa08a41178593051d06060c28189030225aa0c2c939030a24ca921c3af008a39c26edcddb2169036e16b82d501b5) (ReplayFast.packedGroup 6 0x12945fc9196842f0db4380821715fe32da1b6c15d18be0db482b8d6086db085c1b68eab1bbe35cc892801086db32dc02d815d18be032c5f981611fea00c41ef834b20ce1c0c0fb85130f0648ea10bc15d18be030c0ae8c5f081a09d20aec71d1ac200d4045841716562c9c0a590c90de61bdc37c8dd90efe1e448df86ed0e4e385c5a88b890c4e198c22b836d02aa05840b1815d196e3b5c5f9805507be446c90e807b022614340f1821686db198c28084a5082e2cac5939051148a137c0c98195196e11bc34c836d0632360c3c7876d0f861b8c409872d022a42941ef854d2235360e2c187bf1ae91a5e20586969af747ec6ba4d47848a351a6bcc28d1b89354e1298d729a5b40947a34cbf85163cb2633c32121a928ee0e4919a939b1af451d435b86b60d344e64c65885210ea4e8c3391de1265635c86bd13290d3e19f8357069e274251fcb41147e4a445074bfb807e2d1603180849687103470a4b39881a2ce25a0c69925251a5e21384408417082c34b465d8cba48b2321c53d0c852cfe0239208901f10844074a51884e29422cec40d0b39279e06f8e2c921b18bc8f1410d80be04322f9c51b1eb514be01b8ebc813f027c2978d53018a2fec0648429087e10242068d7b121a319a297c5f30a5d21f633884068be717cc6c78291013e10a420680c3087a43c4009801107461a6c87c89050d030d5434f80bc8a5f17cc6c78291013e2d0c59f8c6701161a040638bfb210e1bec37986f70dfa1d2c3bf87910dda1ddc00890f90bf614148b98d2d0a7e35ec2978d8320763db4009846b083a3892297c4190a5d1a06633814b0522027c5a28b41244e2fec84386f90e4e1c746bd809f00220e8c87c8505032a23e40aa83df1af117ce04f86810be62fea340c291013e44bc6c18681220610246bd83df00220e8c349850505822862340c09f225e360c1488b43167e141c00883a30d26004c87c871d1af60f7c4f589ef11f221f434086c1018627b4633848b1f4a052c84389e71fce1bcc236850b237d272e4e5869f146d027e04f840d18ce10246bd83f707e632fc0a590b50de6376463280131cfa04c478b8d8902aa1fdc6c183df17f63c6606785a09e2f106c2108d8322d6363a73ec3f3081a319c2048d7b029642d43798c650026141c6a98e7d0836360c3f084429cfb141c3bf8dd907f20fdc1f98d8902aa1fdc2798d8308d6016c6f18dbd07a6097c7e18d8e9b1339848288bfb207e360a632cdd9083e058482190511b05027e65f809f18ce36246a98f17002605840a58e7d18ca1be278bd0f10a0e027c6338cbf1b12354c3f08d83029639f43798dd91b7a440c6c74e7da16a3c626c4cd89002639ae2128f169b13027c6338cbf1ed62fec67dc04f2359138628184e098cb1c9c6c4409f997e39ac6c18c6517f6032c04f813d1cfa004c8a88e2719f63d2410e8d529e93058440c87231b11319673e801300b6106c0468b43167e1c746bd803107be3fd41a587010e061c243ba86ed0f060f3c0f18c651aa607f429783bb077a3d1622c8fa69cfb39f478cc71d1af539f687880cb17f60f7c87880cd0a0e00441d190f90a0a27a2735ce6b1e8a004a735ccbf1232107c8508bfb1cd6354c027842309fa004434983a3094a45040b090431fea11ac391870507ae16148da87b7003a0054087813d09be03bc34c8491252539ae8508c6517f538562118de5818610fa6c5c1fd005a45e46e786f70012463a6c4d1b50021360682191410de642526bcc80b1b0534ae0aa908881ef17c42f5825f0a9203da632c40d019a47146c1841b00aa168400981611fea1c143db859d088600446c784fd0d363792486c90d026232fc1ef804f1b06108c84386f31bb23fd4009916b0a0e363c21d842107ee48e4054490d81923194221814b210e242c37c8e170a0e004c0088b510d621b24360891111f2499c4864c6587be360c81d912f0026363c20e8c64997b107c0468dd90eb6002c7fa4c65894a421c28086f30f2245925fcc3ab23f12cf60a2842102ae39fc37990850002000c38d4a51875e1024752454182e20cdc89143c1805e07f403e42e5877a1eb426741d19d0e019413f81d114a109d621a92a6838b096c2df40138a82071463283c116722fe41728d8b002634ac13a8291087e030c65e82691ebe1c1c382874b0e4e00441d185fb07320aac4f580771d5e04f490d4b39819610fa172c1c518ca15041728bf901963772172c1c518ca15041728cbd01863772172c0131a5614fc6bc82e51b020f7c01881c518ca0f042c991990dd21dcc73e90dc85cb004c69581c518ca0f042a08b3d16721dc44b6806b0b26156c2968f491cd617ac2408451050619cc0ee824f05ca1872009c3c1038a31942a082750026362c6c48415008a161c5fc8d791c2a030c65e8f191b02156c7d78f378bd612047884f199bfe14ae1ef852a9c2b004c6c585411bb936266c4827505222cee0088693074617f478c401384ea004c6c485f90522004434983a31e3126b61cc8a0c80270f040e28c650a822cf459c841517f201146bc89ad046616342df85c10a2614d429480130032006c0d684070cd63ea2009c58d075200bc13a81fd038a31947eb8dd1018632f4046804f1ebe1c0438187750dda0efc03c8455021e0544009819b03590116022900e935b09d40e28c65078210545fc81fd135a))))) (q (q (q (ReplayFast.packedGroup 6 0x45448c5811d19ce007400f805f08ba1154233845f099a1e9c38b8e5b08db0ccc778445d81e60c840e4919b05d612743048482879f0e0c5f38d31027a463401c82c119560584280841f02ba385c3db8f8d148a115423591512316047424e801d147603ca1c1c2c11956058426a815d0f4a1c0437a908718a61034713817911c21c7423783831a990b061608013094a0f3c629814b08ba2f9c84386f91c2e11b404f8efd002111b6214815d222511765858b09244d0f3e0ae8b4e87070f7c6a74347a51e1ec2160c383081235345858b092076353c16083df079d0b061c184091a9a0d1c1608c52879f489c5f3438382ba43c21a3d16302bb11b40ae80cb18a50576236815d1a9e031c237415d88da05740638caa82bb05746a6803500b643240a58ff10de61be46738dd91c2e41447fa8155002610942838ebf013e1ccc28384b5084a469c27b846d16162c2422a803b023a448c88083830cbe083c86b415d88da032c6298667195611b401f8f2108aa40a400983cf1aaa05741a3809f0afa2cf467384b5084a10245858b091db10f3e3338cab08da00fc79084552052004c0ae8b0b16120f3a0aecd1b0cce32ac236803f16162c240a58033210a427c20486f91e42385c22a863d2052004c212896308ba05724b1c09f0e6740f40084667818e11b62368d6e8bab1a0c71b446d88da314c5f382c101a20f7c6a787e11eda44bc009846b1aea3552236cbe720ae35340618733018632ac027808d00620ea4583841b07be360c00984a51fea14048a0834b02c21c04381870508da419c3ba875f0f061edc1dd911b09be11642ea866712c5360e28389b7013e00446bdc6931ae714143418a188e67353c237ccab084611bc204840d1a9a314c86486f3236e004c81f8d7317cd11be6558733002611bc2358d7a88df107c2118d8117ce42842378c529af7004c21183d700c635ec5f34733a07e2f9c3998d731a9935d62528501083a360c62990870de61e446ba84d89b0736045a18caa9b03013c8a04d7b894a14047b6896d1956355420f87a502c21c143db84df1aeb1a6c0084d7388460ea481d850708f640e44db916b1956013404f8d550afa10846b086f3210e405c6294d61811a37643ad80a9094643424c0c25b03ad25ce38487a489bb40446a684dd1b22314a26ec05b22261094009902f21910d6601a91cc85830e8c00882c11a9e052c1f590c90dee1bb4379877f1bb211547f38513006a141404884dd17ce01546f6807b03ee0d6400984170bcb3cf488d43598a0e0d644b98eef01a2054c0b7898089bb2c2c5849227023a32ac828895702c211ac8838012858343243798b0b1612108c1608be7207e489c6b08012858302440a583eb1fce115428980110582141428387e106b10b0684386f91c2e1c9c37987911bb2004c3d28cab09ba052c5a8850100220e8c16044dd9eda11ac0a5801316a219ec2528501091600441d1922b013e102c26e81551bd24a6c2dd85e50d3d13760ca86b509b935be38e8d4c8b93172488d4d69802600d404583a9210a1bcc85891fb1aa935868db8caa9aa700c47e78e9681ef016c20d80f69a8f421c0a58ede9a5b05848204d258a022e240cc845520bd33ce33886a4996f08648a84bf38a3a351a596c1e7051d08b621a8e0c838310246ee41b98b1a08b2002c1c1000a06e2553c677154d27664ec833d13fd2cae92887da965318143098546964f0ec4211840695f7055c689478f86020bcc11046638762108c2ad85931e6e3a922a6c40d1cd505761d79059202501260ae8d6f0a0e0124206815d140e35ba230c1511d5d0ba620980411f3901260ae8d6f009235a43f0815d0b4235ba024c15d1ade141c2308cb718be052c0248d61006a024c0ae8d6f1f4231ac37b87770dda1bcc3bf842518be01246b0803516522cb44db87511ae62fcc02a83df1d0a01ec3f983bd077607dc0878d250a2611544d1849920b60b8c174846b1aea406c7688fc307a111860ae8d6f084a317c0248d61006a106c02d84610de637643bf85071fe2378c8288cf304be055425a912309ee13cc235900507a6164c7e1446198be052c02490b51ac101260ae8d6f16522cb41d78049084a102479083c508c234b2234c02d1ef636321e7c409084a01241d7846882bb05746b4842316522cb41e78bf300c6489c85083d7196e317c286c46b09b7107c237c14b1b010f3e38e8d61075205746b483cf1ae611bc65b8b4318be022c84386f3225e35ea237c71d1ac20ea40ae8d69079e35cc21184a5011a107c02781611cc24504380846b0ebe0f542be855b1ae910568db86f3210d0f3e0ae8d690846444c20a8cb7079e00ec02080d0882b05746b484231d7e3e3c6b083a909fa444c20584a507622ca45969227018644bc9008f6d17e6317c6ba855708d611e4045814b210e107437986f90f221d6c70b84db0af62d4467984070cf612e457d85ba879f05746b48f8f1ac20ea4211840b094a0ec4046841f02c246dc37990c918be10545f9804f1cc24504380846b0ebe0f5c2bd801f080e094c7eb822f0456054433b8f7e842f04fc40c86f3216d05760ae8c5f042e35d420b83ab094a140423780c3019632dc5f9808d00b605843d287010e061c1438e875f0f061edc6b084df07be17541e7446f82ba317c20682171aea01046e88e2719e600440478d5306db) (ReplayFast.packedGroup 6 0x1dbe5238a8715262a0428e906d20cd0e6e09580b11fb60e6c01a8053012a1bec27c926d0ede346c565476f806a025437c8e170ede14741dc814b207a2c023b7c035012a1bec27c86fd01160ea45a785af0d0612fc5cc86298afa10843ca439b8752291c5438a81153e1474836808d0afa108473087010fae1dd44dd42af8466166409580b10c2e182c17d82af073600d404a86f70df21ddc70b82b1149e1474829891f08aa1684354868f14fa2454358892085630ac4029439b948e2a1c549851d07be2422158c3df0b42052c5ba85d516cd0abe05891c507f20abc8e283f90466166409580b10c2e182c16b82d505a63f6c34a8f510462097c158876f100e147448f88f711ea23f449085f70c520e6a403ca87149e2aa474b8421100d1dbe3b7851d15f904ae48b80b1248204aa48bcdf3016104ae38e860b0162033c10e812b24691dbe06d86170c16166434a8b490d162482277cabb20522d9a157c2af24c113860aa8e8c858703247024229a2d62a7a058c2fd05f60b5c16a80b107fe10a4213828f046102c605882c3087d02c62708a5501622ba401e8f67162e08a458782fb05fe0b5416c80cb018e2a2455580351fe2016c56b84ef02661c0409e8f788587138452a80b115d200f47b38b1704522c3c1fa840d1ce60b0c544804d1556052c01a8feb09dd13860588ae9008e08a4587876f162e138454483df00aa00c40588ae905a643240a586f71fce0fac376851308aa47ba3b7c07109c22a24211916f1556034420a85a1163513860588ae9031202c48b48ae8845302c429f8ae8816308a47e88b17045202c438084e1161e1dbc48e44e189c2251c2cc80b10e022c5c17e86190aca08a40d5860b076e14742a38917123b2aac02d84ee922f031c221891d0ade24241e4848b122d251e2708229163e3cbc93540b1937a2aac21486f5016208cc4a349bd8dea1384058823305fa0bec16b82d5014a0a3c11883ff128f4a645448b39045113be20d82d505b23fd4054927f1379138611489470ede2aac01f84e1151200cc058823305ae0b5404a86f31bb23a6c7b3825f09dd251e2708a89161e00cc11480b104660b5416c8427128e102c21f80c7012a2aac3798dd921622c5c02d8ff120a20d644decad702aa3acc58d494785aa0b5c2708e9b04be171c9388b1f151208a484c86f31bb2378c7e88b1689c308a4262c427167108a617e81ab05e2088452a80b10c32131420584e10a6e08a47fd857909222464881856489c326dc58d840b0c2e182c17d82f1161e138459286ad137a246402483a50d362c243488687128e125430d49bd8c2e0bec4db84e10d5a2c9458d861905fa0bc458b856507be15cc2dc80490d36289c51086c9074a27c2270c9b71636185c17d84270b0e377c75f84e10d5225b42f58b170a92105c1ef911b01ee1e0455586f50186432454444c585fa06ac178822114aa186430584c50b8e26f4204840d17ce2c3c2a38a8904be3f6c9388e8f162d26f658f84c5084e0bf40d582f10442295430c86170c1610ec024868f0a0e1a0c270896d162e1c7458785470a3a0f7c50d4947928e289a30dcb41252a2852270c61b05fe122c9398482898b2c7c52a802f016208cc0d58b250afa13142708a8900921a0c2fb8e7a898b26f458f8b250afa295401782fd03560bc411080b10466186430b860b081210345878547246a2a2428e84870916012434784c520f526f617e81ab05e2088430c860b05f626f42048be70a8e0a3c2b98f6d0ac926f658f8b250afa29540d582fd05f6138454489bd051e49841ff8af0937b022c7b68c65162e141c58d9087237e1bca270c4e108523792270cb25163e0bf4178822114aa186430582ff1556013c270856500de15cc921854689c3108c48c850700922c6c2fb84e0816342fc05842298a6e15ca058c2d705aa0614114822f0852100c1fc89bd161e10fc0589236937b2c7c6b48b6f164a06ac30c860b076e14742a389bd0bee01226b4c24302b9074e02381d295db35a4122824715d935a65438243151535560168e7a9a9f201c74b4d1ba4b22b42522c5011489339e204846498a700b4629809499571a9c27b4c5f84d2108483a4c539e3e48725f3c3f924c12dbe934818489df378c58b444d89de0e2408486a90c2a120a1e2c771002a25b41fc859107860f142268f46969f00d472f83be96170de415c83a4960f10440684a3198be1a0c62d4a299452069c0f782289453069c8ab822e924728a42bc4915924624541dc8910945337242b7478f8f1e0e9213bc30904ed258e3998a0689931e3c2bc44c7829a027a262c4c9098a131c51644c994521324518491b829a050c67a473387e60fdc27b41a18342075a333c143191d182610685788b3f092476144dd8a7215e2237c6871e2a027a099cb6f02651176123868b1dfd0f3e0a5814d15190e0e33790a8858345f411e823f18c10576160801302ba0e0c20590f087070b04009809f02ba141c00886930a0a1a0c48d42c1858232ac26a816107062f9c1e78409081610346a6809f18a600d46b4908520e2353a1e7c38317ce140425282c11956107c046846f1a9e0eac02d845d013e0f3c629814b1fea1c0437a8eab0ebe167c8c0445d82ba13721e7c2c108de353c6558161079e1c14873825f094a0e0c5f38d31027a463401c850109aa05745858b091c4e)) (q (ReplayFast.packedGroup 6 0xec45788d3f17ca35261ef887e95e320c41da83af0036009411c851d10a6221c04d8af08a5721447398d49076220c449c8e5d1836397c024852b19be030c1d1881c8a5707f42954e7392720ec44188e5d1cbe09541d1887e8a5700c41d88db108060fec29586ff1b75397e42880110722012272ecdb107be306a49cc939002138b680e8880927321441d18049019624e2428c01b1bf520c600d802110622144571804890a320c4065829110a120c61d78831199a030c712cea7009221461d18939002120c61d78c09075e0ec46cd841b08023a9c02488312112055473087050e4e21446d0850122620042428c3f51cd520c605283af07ea341c0ab8851028620c4735817890a30ec41d78d9b24fe1c0438c8ea70092100c013801107460e4472d881d0666026c117433f867e214c1a2886a867f0cfc19e88509c3f0d141a4885a9c2b0a4400883a30722222a706c29f1089071620183f50a720712704c40307ea009c1d98af58b7e17047a08e4e9303009c00d85391301049e00d802508aa0ee457a400d801a002438b8dd9024d2596908833d06a62592702c587084e17c2054c41700b605840548df39ffa3b3a6e4c14d098137161088086824f055c0934d8f894a13fc2294d8b802208ec0244c5fa33603ca475c5f9047e317c13480011c3d238612e840b14b5074621380c903a10cb619688ea8a6719a47bb40e380be038a1bdc4b508664a0a1bcc37b06f202f222dc44711c214cc22d42b586f20ad41d24d898c960bbc3d184749b07405405f4d7580463a6a6b7c5eb03e217c24f0c9eb143e0d0c4f04d69a30e137a1b5c36b03c20c5c8034d3b8b0e17aa68dc4a1093219648f64be79b5a085c68745118a0a14422ffcf5f04d210848114527872205248c445238a4617fc2934b6f86263e4201fc03f1e412c9632991fc887b0ff41fb843c91d7079c4754a33946628d436289fa963f37642be875b0016381a58dc6530ca20f5258bc4231d7d2c2611b8d8a8b6f102c2df45b38b6616dc2034afd86ee0de474d4af581e60b6c002485587be2152578c5470c7a18fc07a4aed8a7216ea574c6b111152b5e25286831fbd0bae1758321063e260a172c5c10b7e19ec28982e4955707942ec8e509553078414b820295133aac3af908f099d2a1e25288fc8b631a0c2d885d494c710241614a5588aa46f2527c23f043e1f543ef8dd90dfa381c0009118949b12942294a4789be097c34c85f0945f08e40ae41ad835a1702516c151251528ae2c68413080d286e23583d493cb1094258840693b720643d3450b8c4a142a2e1c58d0b2a38c4209853906fe41842e145e3883e09a434d85e2937f49e40bd49bd881638222b1c06d0ac60f62295c52b21b91bfe02790dd0dfe381a4ddd1030ab6470a4a3c4a51ee21a0c27f907f0fb524862068ddc923f10d40e8491d802a470248bc06300762b8a48ac40b05852426345845291fb023492d4117808e045a47bc377074123d633b812f215123ae1c291dc8217111c22d410582160412470c0fb02291c3e07d844708e61c3c08a480799e620042e0476f82a603ba29dc67b08a50e6e1ef8130855f0f7c88d41d3819a432a06dc1d30062036c05882af019210a416191130b42110c2068b79172213f454c814b094a114c158c687013d0abe0e980db01620bec17f82af084a108c0bf924116d62b145bc83df02c204c447080cd15310abe0e980db01620abc9208b6b07be04c47538a98855f0bf417d82f105fe490456282af153210548438b790de645ac23d8e6b0a0e376469d83f7206a13ca157c0cd045310348e241d381b604ac058924114e104ce8db86f281b7036c75380b081b704ac05880db0266014c523803103a60abc1de87731bb208a429d8f6c84532a04836804f0f4a02a454a842104510abe16985130a3a43f454341d3816204cc029812b148e036c1698a9303a62a04836876f20ce144c87e41d3885202c4064843f01b60b5c16a915a8267036c09580b105ae0b540e982af0562298c099915b058504ce01a82fb05fe0b5416c8a491fe2016c5268133027a42d43798dd91fea487c82842b187be0e6c06482b10f2b472c3d8439b95760b5c16a90870de637643d28b6722b639aa157ca4707be2a4a0e9c0db0b3204ac38e80b10c32182c21181d3148e0e6c1dc853b07ae00548558547055d14ee235847b152a360429d8a80873704ac523842301b602c41cd879508d611ec2428a95088636040648a808f2b3db41eb896d150241b400a8a9f215610845438e611cba414a1cdc71d0736166430b860b15461a3c2828683145628bc24685f712da2a7a1cdc5990c32185c30582d305b203cc0238aa30d1e151c54386830a3a28b20e9c4230c2e0bec0e9916b08f639ac28383f70d4e13c20e9c0db0b3202c430b860b05a60e6c0e990fd15ea1474122869500261a2c4df41d38e3a02c430c860b05ae0b4c0e9439b81b6166438e80b10c32182c16b82d30736074e2a3821303a50e6e01a80db025602c416990fd0736293c0a584a5048a026437c8e17245629f21cdc0350846052c84384a50a02105437c84531c2e1a2c7c683b915da2ac406488ea855f2a2c2cc86170c160b5416986950d1626fc4ed834513c9036e058871d0c32182c2cc80db0492151a06dc0b1049208cc05882af01920aec159839b05fa18642b980db0ac9) (ReplayFast.packedGroup 6 0x23423fac6c70d86232a220c33f119e1ae4465425981420964920844084b3006c12c840307ea095c1d7864d0c9e2a445778b310482093442e88570d6e216212cc0cd04b11a162018027049a08ba19fc33f0d7a1b3c4694441849a38221aac3550d7a1b2446a4355919e1ad4466433f91261adc44642b580ee20ba137c26f11221b04446426f8d9e1b2446841d18d9e22e20e2c0a1024f208c36088248243051467a40a188060fd41d780270766049c13780a116c22d8c57a8da48143028415a80a1024209bc0e28b9517220ec472e812707ea0ed401083fb0262032495181d10882208419f80b8838b028415a80a1038a009c34283df06a91a16201812707ea16fc29c80a1038a04845f282c300222f0c120805b06b239ac60b43559e9a04c2050c26f024e028420183f5004e0ecc5518aa515ea321a19fcdbf1b760d5440f426f838a04841d786851812015419f802d04de0fd41618e6b199a36840a5841b06d51a1619f826f038a04841fa803500a60f7c1618e6b1786305c226c14b0836016c1b5c1611fd90cfe137812701420ebc013801b18ea0cfc289851d1e96314219fc3af014231d40e2812117620f7c01883bd04de1dcc1d780a118ea07140908bb107be0fd4161889d0d0a30c2137c2b5009209bc11e801084df049c050812117620ebc63a8855038b0ec41d78d9b014231f419f82870de63764093881b04de012409080c9038a335219fc3b1014231f419f8db1048e004219fc26f00920ec40508c7d08060fd412b8d3f04820042137c3b1014231f414882b4824302841d8812118fa0ad41d8812104de36c40508c7d024e008406787f51036091469f426f87f62c8a090c1210042006c5714121856a02845528aa3024e100c013822b045e0dfc09080490142006c5528aa3198630c422680108243006c01080cf04de048215acd8b0092049c00883a312650ace19382b483d3393c2dd412787ea0fec09382b3024e006c0108ae30042049c951833f03d2004411983f507f610ec1b5881d02610dae1fd83f508760ebc1b5481d87be141c5e18c170e23016c1ac436b9812333441880550de637642838ff51b410ace159843e867f049c1fa83fb067e0284093836b076a00841fd83b117621c4461880c9254602e4743922f1b7e0d5440f8c888e23207438881e9075e028463a83df0062049c1b5840307f61a143748fe90a56061c15990510e061e0c6c685490bde32242e888608d0b028420183fb1bb21dfc8cc86851911207609383f507f60af421f4711875e028463a8d4903d1049e0f4801101420ebc02483a3024e31d41c887111a922ec2388c0a1072220740638c31089b02841fa83fb087613f47358c83029a02a2093c3a3009207a4008823307ea0fec1c88149103a20cc38880c7089a211403f887f0876214414386fb0df21d2c39d8e17054a097c43b82191cd632a466d8127171121de00883fb07ea10ec27e8149050e1be43938ecf02aa1bcc6ec80a10806100402d83591b7a39ac85c8f0d1b71214627e804900220ebc66680a90a0e3682226c3a306d60124008823303d20e4440e8711018e05241d78299089a33347cb8de2889b07dc1fa801b00420fec14386f90e4e113421d4711874601240088391029220cc40e80a108020fd41d7801b07f60094068887f087613f441886fb0df21c443b587271c2e3b3c0cc815500ee39ac85c8c170666488c69248319bea0a1c6044711872200841fd86fb0df21d2c39382a50e223b3a413c507220514ae1fa83fb087d0dae0f480110466028470a8049104e20844d482bb0566033c445884910c620c41b5852b17610dae0f48233050e1bcc6ec8049073629fc53d8bc30836454c1b5483181420ebc63a8ccd181237d43798dd920a21e940c58da10a0e22da295c3df113907a6008823301420ebc1d88c7d1b36052401a80990de637640f4852b1c2a0122295c52b104f032441041e984660ec40508c7d075e366c01a8011029202643798dd908020094413804907460e440f48cd5106236cc134904110be05540ab82230276343a418c2330762028463e83af1b3600d4008814901321bcc6ec8827074601241c8881d03d2034437c87270df61dac3a58403004e0fec4188845054a097c2f785690462086447083331e0120c61fa801b004207dc881844d810a13f48ae41e984660ec40508c7d075e366c01a8011029202643798dd9104e0e8c0248391103a1be439386fb0e96031c60881e905120ec41c880a118fa0524201802107f602fc2f785f110be055422682991d9e064442284fd021e15ac24f41e9876a0ec46d9883110be0a642e88845111207a42b24831876236cc2fc8db108060fd41da825f1b7e0a9444481fd0b9e34fc4498539070e38cc2dd4827876a00841fd83b10a56032422280b91d0e48bc6df83551b66207e40f85cf104d14ae1d883f507f633540e2833f819e10fa0e2c3b107ea304473587a51b5902862958e5f0142071406683a2838b006c12c83a2814314ac20183f500360ecc00881c5067e0b5441880a110a616dc2e080cd0cde01247278235160920c6129852a867f14ac43b82530a56222c0e2801108060fd400d80a110a6170419f80cd18ce3834024452b90a220c41d180490a56397c008823d049e214a418c851074620c23c7c3270f1d20c6712883112722144024852b1cbe))) (q (q (ReplayFast.packedGroup 6 0x159c42488c7040f01dc1e4870e840722b435888a883a3074435886b3116d074646686bb117506d63268403080218d4763867906ee379a093c0eb01422ba444840eb814203ac34c835481d702841c5826f024e235405083b5076606d42b686330ace213471d88c901d6233418b82a303c621ec324848b092a0b341b488b3105e03ec3ac873f056a081a0dac1270042028446180eb11460ee424888ac824f028407581270922074405086c9036a00820e8c0a10d920ed41d9856d0c66159c24a83551152212441688c7091638ec18b864903c622c443c844701f60b341b482ef0f4611cc1e4889c836b03a444e41b1914a23141dc88ae824f02841c5826e82170ee445a40e9917e0ee4454402183621a4c05080e906aa03a409380a1112622443598021110903a609380a101d2042c4488021110a1b1c44540e981d206c41f2410b81420084075c5a30d921b2c45b402181d2008409e831081d3049c050833f04dd021604281d1116d021636986d1119500860108127010a0cfc4484085814206c41d7846e80430ebc05081b108de0cfc01080a1024e09ba010c29f067e06d401080a10036009446686d3117612542488c5e804302841da83af00360ecc01080e9039e15b43198875109a0d544668e3b0da621ec45d833d092a0ad40428bf481d306ac46180e910ea18b407588bb092222b424a882f121a1d543cd848b021622ca075c523014103a605081c901d221340758317115a18ac10185a39176148e36988cc840720bc24582b508b622ca0dac33f03620ebc013801b10b606d410188c303ae084c46682a10b463572101c1ab10b602841da83b30ada159c319884d11920d544668317053a078c3248e3b0da6080c43d88bb0e7e0b341b4849509161d6441780fb116506d60d883b5075e466c0da86330a8d06d619f88c310b606c41d78875036a34d42d188cc867f06c4349429f824e06c40508833053e20e419f86cb0d7e20ec41e83e58c6242b219fc29f107220d4188c495004a006c24880ee853f049c41980a10d9e20da0e2c8cb119e1abc46641278806009c0e2822b024e0e8c15c8820838b049c40e83a2824f06c4349812705a6071432686350d8a3b1a0e2c127063e0e8c2018027053e0712093c3a30362028419f85230bee0f94093831087cb0ebc013801b04660f946fd8f331f9231ca291c01b075e027c093831107ca34d46fd824118e10f961098f82867f0cac1d18403004e14ac14fc2bd053d0c4642d88590d82215a170c4eb1c7d0a7e585822a836321740d841d99eee03ca0d8c1d90b7e214c19f81b1053e222a12cc26f0141076605081d904b209448cd826e83b309640d885bf067e166405083b5076216e4443888b053217ec0ec885f0356148c3e087c70f961e2c3ee88891b82210444986bb10fe22141f2849500ee20a212cc5bf067e1664435831104b216e444381b30c5a148c3e486e505c1096620183f50b7616fc448833f03ee02841d7801b00420ec4445826f0d8e221424a887f1052195c042807718010766050919b103609ba0d8c40307ea173c2dd85cf075e09642df833f03ee009c00d80210cf6353442e8887036208cc44588471a3a07644c082db18aa053c1b2876b23b21bec9408be8908f06ac0d9881b10d506c644381f7075e009c00d81d710a606c468e45cf875e09645898b0f0806009c1d98e4f0b9e16e47a045cf875e09641d88d590b7e173c42e865791220284137888b0ace1b1c44488850792122c44145cf8b7e217443f42b5856a228a2dfc25901420ebc43b8395014111061fd8ebe867f096405083fb10c60cfc22085bf09223afa2dfc5cf0c6219341698ec70cd216fc42786bd109116fe51d85be8b9f19344328631075e0fec2e7856b0cae3b1c3348d3b072a35f46a685fb119e227446386bf079222dc24588b08caf2c3c1c98b2e8b9f006c01285cf108e125407945cf8da62122220c657076a0ec42e784411b8215ba220c33f10ba110405045cf867e2174050844110c616e429a8403076a009c1d98e3b045d0cfe42e884501420ebc1fd83b11116219c19f88930ad61aec43f8d3b111222142e7848b1b320f24441486790c6195c1c389b72135218e43180a110ba22e41374865875e0ec46ac83931aed218e42e80a110ca211232bc85d0cae21140508403004e08c4433886310921b3c42548678142219642686c91091195e20180270462195c45c88638cde3eea32bc403004e08c4718885d01420ed41d98657111a21046e38e3f1c76401426a88671116319c31c86cd10d6220444283151b9613a441f8e9f1105210619f888a8caf217443180a10882100c01382311c62096405083b50766371c71f8e3b200a13544338c670c72219443988cb11521b4445b8d571b9613a43fd8841116238d432b4865875e0a6c1ca8d4c90c7100c013823101420fec42f893910d2371c80288630bde1b3c2b5886492731af44314933871238ca45cc40307ea15b42dd487787323532433c40307ea0fec2f785690b7516fe20183f50ada16fa42ec2590745215642483271115214628386a89063193c3348ec6904b218c43286c110cd049e15e8126903f0cfc46788cb0d72222a40ec2bd1041206e0508e43233619a419f46c5880610041959275074109be13788cd11961b1444547f58fea22e445d86c1116d1fd63fa88cd0d9a) (ReplayFast.packedGroup 6 0x37c079463d8476025a31dd01b1b0518d60a784c089630fdc2588f470f31118e2318ffa8c6747d43e8462d89721a42311c6a30be10096012823d17b1188619981b886d7068c16742dd80b60daa0d6c2530b1a0b740d6461fa15e2f022ffd20520c917ce259839e8bd30e8c2df88f883b7054464b4117808e068c2ca8e3104a2076c1bf81d70642077403281168b9f0e8c4f485bf8a4601241ca815c8b7b0bd40f545b98d6a24a22d9cd7502750c5e252820686270c5c3ab83128b471a2c75043cb8c92192c1e54563886243847494553802e41ba299d23d1dc203ca288c14d0a2114ae209858d1c15148e1c88e0e89d33ff40e244ad827a4a2a244c14d0ccd0c8e0a6814317910a2e1458ee70646435223ac08f20f10b1613e8afd058911be1d984ba81c717c405987328037006c0714441803616ca0f5c01b03d5041600d8104880f006c515422d803608b2201c01b1c05045e00d8116838f006c0e343fb803617a21fac01b1d490ed600d8e708767006c33543b1803640921cfc01b080d00a600d802886d71f947d143678962393a19dca890e010c761c28e55051d0c56553822e85c309fc21a80bd1d0e007c8748593046201941068ea906760b1433a816f1c550b3e2c681ac857f194492542b9829e3cc2112d2570f61061e2508225093d060e16782d10db105960b2841f1fdd06060c0818b030e060c49a42258c7a3baa09acaf9228a427c01f856909122fea081c01b01be010409a89e702fe089408141f38d6a1ae449541ed8afa17e42ff41e580b6106c38d80031fe1073600d90371fca38fa0dac321039a3df20d8c3b900a505ee00d81ed03e600a207dc01b1e2221f435440eb82f6360a074c13f1f2e49fa050c063085a0f5a042c4a32455009e0128d1d047a349a012c243145d00860a5836a8037008400d80eb036a0e8a00dc6930806009c22080850c6203ec0508491036220c400d832b01d216e4117401b810a06c40f28441010a06c431888310922028424a801b004a03a42dc85390b7a03ca0d8c0850c62185c34840fb85aa19bc32686311d8d03a607d8e2d01d21af40d841e58c9a18c41da83b30c3a19bc34283a283a3084c2a34085810a14ac050881f03a20afc1d141d1810a0284295881f08060fec1d883a3057217c48af826e835f0bc417d8562824f09a4085c0351f99021609380850af214ac075810b06fa0afc1d2410b81d60c9c2bc40858cd23ddc0508085024e03ec07486cf0aa502163278669035e049c07d810b010a21c41dc853310dd06be1da83b30a45042e0938553111a12b41be85a2810b19a409380fb010a12b40748e2d06fa0284366810b216643dc24e4085862a188c06d829105f60bc407d80a1073e0212093c12703ca19a417d83f507f6214421d408585f619a404286a91b9613a426a883f110603fc322831d0ff6200c4408e350dc611d424983df022a20a2093c1d106ce049c075407f80fe459a093c52b06fa049c468831505c221ec4d48ebb10b6387c0d742e1824e0ed41d986751c7638fc17090b30c7a135442188b31d3e22b21b3c7f50141074609381d085970bd4190826e83a321d4075831f03a106be0d7884c8567414c711910a8203040424f41e58c6e20c207dc0fb07ea0fec21d41b58a560ae40da852a81f7227407d889f03ca229435b80a083cb22742df80fb113e14ac05086cf10fe0afc19387ec81f703ec45281270922228c24a85ce81f716fc2b5889b0c920cbc44e852b024e228c24a882b014215b424586bd1132225443f80fb057e0acc23783a510c221b41b381e515560b2c5b745bf8b7e049c45145bf8b7e227c44e852b0806009c24a80a10922173c45286bd10fe0cac58588f70461173e318801b042a20c22dfc6550af2227405081270d9e1adc451887f114a18dc1be88310b470bc42b1c0db05220e922a9c8ab113e0ee4460452385a618ec30e4085810a221444686cd111512b631c883088df100c1fa91a10746095c3494401813e348462689aa875f0dfc2ca40eb81d6049c448400d827e00321adc03121fd0d5e1d989e486ab093c2e14313862e2aa216fc31305bd0cfe1ab835a867b1af45214311884e3afa145c0412255082e145820a85df10b42b141278cf6049a16ec0191bf90b365ee9254856b15f42f9429f87521882137cbdd1e45096620e84ac840f0eac8fb420384721b6a0e2c14d218506d620180270569049e10381b504b207141fa83fb024e212c15f843e824f06d412c80a1024e080c0e28403004e07dc137829f056b0af4115429f836a208a137c3b50762493212cc1c50142049c0da820306fa03ac30f86c1113a081c14883a1076a0ec41948855105a0b740f081e3104a3704463420787460712101c8d30d82233a0dac1b509220714195864d024e008436283a105f60df47638633036106d605081c5024e499c0da41d186fa0e82085c10b114d071612c80eb0042028444586c7110a124424584951102220c414887f0772111c07d88870ada159c32b8845111211cc18d81e30f421f3c3a185530bf646920dac8cf0d8e22f2093c0a10d32049c0e286b70d622342093c6990142049c0e88491040606d413788750042122c24a88b3114620bc1dc8313118615b42b3884d040e23220dac2d3036909be05086b103a21244101802110e6122c24a88b1113a20b407483130ada)) (q (ReplayFast.packedGroup 6 0x8b2201c40b080521060a68840830f2c940c348b78bf6479a3b7c3ab0ede128c45b40fd81fa1b62467ce4f0b6d02be6ec8717015e18840944765894e12a419ac765066923362e883d2919726145f048c9848e0262463c391046a0a92462c15719d9230e0689112913f12d444f43d988460f648e180151e41230606d8a8e917f27244c382a3138d22f60b08157187922ee3528944856717e415948b9819a110c01c821d15c62b8404348b5916a13ca45bc5f90afa09a402d8dbd0bc21c0c34c8783134213c245ac93309e1228e1d4808b2192228c37948b38a82083a458c65f04dd043623e816b02190dd61ba8d62915f05743438048915b439486d48ab90fe025a26bcdd909ad10be25a839e844f10bc113473f809a1cfa454c2530b1a007c036822f1fc246e2453c4ad05c9228e3c888a2914b05540268f729147129490c901e913340e423d8898813b01040a88e27013a0fdc081489f8b1a0e7a1b3c4130be614ac1b38406913b011c3d0489b848a091c6944899809a35822dac58d13710d061a085b50685225634c8ea88573091c15c43c5885a2c6c2ad83c5090220e218fd16b063d11fe217806908fe11ec41a44fb885613ea449c4a519790c7e2168b1b0ab610b43b88839003a09f418f84810bda1014882427184e2491a27dc4fb2071224612681b8911b12347b6488b8bf24a1413487df0e9a3bca444c68b0a3a414c444877b07da44ea444d0bd20a522160a68501110904de25a8136910f1a4c4e0488582c237cc69648838956051486790b691032a743d8487f847608fc04f487da23a1dca02bc23f012a1bec02b86f290b70e4c42d487b84763c2c04b46c58d8a1c0243cc69314691a7681f8d64871f12ac2528d088243053c0904373a0e2025a02cc41f0a02129489280590f4e15f465e405982c21294892814d0f4e1ec46ec8791197a1cac7fa9153015a137c2c0819500b21a741b9838e80af1d2c3f38dd900ad21de01e821916890ace2be82b2876b0bfc17e806f076921d66298299021521ae1d4886b1ebd21ce1d4886b1a59196e2d18e750cb51dbe4358dbc89af135c3b74837805a20da26bc80f09ae41022a1c0df1a190ae60a782b885070a0c2f742b98a860ae2438c161219921be252814b0a024432436ced5073d1c4e2f783850e251b6e0ab91d2844f089c11191ab073d15462c986da86eb42c46b64057847e17e42be82690842293c4758e07101e36f4820917f0bbe078c2a8805706ea3e42435c7090c51118e2c4858b08c521a60a58c4e8ca7194c4e689fe90cf2c6c5b9486588423fe2431d2291c9242da430c0351f111a9667986a50ce60e7a42fc3a30b7e27ea42ed23d0046183242dc23b10b506f622481bc90b73c2c1434859946e47c44fd4807849a201a429c68710a5215e4898e190c69215649f8077131d18e64c589951331039e31c80e6909311e41ea483193d6287435c8a208d5f1634576467d943a28843578a1e8c470ebc596461587e63542146c435051a188a1fec3fd1e6d17d6254867c896312ac418436b896612c2128c25106d50b862fa82e085970c94165460d8c2a183235dc6c70d75194e3648848869f193c1a74315880a0c5213bc2fd04ed0a7e045829e8c5f164432942df8c5e0b7a24dc49b1a351dbe0468b1e85a3011c3b741bd85a206f2325c64b1bdd149e11d85268c1b18344e842b58c920ad22f1c5fb0bc518a6046862884ef0c1c13b4853829e114a18fce3f06fe17b20eac31f03a9120e2288105090521464288cc702ae3402428c16102b23242366c6c70d99213e58d80e68da728dc51a86b513f5039e7fb904f0619005e07380168b7323fc2dc8926802f005c8ea461b8c361b4c36786bd12591b4e49286b912511b3636686d314212136519884b14721b3c4ff484b8d921b1c36089fc8d771b4c35d8a1490931ac43638a00868725944ae89610686257a0f9c92f03e649f44804847871203ea329c4b323c918e63298ef486930d244ec89e2869318e41a9834913b918e64e7834313a5186e47f89010d6e24121c2c389070a17c21a7c6391c790d161d987fc867f0d3c4d3833f13aa0d144ef433d9682186c51f833d0d82284a1a7c38b069e269a422c4131f5e10b42c3855b1e6d210e02081511ccd210634381c5072a05548498360907f347c11d8012907b05840a4881c907711ac26c48398ee201ac7fb820d0cbe49ca41bc04f004120d64df80b8906740446ac48318286055c20f850123ae205e39287230e32376440b482f80761e82416c09b129120ae10b8cea905308ec4d2462184be1882412c821193a08ec64d482381de14bc0fb85529043090411b815c903f269402441ad882606b240ec50321810b7616e881900063e5240dc659093905f60be84f08cfb141433e84ce900713fc02447fb873214140ca47f58aba47fa3f6c3990a0a27ea3f2c2db06c91f1e27f80a88977038406f84ba8f43037c014479b8196377a2ffc04701e6449c2ff4799976a08d45dc478b806241741de4757848e08fc0ae475583d6360a3a1c6590af11cfe0d180288e1f037c75c46e38d4203da0a3c4ab028d17ce2c585f28db7120407d85ea8d8b08cc54440c597c603146534685871235e233cc64b07a519d68b685ee8cd718d460446698cf644f2333c2450482027a2e4c3ab0b91195e91287be8b931d6c3bf85c88c8b) (q (ReplayFast.packedGroup 6 0xc8c63b44c9917a02940bc87a50e0a1c9c0a98c3712960f7c63181c518f9124e6ef840b084e161c86f839f096e12e41fe88cf1c9e155415d87428137026c00d8071014a3a9c2069103074616fc34984fd0a1e004c02c8179092634446db8157056225fa249c14d0d163a644bf823d118901662069103008205440df841100b2040c08f8495092612dc87083fd09723b9c2ae85550c3a411480086430991143e34985bf0746010404680a5083e05843d287050e121c9c0cb8195021e04f4208805902f2131c4bf897d0b360a5202cc04101be06fc081864121c201641fe431f8f6a3aac260409b803601c4052809b01a20c7c63f8c5919060e8c78e431f80361e94384841f00e2029404d80d1011a1a4c2f483a30b7e360414a83df120623fc235859b12da31e204dc09b063e004c61e8141117a02940bc8c7f02a61a2c2d8431f8136109c63f829101b60c7c63b83df0b2642bc67c920718950c8e1ef841b0062398483389550e06144c0fb8783137e15ca04dc4270f4a1c143db8161083e026a14ac3a91ea9026e25285011129006e00d850f084e02945168b39064605e475389d5179e2fb4009839102ae0e8c60b897d1292237c282809b226a0a544bb49d59d4e20762c3840b084e0e7c25185bf11f9143e00d850f174a2eac0a68501094a05840568723103a2ec2287c427164602941d185bf0a1e05e445e8c3702a62522287c4270b0e102c59185bf073e0ff4251831109fa047401d90df014a037c25c8823027a23f454a8c8300261a1c26787af0ed6243c119836505b603cc2338f770a1e3f4a487c9bd0ffa234247ec31109fa05840568f2a904712e406f81bf0c823f4c348850f8a1e16ea02cc5551fa5006e00d84c51d4e01644118bd118262fbc7f981570286107c40b91b51835208e02c84c5104623f45e781570aea305a47ec16110e22f242ba801090473a9c5f68bc7028605744ed912480b31314753842700b2304c5f78501013e0534054893f181901660528ea7098a0544020809d160e040c25180591046004c0a6868b0722269a411cea710e22cea02ccbed14a6295c280816102ba168c02c87b10e56071200dc8fd00362eb44878ba28b631a4c4a840a18472147401d86830bfa3dc44a385b123c21f6422a813d0e6e208a00dc01b117a028462d8c3f18fe12940a1841f13a7205c3fd8c868143006c45e80a1187a31642ba8c828143006c45e80a502f230dc0a980a10a460e8c4a447a18f4e41f4024401b884e006c62d8c7f0a02027c0a6893f015231e200dc01b18b2004c1c8823d0d161e8412e83a30d2626ca3d0ca95152e1e8200dc0a502c20284438801b115a311c28e90b118c6414438087d71ee2004200dca8d1516037c08e803b003502860b0841f02ba44943d38dd90f22291423580a120a2315a3d0c0df023a00ec052801b83462cfc3d0801b22120cde2138a6f0a5a48f47e9833706720fd479d898f0872197c0c348fd884e0ea44e98bad1756058428084a511fa1e9c8928ba491fb107c3c888fd09be15ec34c8f5c93a70a4406d821c93a3016c20d80211805273e2808d688a17142c5a849cd82ae1fea40ccc0b10322f32141c4310942126c32f85550505272629681dd0e871d0c30e47f58af21fd42b9416b82d6469a4e0c5a1104e10340684895912a137a4dfc549055d26ee2068826937338fc74049ab9ab23d946cd49a99eca36824d3c3a30d2625c24d0c41f02c214042528a4720e526567b28dac8ceb141c2138e6b07ee0fe402d841b1bb21dfc8288de302aa097c33a498f843200f42b985790aba197c4c2498787221a2c1b0482d905a25da4c2cf3b1c4126060b091b48cc710348b5866292f713fc60d4223844638fc7024965894a0ae24a6cd091b5a0e3c0a2868308a515c6296857085df0bbc2ad8fdb1be215ba498c94d19110636213840b07e906060c08931031a2522237c46f073d25868148daa815b107c6ec8791015a137c12f86991c09257e6428c6910e232024aec423236d0636087818f0319253668c8db9042e369a1d3c15702c2344a145c3a705150ac695082b08d471a8c1fc842708720e14399494582a630dc46d493f82c246dc3919130926f093c0d18eaf07ea054418a490f975621c45d247a985221d5c11e8ba48dc7055c2ba45919a2207946d44575828641f43d487fa81eb03d483190d4831b24dc4bd818d12990bb621389ba858b39d481e421d82360872108c5910dc5046e10880cf084e37845378ddd00c2017c08d83f905d90876067821d1bee15d4162890e927338648c04935884a0d9a44fc40b113d16f606f8541051e0c1c2de4873894a21ca499d14f0091138e27182c8885f1094217492f81b62972496c423163624ae109804704922c0c13849259fa62c9a489c40b092e11042da48cb98163fc45e746678cce232a138c0470492068c76082710f41240628e900a8f5b1eb41df40af8e2e44cc057489f884a227a1d8c425076122e623a87010e6908a611488b891f32d6c5ab80571ab523de942868b1655235629c858d1f3d228e2be8b148e27140445142bf857e1c4a26bc42109ad038e21a80e28207054408148d3806649ea444c243111120fe410883e916f140c45b44fba2d613ea1fec40507f90b8693482e08c1b185c3064229819e08a213bc2f504ed2346205909c81cb12dc072422d8816) (ReplayFast.packedGroup 6 0x460402f86f280b3109c04880a500b2052c04f90b50de61be43938e17042203446ee840107f233e460d86351825084608e840100bf164c07b4059884e0244052875700b2097402f80d1051623a202fc11d0122016412e80350eae025437c87270de61e446ec86fb0ed6037c213859301ee084488183f700be26844ca421189fa1a4c3ab80df084e08441cf84a305722cec0ae421187ee10e402f88ed11e217f494f40f7884e437c3bf8dd90836016c6f1825f0bde15242aa83d3042211ac233881a80b300d43ab80950df21c9c37d876b0de6037c2138091014a14b402c80d12492377434983a301ee0fe486f821100be0cdc78d8dac866f00d404a86f30f2237644d0405f809221040ae405981be109c08e821923b22cfc5ee806100be0dd4881805907f20e1419b43758a5a08645ee80df023a2cfc7e98cb7084e10e41fa4209806a432437986f91bb2385c1ba894d0f4a08221baccf90411087610e8be71eca20ac1ba421d80b6106c01a8ff1004234547b28cec810b006c10e8f6b067e006c20d856101220294349808502f2052c0a98851129e25442d283728ac3367441b8c04810b037c00d841b215e3f242878e970df2385c39386fb0ed620dc0098da1010a2102287cbdb00662742256c92f106e2d6219fcd9519f6300210ec2910036036c10e80a502620cfc0a5809f216a1bcc37c8dd90e4e10041ef905102c2304a200cda9107a36c219fc0a50262109c857828b867e0f7c44d82870de637643d28dad00260a2c69c433f8752199c14386f31bb21e4419f8a870af6268219fcbdf182e004c145c14b0a0a147422e42118efe376406f841b00b641446f1815504be48f471f85f10bda3b442a4845f1eb203920efc14b216a1bcc6ec821103be304a108c7a507be36a2104cdd902963fcc26788190d06106c02d873517a9061609e84551f1502b6456840080b32c94186865f242a127a013c3df0bfa287a00dc027136e0164013801b014a02b4516885102f2246c769881d1bbe356c0098d33013b08d404e40ad80b2009c00d8c5518de05842528501015a1c8c8988c6080b3009c00d8ea718de3184252814d18ea0e5447e4027814a06140138209004e061400d8c71067e006c0c28027014a27045478a910421009e0c2801b095a01640138d9d1aba340c258809e804f029402c817910a21034213891b126e009c1d185bf11be02761d185bf10590166052804102a2104408184b9013a032c2068427126e0a2c02c44ad830a006c6388c5518de05848668c60830b006c0528ea7030a31842568c390396055c63686750e46071463a44ad80363a9c63890af189231841218185151e2a4406f84b5028231b433a87230ece210463a418580363a9c6378ea718e231840b0841f084e140425291250f4e1e4444a409b823a033c6e2401b803626dc00d809b095a0612264c693074601242df8ef6895b0294104d0c7138107d686f8209061a3cec0f5817b1c2207d2218d02720f9061604d801b014a061403889c0830b026c00d818522d60cfc61f8c5b18f212ac0a181570836274a19fc0a51382047401d85a1104e1a8c2838563067e0c4410c855321ae054c8ed433f82562a14551906d0ae90c4608e803b0b42209c35183f70a0e158c6358431039e0bdc23e90d7093e13c432c856b0ada1a842c74185803606145d68a9b15320846086811d0a0e037c63588270b421a8c0e7852d167e187434983390c5d0616052801b096a026c21885071382209c2d0856302d61a8c0c2825d039e0b4c16a860b0c2e2a2c0d78695067d073e08e803b041e435c32f865d2469061641385a10d4602944e0811d0076141c2b1916b01be31ac296821923b22cfc00f804d00c2061411982110a26073c2ff90d908aa04f41888a9318c6187419b868b0c1a055412f80a70e023aac3eb8d928623209c2d086a30a0e158c05289c10cea1e9c81e83a315460cc44c242118432477c4c74185a3b2018400f821900760614776898481373a9c04d41cb8a0e110c48c90390d460fdc03581770fed050625a850718d610c423d8ca522c213c432e85611dc5026e00d809b0522036c0a0916b039631e461f81570645072e41385a10d460fe41fb85070ac631ac218831107be084419181cb02aa055c289851d234e27246194311a2d6158c635843118fa30ec2828157028641f43d387b11bb21cac875819304be043c2f885ef0d421554792849a8283006c41385a10d460fdc8b585070ac6026c14880db086205ac10687f50a26072c0a08c78839700c41ef86750395050628385630522036c2d08431104e0fdc0b586a3041a1fd4349851307f245ac0188141077a1dcc33a8d7318f905068b585630522036c21883df18fa141434183111c8a264c70d80770aba0502188c56318d610c429680f70d2618744c986a100ee35bc0a0d001128103de34986428137006c8b5829101b6026c10e8bad17522e7c33a8bb10f4e41f204dd16b01be12d410e8bad175219d45d887230ece42bc5d08ba50486210200dc01b013613242ce80a5145a05e433183a3062213f42c3840b084e0e7c1fe84a30062013c2df84ad002605041ef8cf901ee27ac4bc86e90bce055c03e89c7053233b20a0cd631a1236b436d81410d0e3c9a256c4ad1039132604d801b084e161c86f8071014a377c068829101b60adc24988bd0992)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2442b081ab0246049402783a71d3a396c05380d301aa0dbc0f082d1021e0c4c0c84561805a013c93b86f70dda1bcc38b8123012201e408782d101a63a7228dc1df0a36305229ec23b134a307228dc71d180e00d420f908500421bcc02d895d181d143e84283750de513be25384a90ec113a6807891d1ff5138645d8077133112b60aa849f896a46c21bac7911bb210841ba445b8afa091c700444f881239aa223c25f092e16d419c87fc885b3d946d344159eca36e201fced9007d10064c08ffd1fe90f2e81e8e571a7d0e161d48c0d14ca18a41c285150a36129c25491488783345c4db83a6873b192433c438f8afe1604848438587c60eea1bac501094a058453a889286731814309833910b90d3e210857d09c23a221a1c1df17f90cfe0ef8c18866f376c6de43319b6a17ec6db4311a50a39d42d142ff894614ec80642ed8bf20aa43308f3885bb07f401786ed0e6e113c1e042d9a50a1a2c1c882b50fb607dc3b487e51d450ad62fc928507221d1a145c2a50b9a0ab213ec39907221a3213cc1fd046e45cc2e682a484af107c0b089cf0f4907d62c9825d0455000e255814b0a0a1a0c91584530f4e000c38b8e9c83bf1c7400d41cb811a107c4b98294826713a48284059829a3a6200dc05922d6006c0fa8133012202940e580d11bbe077c10ecd9d083e15820efc01b0266072c02c81f5014a024406881df085a10544d48d5a83bf2fa46ef81d91809072e099805903962d6410841cb8036016409981f50522107c256821082832d4418c862708b504ce0fa8059085a006c04880a50282095c10e80d11bbe04cc0e58183029642d437986f91bb21c9c3d281de839710b4052809101a2377c0e58d6b1b6e432437d86f90ed61c9c06f8ddf2492004c43f884083971054099cc13026643220a0c42d163616843f0829101b605040e5425783ea029400d8091043a03442cc8693074616fc9508902843b016414880db042310b458d87710ab625b441c801d002a212413e84811d163b4488182ed0cb212342b7863f01e5082686486f91c2e052c282903d0772117400941f5a16201620efcd11139a36da0eccf65181106fe7818010830733bc10b8d6a82ff016c20d80350752023411f911921c61b7c08586f30c561454130877f03060f2c4ab8d8d088e394415a87cd1cf61d6c33287c28233300c280811882ef052474441198296016c20d83ab011a05842528ff50d8a0dca07bcd6b106e2fba077cbeb19f6358a042c41b00b6394a02cc01b0122029402c840b136e109c8818ddd09fa021416c82d301de034401d811d241e0fd4076924508aa128c09e910c81df0a447b580db16b2107c256408580b2102c6ee910309fa26dc2c3801b0122029404280d1007604741d180f7023205e40a5815301de21446bb883307222522077c09102a6052c01d90b50df2385c1c784cd099e115433d80ef01e216ec0da85528233161c21390df0816037c1cf84b9096e393c2dd8e4303b103de20583a31bba029400d809101a2047401d89b7023203dc0bc814b02a6214410840f78816161c21390df136e006c05280f7073e1bcc25c83fd121e4564411411980b6106c08e803b0816161c21390df012205dc0a58153216a1bcc6ec877f1bc6097c70285ef0a9215541e9846b0232154c1cf864101de19cc83541778816161c21390df136e029407b839f0de60ff485a813d104504b60f28ce8823f00d43799084823315ac2b4849d0b76117c1a7408580b2102c88184fd084e26dc2c3801b014a3dac12b849302960214428833f0a1e106c7444085829600d485a86f31bb21e44042838f1342004c4298dac810b376401a805b19f23fd4465405f8c0e119c24d405980b2006c04880a500be0b641698119010a270401d811d02a603b2042c2910296036c56d808482330b5405281bf224604f40aa8085016221fc1b98b6b1eca2dd2042c2911e3224bc06d8e8908362d5202fc0590b42209c35185070ac631ac052808500be270401d811d062214b410c898f0a7a435c30e8e630d42258a02fc0a500b202142d088270d460fe41fb85070ac631ac213811900be11f4278849f0d42196430e85551c35046608c811f200209e47a1405f8b42209c35183f90a0e158c2138177041a258c3fa86a100be484c0c340858b42209c35183f907ee141c2b1842701be05ac04289c100760474188820f03ea0b8c1d18330810b109c283882707ee05ac06f85a10d460fe42b18f19041a1fd4349805f0aee15742aa900100de061c59486a10c5e011c0e38963025a03b202fc65f0ace0dc202cc0850036024402c82d305aa0bc417d860b0c2e02c41ce869510fe1aa402f814b02a60d0c0098ad905ba2cd202fc0a505fe0bec0bf82d505b2109c04881bf027604f42029249012e17c406886f304be483c6ec8de308aa13ba02cc085084e006c04880a500b205e40a5815300be03442218ddd11b2237427e83f910a208240ef405f8036024402c8153029602940bc80850746017c2c88161042316fc4a4405f803601640a580850eae025c3798dd9014a017c42890511355017e2e3821c80b30214213801b0122029406f805900be034419f92491bba106c1fc85610eae46043798dd91bc6414412f815524ba17c202fc01b010a016402f8d5d1b3a052c04f8d970f8e369202fc08500361d5c08e80591356) (ReplayFast.packedGroup 6 0x3439d800505b603cc06f8d1719e23d9468c402983ee06ac08e803b00020edc00d8b4f08aa154c079919b1c7201845ae826e80031c7401480d3023200046ad850701d3057434584c881a7000401489b71ab500a60748e39009a034c00080711c0e1c0438386f50fae1d2c3f3802901ee26dc08c40f784d21084475823f0bf242645be88a303c645fc102919105d900a60748e39009a034c70387010dea04742a9803b000200a408c823f230100a60ef80a522f200a469940e981a600040fb80e901ee046420580d3000239ac48c8d5b1b2a052c6de87010dea18f4009411981a600046ae8d9d207e365c0a58dbd0e021bd445540f7823a2c940fb80d311d600046ad903f1ab204ac096810d116503a62838d5b1b4217ec293801281a71c74069840b03be00047358d9e81a7077c000871d1b3e357c6d1903f047e36640748d05096a037c07b8d7d029605548c083910d1604ec79486fa8003077c03880d302c21c746af814b20521404287837500021c8c3d391411ffe05040ca40d389aa034c0ef871d023235f411d814b02c2025c1b986f312ba366208ccd2d0e021bd48c0823b013e08ec37a91790e3a047401d81df014a349c089ce310052188c2a940d3883e008403880d3047e058485d84f90e961f9c08982690bf223ac5278b7d09ae228c8bf86250de6078c2849099040a1d0429241138e3a05840ef80f71b32108c2868af881ef077c1b981491af903565ae85692289034e252850105720572010c0d3004200b438e80d501ee044c67d88f8822703dc06980d502424324077c6fb09f203ba07bc02101a6035438e8165005a029407b82471d223a5c2fb86fb09f233ec6d08d15170e0e6c08c8dad1256351207bc1770041035606a812101a6108407b802101aa05940898cfb1a21044e0a280d50042013c069842102be13f404f814b216a0a7c37d86f30df21dac6ec87271c2e3934136826b19f6008406984211d12055406f80d5005a2dec6db815b072a1a1c42985110332128c089813b10821cb419982411c8224341af415f8042034c21080d5014a05141cd815f12320fe41fb80df013e052c85a86fb0de61be43b58dd90e4e393412f82091c5e350412088411b6d057e06a802119f636a20a2c71d01aa0872077c93302b9035638e81e102be035406f80ef09fa04840248209004200b4069842121921bec37986f90ed637643938e4d1f0220fc0a2801281df029404880d108160484010913f01de0f7c0a58fe708d23cfc80c415f83c2035406f840b004200b40698421092e07942da825f1c9a1c0437a8093027a3ee43fe40d58752102c0b28021005a013c0698421011a0354168801315be052485a8e89092e093412882cf0de6057c0ad851319c6066c7c582411b9e1b640fc81ff03790b460488161186e3a2206ac12102ca0084069842102ba0354676420999f600820f0c1650042078467d8d0083c30484010802d01a610840f080951a9e1be412f8e1703ca05746ad86350091079612681e483c3008401680d30842078404986f31bb2393412f82091f021512104c23303cb102c7cd41e18042053c0bbccfb0025048601080d30b8e02941488f5f0e021bd40bb81e502421c7406f8e9722f208ec0f08d2682433d7c38086f50e3a00b4090809283cb3d7c38086f501221c741608e9683c3011c014ce3103460ebc01481ef051d05de069802102ee3d7a0b2c02101a605943798dd910c9059684380208233147422d4057894a2d1a010c0d30232059460b802117da09a42fd885b0025008602b81651826102c0108c0b023200d448c84fd0317052c164824d05fd015e069857d023200d401081651816299c535805717da432459e86fb179e13e4009845b125a14745ef416581a6046401a850e8233034c38e8c0318121a6c21081610a06129428784df0002411a010c1190042059438e8c0482cb008402d80d3011a1c746018ff5062e1c02010c16501a600d401090850df6004c27c914f182d008601a805b01a610840104165806a046402d80d308420084609411982ca04640bbc7010dea432208cc71d081604620b2c71d00b605947fa8c0282cb034c6de8aff17da29b401a871d125e102c02d83c70842232c82880ab02aa111a06ac16102ed034e28d802d009e034c20f802081a7034c38e851b03be00b40528d131b3e037c06a8d43029642d437d86f90ed61c9c0098241031636d40b28dab1f4a0e6c6b6418b8fe608246dc40d58296077c06a91391b69059658b8db909fa051642984a31081035628d81df0e3a367c85a86f70eee1bcc6ec86fb09f2011c0698d1301be2dfc01681451fce0efc1ef84551b563ae42118f530026213c06a82470b5e0fa42bd8e4d04be40820a2c51b03be1c746cf80d31a2602440528145026203442f44145a16a1be470b86fb0ed6037c1dc80d509a20f9c2518e8902aa04ec0098333048e0d840c584d281a71c7428d81df005a013c0b2814524ee12ac6cf86f91c2e07946d580d308aa220c26884fd162e36d406ac6831b71034e28d81df005a013c0b2871d1b3e07946d58423028a49dc37c87270de61c5c6ec86fb09f2048c04880a501a6350c1d38e611cb6003405383e90666097c06a8db52226224406840d5848a14745f987f31b9e16bc03b84c30325034e016804f02ca2e0493b86f90e4e1bcc38b8dd9028a)) (q (ReplayFast.packedGroup 6 0x1bec37984f91bb21dfc0498bcd00b6378c6b0825f1cd611ac1fc83d31c5e174488b8bc48127000c210800111320082006c0010042141c21284b51d2605ac09380030842113c21d83f9029604a40698093001a1bcc81c88a509f504a6148892f005600d40198bdb01be150412482131c5e3b0417181ea81a7016c0018001004210842e380d31fd900360018001014a30045308035026242145fb86f70dfa00343bb83b90709049e0018421000200845398a710e3a301401a812702aa04b425a814b1fda016c094412d80021c7460280350042141c2128a7114e62f4421d8ff107ee04a60148c0c824f00040938bd100021c7460280350042141c212843b1fe20fdc3fb8c0c824f00040108507084a000c2e3849e824700040108123005a000c21080a5024e0e6c094814b210a3a2437981551bb221942838d0b24de39aa093c71d0002008428384250246000c21085c702963a240aa8157093e340a091c1290e3a000c210802d210a1bcc6ec8e4d02961dfc37d87e709f200040108507084a15f4027808d024e04b41d58bf91ac212ac235812319e904b600080210a0e000c096914f0bee0d3c6bb412d8006219468341278006108401690850de63764726825f02963a240aa86f91c2e1bec27c80010042141c212857d009e023405283a902624a1c1cd875b1ac2128c23d84f719ee371c22d859f024d04a600080210a0e109400184210b8e12d42a0814b1d120554891900309ed049e1dc83ca82472334748400383be000a08fd0871c921fea07bc21304e1000e05280910002000c06885a10041000e00080210006113c148801b084a219c73583f7005236cc00180010042113c148801b084a219c73583f70052366486486f91c2e052c4db8daf00a6141481e83b908ba3612014c507084a11ec3fb899f0051006e06d8b5e80070004010844f000200842838003005a3fc420d804f084a029400d839b1a0a037c25a814b1fda055407b813a8037000c091811f003610b208fc0010042141c001802d1fe210946788d5f096a0f7c08f41238e3a00040108123136e368a091c0010042141c001802d1fe20f7c20d804f0002008421290c902961bcc7f6911d096a0f02001c0010042000c4db833e823f37ac86440038002000c607814b023d000e00080210a0e29e453b802905e632945e98003183900a623d83db0051047e000871d180e42d43798dd9006a008428384251fe241442568bd281db40e40368425163611ec283891907ee1fdc2788389005348fc800920c80370f7c0bf823f10e9003612387c508b500067b58001076e006c006802901aa26dc076858d081602dc01a80710122044c22a90c90dee1be43bb8e17077e448428983e30b761e2433d8035076e006c4b0814b0a1e134469c8b690a32147c277411381aa102c08e803b022644a2085d12701e103564db858d0816047401d806301aa2be41648b170fde16ec33684bb090a435407940ed825200344db805b08360f1c205811d007600a40008035076e006c048810b01da008c1678233023e052c0938dd91fda3fd457d40ed82a603b2085c001076e006c006802908160f1c0898129136e016c20d858d023a00ec05b80350246037c07680f3014e04f422a8513216a0cdc7f685b70b761bec37986f9046619ec3b5877f1c2e042c1ce8265076e006c0b080131a860e4428f851909a21d941b04129801a26dc1e3840b023a00ec0148001006a0edc00d8ff1089a33b406f815d21921be470b811301e61154288804882270b2c86a8f7d14b503b607682cb1f8d03be0b08d6c814f03b40c280f280c314e410c803d1dca06842db8f930b121712014c03d001a00041db801b014a0474089400d80521d5c030800d000200d41db801b014e143c8648d6b0de640fc6ec8d6520a2034e0aa8120814f0184000803519de060c7f8869c80c321fc014c00d000200a413482870df61bcc3a58dd91c0e013471c81f7054a38e40fb88eb0722027a014c00d000200d403080291aca40fc2878d6a8053018400082870de63764590812b006a0edc00d8ff10e22378c8288cef1ad6097c0144061801a00040778286801b00041db801b001a21fc3ab8d70801b003401d8001076e006c03080d3014e36d420a8d6c814f00041db801b001a018414386f30e2e376408e8c6b0a0e2c940968b711a7a476400e801f009a2cfc0a08d0d027e055c39a80a707ce097c2368128828301840068001076e006c0968d3d023a476400e8b3f003e36bc5b88d670a0e2c9463582870df61dac01d80a50b7a052c6c2846d130d04b600083b700360a1c3798dd9006a3fc48288155025a048468b412d80020a1c3798dd920a2055401a8ff101220edc00d800d0df61dac0968d2319ca448c4348333130e34ba096c001050e1bcc6ec905102aa378c12f80351fe204742838b2518d61bec3b583b70036476400e801f167e04845728cf11de233f41998149130d04862838119884a127a07bd00509ed034e1db801b042e1c441ac85430e7e34f2030c001001a0edc00d811d15f211ac211903f10ee136c6a1400d80020edc00d800d0a3a01846d7903f08462be42868db480c30a1c3798dd9076e006c5c68b8b006a378c7f8871120a2097c68b8db50053055419c84250a0e12d42a08caa801b047401d8001076e006c0148287169e373c37d86f308aa) (ReplayFast.packedGroup 6 0xfdc055865f0cb203b40808141023204b423d8e4b133e00820a0c13f0e3a00040058c3881db02ac32c865f0006141c7358e9507ee016c000871d0522230409f800f03be329407681450232050463e414598ea05062fb86830273141443c411988421094046803107be4474374877321ba048c1dd81f70a2615cc2a482af010a1e040aa820712c612fc25e90ad143103b66398c8918f60f7c6bd40e78d262862055c0030a0e39ac74a83f7084a016c000871d052223040ef80e7027203b408c86090282144c6398c7b00620f7c05541198a0e05c408c414183be1c7400180010522230409c80ed084a141c73583f701ce3a543048513095a108402d813f0e3a000473087010fae402c63a832318f904e621285071cd60fdc073813f014a040409c812d08f605f472541398202141c02d813f0e3a000409c8c43187217dc28283df142d04e6005813e825b00040058c3a8203141c0018e6b1d2a016c000871d052223040ef8c731882055c191800d18f5039e23e8101234d016e000813f001e077c073805b1755039e000871d174e0ea409f81df175e15f4210808d094a05843af87b500ae2ec202dc507175e2ec42fb850517621a0c43c40038006108c09f81df0002029402d8baf174615f413485f901ce2eac283903908f60344026843d1f561782073c0010e3a2e9c1d4813f03be2ebc2be8421011a12941f8875d0f6e1f9c0a28bb080b7000c09f871d03be000402d8c7318aa15f40f685f90a92458409c8c6e80b704fc000808d075204b402d84210afa07b40738c59094a1d743f380490bee2812073c13f025a016c0f680b10282000a02dc00303be00040528a9f00b6057a035c2f7060601ac073406d80da157c3a9415f809e077c0008c8103be000462e8003084604fc8a0850102c246dc644846b0e461e9c40a91e90732065c56b865522ed04b60018423027e077c000854922c20f54235812d1b023202096c54908460f5423591610752013c000808d084215f40968c59094a0a541f887090f6e451c2ec880309b104b62be854922c23d7c2fc886b0e0212943eb8f0f0025000e09f81df000204b4001854902be2ebc5d48ba3084215f42fc82690bbe1fa43848dbc82bf04b40018549027e077c0af800118f607b462b415f825a000c2a4841b07be0abc3c087850e1205940af8de282cb04fc0ef8001011a31740248177062e31620afc26902c904b600090ef027e1c740ef8c7318aa381c38087d7250a3182001c00121de060c00090ef027e00c409686e90ee605fc289857303ee000c1ef807c80071dcc0bf81df000231ec63e8c570bee000a096c1df1bb2057c1ef83a9027e077c00080a5025a317464485fd01a2242a0bfc0310002048c0bf8c56825b376409f8001011a15f40968f5f203e05dc62c415f800231ec7af8c56800715f43b9874504d2057c00186b90555060e0c187d5027e00045d181df175e4a145d241838002077c5d79289174505fe0ef80010062048c63d8c7d1ebe39948054177814a05da0b2c00103be02945d78c7b19120f7c0b281778a0e0344282890682cb003c0ef800112bd057e00080311ebe1c1c3d9815f07760f7c8f48c7c82bf3d7c38387b30e021f5c43584a5006200041dc84bf097a1bfc2d6829d0dae320c63e84250a0e1dba0a2c4a50846108434d85e309fe152450d84d8827f003c0008bad0e3a04fc6384141814a016a09fc001001e2a6454d813f18f20034000800f03be321463f84a521da095a09fc001001e077c191815502c2055c63f8121187d04b60008bb11ebe0122093c7a70faa402c52a8ad680c312ac815907c801f077c0078001014a049c09689b718b201840688c830bf60e641d188fe80c3000409689b71906018422a812d000226dc0078c59024e04fc63b8dbd0e023aac288801280c3003c000812d136e3164093813f18ee09a464185fb0732375c1198061022504fe00780a516662c5c068806315f212142468dcd022504e60008c75174e1a6c001413189aa1a6c27f85fb139504b60938421001e058409680570f6a1ef475587091a5a37240ae412d801e01240938885002104a62fd912c824f00040078c5d136e32042808161024e414463d8423127e31a2093c00102c214040078c5d0e0a1c9c8988c68815f14e430a8ebe815721f4091400f8002077c0078f6b175e26dc64081610f4a1c143938c89038a31a2007c40b0b6a19ec126858d092e18dc92080ab001e2244117825f035202bc01184a5084214040b08129024e015a094c40b0002023455289251fa631f409c83ab21ce04f419d40af894a10840008161024e015c6218143015e3b32093c1270f79003e20585b5092e18dc00740ab892e102c2da89b70c6e10840078001169a312c24b853718de00dc2948a97081616d431b8513049a16349208891045e097c00f88051756013c05587010eea048c63b842305920f5c492845108dd003e3378690801704a40058421001e04a6255857d084222e431480070e3e3a72007c00f0e35049e384907282470f7c1de40d38f5a144204bc243246100862158b1b247d000e02782690bc100060018001136e0082049c0971ba62df202dc507084a2c6c01480d10879000e00180010042024405280d10b41003601483f71cd5000e0918003024e15f4210800100421094283800d0e3a2cf45e583a92192))) (q (q (ReplayFast.packedGroup 6 0x60008ea70086000451680430002094c206858d0b8223540278039014a077c6c880851ebe1c0c37689b7008a00fc00b808d1b4235146ff8dac811b013c01c800104d2010c6c880851ebe1c1c3a589b7007e14141cc85fb212e0aac0fe8ce2810b010c4db8039009e00fc000840d182e0e642fd88d517be094c00983a3046a26c2021c04f007e00e4076810101da00e40278269007e077c0008db7066214141cc90971a2202146098f5f0e0e1d2c94682ab046607f46a0804302a21042042c039009e09a401f8001231a42841198dd71b51013e027850701c226dc027c001009e14ac01f871d1ab60ea40248039084200040468d6b0afa01846768151000210347ee803f0e3a356c000808d075200e42be84210092018467680a5046649643ea875b0946040a027c03f0e3a356c1d4804900721084000808d014a144c0278d6b0afa01848058ced0faa1d6c02081510946040c208404f807e00040278d9117d9013e29a85290a2600fc38e8d5b163a02c4000804f19da3f4c0428d631a56419a027c03f009e012401c84210956055c40b81c50025021629a8529007e2c740588001081a1634492404f829a004a01fc1610072108401f9041110a1c143db8057002100fe0ae814d02c200e42108049063e015a01cc1df00021034027808501d200fc5f880ef1ada032c8c68d310072107c09e871d1abe04747138f6f015233c407a8d2304a635c43d088890f2211545228c5f242d03d6000804f03be021401f896717e103a68638ea717e1038645784c881533a9c0ae4085810a02a401f804f03be35b43d287050e4e05740e28048815302a4283804f03be26dc0748d70815310940e98000810b055c0aa804f03be00040428ea7211633c2042c04f03be000475380ee809f077c000840d015203b407a804f03fa02140b083a708c2350a042c0a901ea013c0fd81fd01c20f7c018841b03be0494828808520ce420c38087030c921f7428481110eea1e0c3e687d1077639b43dd87a308ae11642908471071e072a07ac0ed0e3a02a40ef8d9f0a0205843d287050e4e44c46be404f81c2106c054804f00620f7c3c5895500fa0d2c0ad86eb0dd21dd46ec877f0776378c1578e6d08ae098428486330a9d038607681df01c236e46d980110a020462070c133021a03b414881df074603d40708db481eb000402080a9009e077c3d284010e0a05340a1872719fa037c09640e18732000402081df0026053434380e11a26054406f8fd901ea25c2099c71d021a03b405481df0002103422a846708be04cc5c18b7f1b5636d46cf8db908463f2c0188013073e03840698d130a2618b42dd413388be119c000810d0152013c0ef840d0a0205846c087a508d61c143939131002210040a1809f16962d246c28cfd1f96108c1ea85571249043608684230272140449f91b702661e9c22a8ad7002104e62cc80ed0522077c0008db907321a0c3718d1302a2004c0a689a68267000402084230152013c2808d81127e46dc235872307ae0074008812d82c210042c2813d1d95043607681df1b5621c46c240ed8a9a0002054c1df000203b408680a92142431c6c88daf1b6a36ec0b08132815304340a680ed03be0004206833f183a163428280e117a610bc60a80a9181e0466211893e81c314140a684ab02ae1b6c39280e1102d043607680010686364404f40ed852200042cc80ed021a0d0c0a683910d1605444d3410d8002032c082c59905221a4c1d185bf1e3606fa076c1df000203b45e98cfd218e21c468940ed8dc6004437181df000212c46dc90c71839038675587f0815707f4463406f896619c41cf405b881a118201fcea70001008606682e8802f1634206842311520f5c23c846e801f0d540d1840d1d5e093c12a818900861a4c321800f1d8a3f8c94b8ea303ae005c14781ef038d003e76a8597062a117c0708fb122ae041423c806f06023bec514400384b6210c1aa40018042000c00781df0002023401f871d18e631c463a8c6f0842141434d84a502c2137c3da87b9040e1f9c636880f122e315201fc003084a0084007800100b62a6c54c803f18e1016e00184250042077c000805b153e2a84639803f86d6102401f405b80063c6401080010e3a31544458c60804300840ef800100b602ac640800f03be000462e8c85153e000c64486e31882043407640ab80b600840078001015631fc62c81019116004a02fc60500bd02ae2838003023a003c0ef80010d260e8c055810d01da0b4c16a8aa3151614141a440ed8a0e150408e8b25207e00ec10790d705ea22c2055c3a30b7e003c0ef8001014a30dc0a989a7030228c418e826912b5016e7b580028043000c7b584d5001e077c000802112be3172010c161083e003c000802118b634b438287b700ae321a010c161094a107c1d4808d0afa21cc3af87b500ae0122005c5f70271000e01080ed002604fc345871d000231bc54b80ab0016000c02d82911182003c64186930bee0e544938a1f141a0f7c15e8c77110e090c07b8c4a81db04fc055857d00b61c7400084a50396095c34d8c748157008402d804f027e077c0008c811fea1c04755912518d1002e010805b009e04fc38e81df0002002c6408931188210c47fa400b8042050409f857d00b600040e5800b18790086001805b00021c7414888c1027e003c21285071cd6) (ReplayFast.packedGroup 6 0x18c107857d040a17dc34180d5081207b401481e5083a1a6c2ed80cf0fc500a606a83f7021a07e401440d5840a108c06983d50a92035473581e481ab02840f5868300c6083c2fb857d083a1a6c2ed87e30f263aac3eb812715ae16a41dc81ec81a7034c29f805e81a711ec0f2846b01a613fc10240d380c6083c05081eb03da0794102841d094a1a0c34d84d90f6a033e75587d7249e2b5a03dc50100c6083c20e84a5014207ac0ff82050d061a6c45b84d90f222052031c0cf014207ac102868300c607fc1cc85fd07462832031c07b0e3a07b402f810d023608440318208819f0284349407b814207ac102868300be1a4c50f85fd00f5028689c805e80f742bc0ff406387be095a02fc05f0e3a07b202fc0d3041e0284031825701aa033c10483df00be07ac08689b703ca124c1368179028605640a9894a80bf018c12b80d50142033c10483df00aa034c107842702ca00dc08681f91c261dcc3be877f0de201ec0878ea91c3615242aa82af082e07942838c6b00be3b8a06ac0a101aa0284069820f084e018c12b816507be16840f284171bbe07ac70987730efe2db488d40d38142034c06acf6b0411034e031825702ca0f7c0698507040a03540f58e131c46240206ac1e501aa0814050806304ae07941ef840b0d36171c403891081ab059401b80a100c6095c1ef840b094a13f408681f9086e3edc2c68913049a14d42948fd305ca050c13640d380c6095c0b283df00aa10642e3803701a607ac20589b71d7e07941ff8501094a225c50b85c90dd21dcc03e81230366144c4eb85bb05964352069c06304ae05941ef851d1c261dec27c900b0409028603182570142102c06981ff041203441ef8ddd1216083c2fd820481a702844db840b02ca00dc08681f90212115406a84270b0e08142a8855508be119c30e83b30b76144c069825a81ab02844db81e502ca00dc09a858d041e26dc0f2840b03fe1ebc3d587b30eee03541df41359f1a053412d4109821202844db840b00c6109c2c38135038b0fd408e803b07fa15a42b38e39093a007c2414135936e102c2dd83b3073e00ec08e84bb1c8603ca084c1130141035628981090b7502860ff816503d608e4050820f0afa17e406a81e51cee096a084c67b116e081206ac1eb03fe0594050820f19fe1f6c3cb806304ae2ffc1ef8209056611542839101040a19548f440a182ca07fc0f582390a3a109c05081e51382168441383f70d46042406a877a8213141c0f583b702ca04340fc905308aa04740e784990212469a050c1650a3a07fc01b806304ae04d43bd8123041204740508204826b07fc11c80d589f23dc4102406381aa07b4031820902ca04d40f5851d040a07140ff81fd047247420e2c51d021a07e4919820f20161f6c70b800d03ca449412d41358846444c068840b084616d41a2849681ab10240318423021a03541e2843b041e04d427481ea826b08142048423087639ac2fb857d081207941ec841d024e1a6c2a491ce81ab03448e3406380c6108c8a1816500762b8c2ad813503fe083c0f68b5d038a07dc417819b040603520e2c26d011e40fc0f284af2376033c0ff871d03da40fc0f28423228605942ad820f083a415406ac0d503d505ae39481c50409002e204840d03da002c0a781c6801710240058505037d002e204840b05c60d7c1ac840906460ae420681ed08160b8c21c83f707e60d3c0d580d1005a421c22986f30df20f9c25584a50efe385c138818509a605ac22a8499094211ac23d817d00aa0f4c2a4865f037e0dac00581bc86d70fe41f98370869f0d3c0df435f8d0606fa1acc10f081210340f6840b05c606fc1a785050356351c1ca81c6869f033c7b281a8868f0d1c5c442c5858a4962000c0010f310d2e0008824818b000406243498002187a0edc00103b50d0e0008488867f0004559433b80022b1a19cc00115850cde0008ac486630004564432380022ae218fc00115690c5e0008abe8627000464c430380022efa17fc0011781059e000816685ef000466842e380023322169c00119650b460008bb6857b000455642b980022ada155c00119a50a760008cc0851f0004647427180023242136c001183d09ae0008c8c84d300045d942658002322a130c0011925096e0008c2484af0004614425180022aea127c001157909260008c9a848700045dc42418002292a117c001193d08760008c9c842f00045da420f800230ba104c001173908160008c3083ff000461141f980022a0a0f7c001192907b60008c2683d7000461641e5800230aa0f0c00119b1077e0008cb483a7000467041cb800232ea0e3c001197106fe0008ccc837b000466541ab80022eea0d4c001195906860008cce832f0004658418980022ef20c2c001198d060e0008cd68303000466d417f800232ba0bec001198905de0008cd482e3000466e4165800230820b0c001194d057e0008ca882b70004650415780022f0a0a2c001194505060008ab0827f0004524413980022b4a099c001159904b60008ac0824b000456a411980022aba086c0011501040e0008ad08203000456740f580022b2a077c539022d03b600f8fbe81d314044b240cb88fe3db2054c5c707321a6c2818858812708fc04940a58002337a046c0c908850216204843e809f031c2214043881a379201fca01100227fa01cc4231635)) (q (ReplayFast.packedGroup 6 0x10e08182fb01ea0c5c00d86170d5a1a6c2fd84ff146d006e17d86170d5a006c18b80f502061a6c02d871d0571006e27e82fb0c2e1ab4214871d0142006c5b084a5014621840218aa281471c7417d86170d5a028400d8b6101b62e6425284fd015203340518b90819b19ec5b0840b019a033c0018aa2819f036c1d4808b029642d437d86f30e96407c2eb86af160245ec00840cd883a10a42e5911301862a8c045814b216a1bf414a40a98cf606bc06d83a9085213f40548b91081603348898f2f018629f4551808b029642d437d86f30e96407c35785cd160202ac00840cd8a46283a054c4a501b6028e1888010803710a427e82fb05e2028c00d80b101b604ac34d80c914ba12948658a8f0742052c0168453120a1b2449440a389fa0bec178829107320e940948b5f094a028c9078a7700622d4c54f88531691028e30b84911eee0cf2050c71d05f6185c356861905fa2d645bf8b8501b606bc2fd8399014227cc24284911eda27e4418856516ce0f2450440a18e3a2d640d78b8501b62dfc2fd839909fa0bec30b86ad08aa483c53488ff13d6030c1ef83b9152a2d9c5018d471eda480403b848b0ad218e202dc0db035e0e6402d409d8ee225b400a809d090a123410a409d8ab6185c17d842308760fe48ca409b83ba0b3204bc3df02fd01fe21484250a0a0602031c429084a14142808180808b00040078182807f105c20e8d66805f0e1c07d4023870e02f2001c001018610a4209843e8003000400189b71d4e004c0cb8391029a1e6c0c4871d030a21146ef8ed3034205141d183df046a3c1a010cea7035100060018001136e078200bc71d0379000e0018a2d0685000e26a800108260ba40668253251628b42e181790006077c14e81db02c2056404e4003884e23441a289bc8003008451680010006005c0fe85230045005e129840d059e0064051813d005e16342e085c3000200c42e38265095626dc00b814502b614041ef82e48047094c20682cf003200bc2c685c10a5618dc2e181ad034e066c0118513007e000401880030b8e0bac02281bb136e005c0ad805f87be017a022c73b0e6e1dec3a483bf054a115412f80f3037201fc1c18982807f094c125800304a6171c03181a7034600fc58c8045002208d40af40458b1a10342fd87ed086e14ac1a285c0807f000c12980630346025c11a83910746057c3438045084a10dc01f40978022000c12985fb008a109421b80a9002501160dc84070cee16342068fb50a5500060018253231a210c03181a300021034129918d0006210c0208dd104860e440518097037201146e3809b080e23d44da85d31361026e2128af3086e06241c18501135d025e129918d0006210c03181a704860e44134813f0482171c18e8b1912ee056449a818880c71034167404587462672017c253231a00bc02281aa805f1c742c68253081a0104051813d1086000c0e3839106aa16dc2e082cf045e144c33d819b005e07f411a81bb0e721cdc3b4874906c21884152400380c6000c124406384a6463416880450352018c0bf83df081a4634168802f012e10940cb858d0a02129445340978b1a16dc2948535057a02c420684071d7e128c7e984fd04d6050c17240638b1a094c2db85290a6a10342e085c7057a02c4211892506ce005a02dc5fb141d003e2be800f00b617e411c8063005e07f415a80a1043e026c8e887d50fb21f6c3ef87930dda1cdc70b874d1b0e00140dd82ad001206741cb838d00f2063c088809705be1d3c09c87588143144c28e8dc3038d018e031800f00b608e42fc840d0afa090c73b8e6b0311026e0fe802f047217e4834821e812f134c26691a307ce1d3c323875880b73a9c02d81970b32141c070405b9d4e003c2be871d0352057434591251cea025a007c09b0142095404d805b00c60af4007405b80b6026c050cea70491026e206857d0bf2026c10e823d1cee39ac0a2409b81360a442cc8b3a813708f40a682d880f738a410b400f8b8e003a01fc15f0b8e0514281869b007d018e38e8d3102a2018c1d4807b218e463411990a10136065c0d0801304c21064824409b80f6428420e84a50a02026c188817f04d6023c1b6409b80c60ea42be828f011e0184008406380f634c4850815100c501ee2e3822880c705f40e3827103520eac20c920280bf01543c5402980f60824031820f014207ac02f809b03fe0814282802907de0c4412d4029814207ac031820f0afa00a412b83ab0832034c067826c81a701ec104805f013607fc0148257014207ac031820f0afa096c8cf928503ca13e4090815502d501ee014825700c6083c05081eb00f60794069836d04b5034e38e81ed0052095c1ef80a103d608143498683114101ee02f807b0a0e00a412b8063041e02840f583df0062034c3c0877501aa081c44b85050409034e069826d096a1094283802904ae018c10780a103d60f7c575846b040a22d46b940d58a0e02841dd84bf097a039a069c02904ae018c10780a103d610641d5857d011e033e03082048053017c014807b8a7e07b2014c063041e00a423d81e5083a11ac1d480a103d615f402f810d03f201ec2808fbd01ee09b2014c02908460f542a480cf03ca04340fc800c819f02840f582050d06018c10785f7075215f4252841d0d36176c3f1875f0d262282014c42301a60f542a480a103d6) (q (ReplayFast.packedGroup 6 0x28402c89b7031200dc2058501011a052c07441279f320162090c91500b103e620e805681a70e8c47d40a38746054c4b5409d8a0a052c49c84ce80b326dc012809d175600a402c8bb1081610a463284fd014608b45d2814d09821ec439587fb23ae05545cf84b9121e088c3ff40a380b200945d8839917562ebc35283a30251027603d89b700b2027427e80f9136e009c05880a10b1a102c069839f0cf616ec29a852902423f4c05140f9884e10a421b82ff01f2055c2fd839923e5048686486f90e4e048443191d70021048660b86870025034e86486f91c2e052c5a888610312128c067c429073d02c60a58027201e3fec231802b08aa103c334908480f70c2c17c8305061218443268bdd124614e41104059804a2e8c38e80a1136e2fb403d89b717da016420582d1085216341cf8049004a2e8c0ae83150346215c5eb40598e3a02844db8bed08160b44214858d073e02c452c8025174612e425b80cf0a620162067c9b717da0b440128ba30e3a02840588a59022e016602c8bd680f708cc40f815c80b30574410881e804b2d4c01282d10b3a034a012c02502ae0e6400083030d060a4412183a30d2608f402c40258186000c0678e2900f610345f0829117b2009413a8be30afa17e473b90f117bd01ee03d80cf82422d4c067412196a6103412181210142147471380a302ae12ac2fe85050cb504860e080d28237134c0d885ae822b002c503410d8d06074a084c035005a0282081c15724be090a080c03107be2bac1e88ded07760ef40f18f4481f3055c0c4869b05fd03de00084c681df0a242c989b90f7d014e0c08b87170a014c9138c1680a703e464180ef1b6e03dc6d6871d1b420f7c02980491cb208fc7d286fb0dee314c8718d531a8a1dac37681f708aa144c1ad810f13460b6c0088db7047e1a2c0a7869306ca0d8c1c582a30666278207cc0ef1b6e06040618ea7020a0122077c18108522cdc38e8da1170a2e1c0c09227182e03dc6d68c8301f201247d280ef1a8903e620582c3030103de0c080690ee203dc07c8d4481ef36e40c083dd182e03dc0618c83210e1bec27c80c9009208dc0808db7043e33fc2898ce71b41040607b81810186320c205858d0592128c080810308ca3682081c40b162e16ec27e867b10c1040607b8181019201240618c8305920f7460b81fd046e421c37b87770df61cec0168b87170a144c58482dd021e3db429b84791b420efc2978e4f0972054a07ccdb903020f7460b80f70186320c84386fb170e2e1407784f9030203240248db7250a2cea07bc18101ee3d4402440f7966604146db40d581aa1c740df40d58a0e060425280010052052c27e80490116102c2cc8101027200d486488610de61bdc37c867b0eee385c266845501ee05dc06a91bf03a615ec2dd8513024607140ab40f789fa0004014850703021294430867b081603dc0ab914516ba15a452d40f7800201c446140e9894a039e29d85b481ab052c252845908ae0ea40458861216a1bec37986f90e961dac8df82590e4e160c30086e70dca1c54404827d0d1a06640ca91d7047603e40b1833505160d7418d890d03fa0452069c0cf001e0bfa067c0010605028e13480a316a62e7a051c71d014209a421480a3178e03248898bd100a616845ea8bcf21020b845e940a38e3a02840a590b50df2385c5ea8f6517a226dc5e78635179102860d580a117ea030c5d3814901922fa411d80a31806013c3438c0881432fd4050840d08162e9c60280a301d2300a050c0a1180e09d40d540a3981206ac0508c07019a028460380a3180a2fa47b289bb174d033606482e081531efc25a84ed0cad028e0508c070356100c116865709da1efa050c0a1174e2d4c0d540a181462fa405085fb181102860548c050816028c5f48bf50476053c04881ab0852297c52e83910a4e21ec8c0825f0df638c43b5858d17b6033460185f3014210bc1ab867b02a6393c87a8974819b028c5f48bf50476460437c8e170cd502a605181d917d1028e0d580c91ea2300420c83ab0356171c06480a9014603045e5808f18122564602857d00c10306789903706f5028e0d58429019202a47ab80a2815306ac06484291bf206ac06080a9180a022c0d5806918020eac6018c09094a47ec3d3922a8153007c7a681aa8147141c5e580a3174e300c20e81591812015c3da8eab0c6a2fd2051c5071806028c7538be881472f2c27e8c0902b210742fd869b00ae1ee43d9918317e90286205835703d102762058c6508860004068408d80020822011c6a702ea008a02dc4290d0210e4352404fa30238645a840439e3e4322013c01b1cd6102c021801b089e185c30585a1009e02c4347805b22d60234934813f057209440818683004d023602d840b05ae0b547df833680b7006c22785a1009e0fdc02184250c2e0bec3538ae7081a03441fc91c8809f0a4406480db0571010e00d8507084a04ac863804f1d7e00a419b8f650205006e00d84270086027402d8029167201041da405b80861c7415c8035062e1294280810310a60502021d2690037006c021871d0162036c04682b88087006c17d86170d5a010c2148edb1d7e10ec1fc840900b602845bc926104be04c45c840a18bf2028454a8501146e1a6c55140a181423d945b040a1847e0ea414386f3011647ec7b28b8480b72a7c5c58f651731) (ReplayFast.packedGroup 6 0x46fc0fe8279000a0d4c0e3409387fe018c205802d0126170433d87950995024e119814b222101fe0318029004a14dc7fd845500fe18547c9867b04660894265407f9ff614dc2058ebf087e124406885790ade0aec3288f7480c713f40318ebe80af012c0228029002e009402b8093083201fc096802d210a1bcc37b877f0dda1ddc0588185243a0abc79f812280ff13f403f8ebe812726dc0254057936e068458b84fd166600940228029005a062c068404b80ae0b4c0228017004a024c0c1841d094a0cec19c8029005a022c842814b0a021bcc37c86fd08a61e443938e1717121154313804b05ee025417183a9052a115c12c85830f861e7c04c87eb08e604440c940998306107426c869b01490256211841d1e42029400a869b10760f5a025c39b0095024e02b82d3004a01140148093089e0b8a049c331066e0e6c00682f680b310743894057808a0a44068809f05220294349868707260e8c4814045808a005c00780f7001e000475382d3014a0e6404f8687134d01160008017001e0114025c71d05c5011600b8001001e3a9c169809f027a05440f7802b0a9a0112015c3a90722140420e91d70e4a1ca43918eab0e3211d43a5879116a2086c8f5834d0bae172c1544017802e00a40008171081a00ac0ed8ea703be0a7402581470f621cac8eb8e6b03c1012e28281d280570a7400b80291d4e077c1c8814d002e00a40008ea703be0a7414881710d16269a00bc0170056077c012804b00ae05c40f0802d07360aac58b84fd03a61294429829c80af078401684a50a02052c0868452809700ac0ef8025026603d438e81bd07360034155402b853a015c0f0802b0095015e1488091084a034402b911302e1015e14880d10209012e148809101a20e4402581e10a0e034a025c71d037a20a40e94037894a214a015c50303a50096015802501c600a2019c0df017202f48d4801500ca0b541bf90630ea900ae02c802b00ae00cc01b802500962eb45d58ba3174a15f43d485f91ced012e015808b013200d402580950752015c01986fb0de613e48fd8bed250a004a025c057006600dc5f78c13013e20a460d402b80ae00cc01b802500562eb45f78c13013e12940468c1a8057012c02b8033006e009404980a10812042460a8bfd175e12941e1802b02050426204828914a23ab40838f05002a0f0a049c09300ae00cc0128c1517fa2ebc29e8bf0813300cc01b887f0eae2fba025c0590096048422a8057006e009404c8c19182a2ebc11f886e813300dc0128109175a052c012803702122eb4090887f00ae00dc0848c13094a00945d6803508aa026437c8e1712f61332084c12708aa048402b802502122eac25288f71749042609381210bf2115402b803502123a440094127804a052c0a68ba48243012c22a8057006600dc0128bed17462fbc5f8871d0142052c084c4a5083a15f404583a9006a0a548fd92530dfa1dcc04c85a7077d012e025809301c7055c01b830300663d9416840938512015c0198037004a1efc71f8eac809711540198037004a00a407180a11762024c289804b1baa0a240fa40e380ae009401b8bad00521154071851d01de2e82071c0251762024e01280331746015c5d58037175a1ea44a340578126009402b850700662ec4282885e80af009401980931746015c2fe8bb0819b05cc8d340938066015c3ab80570066024c1688f6502ad024e02b80331cd610240508109012601240a586830a0a026437d86f909f2385c915903d07da16bc1dc85070b9d024e735805701263d941fc84090142052c28385a101c61a842838a7d084a437c146805718d63e840668be517e6115414482830bde157480040cd841614b42b889c92002159c0c3409380ae052c7b28c1d2542024a062c13b003a2e5a02cc71d0141015e01b80570a0a306a02bc507006e015c60c803317de306c2fd885e80af1684019803717de00945d68a7314e20c0c212814b1836015c282844f0a0e39ac05083f707f21a8c86480e30df21a843938e1724361fec0878155234e13cc23b80590cbe18ea02cc4a108aa3e2c2698513109627243c7857880af00dc0198c1b0a0a141c42f4033806e00cc18180c900ae16846094057806e00cc1818273006e00cc0128bad060603240a580591832306c214843f07f210745318109254602f400f815500ae1ed437a91b30131016601b8033094a00945d6830314c6042421480c914e629c413f9155123e02f46068233029614040aa841701321bcc21f879107f22d92019c0330192016401b8025018a2eac5d88683019a2ebc34d85f70886016c3498a40819b033401940c5824200cc16183f90192016417082731c5e307460a80c510ae2ff2090c0330192298c05082c307f2042404583a9085201642be814b04e637e400f822b04664a8404c8e6f0de617dc8fd805281d3052c526403380b206240128029048603a410b8033094a040e0a78501121103a601280290486091c29f81090292232437d84f902060d2202cc05901d20bfc0ab802500520484123824282431a0c0128029029617dc2be82c51cde11540158f21021103a606485a080c3023c0304059819a01642e38025005239ac20480a10d0614140a58349042e091428e8efe80b303340ab403780b22d3401b409d8b16033a01bc0370242085a046c6870476027201bc121024e))))) (q (q (q (ReplayFast.packedGroup 6 0x340228e3707360612006c007001600040148025005a009c84286f70eee109c2c390df0036102c007871d0cf61a1c2dd85130129002e0008029004a00b400780210d06002c068804b088613f400680e9032d0036007800100423d94014400b801e1a0c0038427000200a4012802d0e3a003403c800b0a0a141c22984a5030900360078683000e00040148025005a009c1cd80450a0e158c006814b216a141437d86f908a613e470b83ed215e046c122815a808b00040148025005a001c00780270422024c0d04021800e009400080290e3a009c17180210736084417b4021800200a438e82e300fe003e0108045001e102c05240459ed60004014804900ae057c11b804480af0004014871d037e00d401080a500c6052c4db8053094a114c33d8539015e185406a4045800200a438e81bf006a0084052806302963dac02489b700a61294229867b068e115486486f90e4e1bec3b5840b024a047401d8027002216fc52d91d7226214a429a8073062605542a9853280430004014871d00423dac08e81bf009208fc02280518b321a4c950825d074616fc4d940458092432437d876b047e052c10c805105b6004495085bf06c9008600783f9004a166400080290e3a06fc010817707360f7c02a8049047e39646a986f30dee314c87185130efe1bb40fb845506b615cc0878549055e0f4420b846b00ae1262010c007084e437c38e802700da45ac108855b00d617ac240809b0d522ca4177400f800e009400080290e3a009c6ee81bf01a20e6c108817680031c740008ea7004206fc052800f03a61314012866302ee0f7c34983a30b7e4a844f74021808a1c7404c80a1012e008204ccea7074600043498183013e03dc87c8687134e054404c81ee812f3a9c1d180010d261a0c00780a103be13142df80250cc6025c4f740a18bfa1a0c75383a300021a4c4d6409982f205644bf40938296363a00bc71d002d01fe169869310fe027c4d286870726060c28383a31ded01e67538075829600a2039c513036a042c05340518076154c8048513014d012e4e08006808b141c212840d1dba209c003401ba162109c000858722260adc21188c2802f06fc7b282e280130a5c4c840078012001c0288049009601440c0815f000e00940228029005a421437c8e170df613e40a5801b002e14fc10981bf01b60e6c5ee80730d16116c28981b10af21344255865f02ee32941894073808a00a4012839b000e036c18f800d0395014600b801b004a0114014802d0bee3a44039908502961bec37c84f91c2e402c81e875708aa144c0d88051223e08ba039c017003617dc341857d004a01146aa80288013005c00d80450052234c0228029000e012c012800901b6014c0248125073600340bb400980960022005c443001610ea004c00900af141c0c04009830204542214007802e006c2be804500520094016808b1cb208fc2fc8e791cf61bec37986f70d1219fc34184f90e961cec37685ab016e001c67f8d8722e607f428b82a704ce04e402b81b700123a1403c831900fe024c3ac87c30f0e129c5fc83e080af00b4187807f0dc1001e00d80170bf20114014823f0afa009472c86fb09f216ac0168e7b0d0639e419f80070a2a057c01485f90afa39e4028c53f038d001e01280450052006c02580170bf200b411f857d1cf6396437b86fd0df21c9c37d84f90b561d2c05b8e790de60464050808b094e2fe402b82ad04020aa413387770d1200b4045814b000e014406c844901ae1cb439787bb0e4214940b391750775014625383ad0dba067c38687310f920444292819108ae03fc2254007894e001c02880731b12351c261844a80af0114014801b004a396437980170afa028404584a717f2012c11f85f91cf21bec08c874b016e13e42d586f70dda00b473d86890dfa052c1c6839700ae0a5c04c87bb0e1601fc03a8007094e3624058844a80eb129c1d6802d011601e436c818f0892443a02bc3ad047e17e472c86fb0e9602dc2be84f90b561f9c0168e7b0d121bcc04582a701a61f04292845707d601d407380570f9a1f4c38580e30ec5039e1d6881110261c2c39780e381ae1b62069c7cb101a015a05bc26303f60a9a058c4570a49028600b8045009600a4012801b047e15f42fc8e791cb21bec379811909f216ac37c87270dee1bb43f3874b005a39ec33f86890dce1db43b087c30f82204c3e7805704ce098c3fc802d0116052c04c82ad0a4a08041d4872d0222014407e819081330a5c049c3970e5a01fe088917080af17e42be82ed05520a9c20c85dc8097009400b80450052006c8438029009600a438e81bf0df2385c0a585d4809710742be808b23960a5200dc0570096009402280290816018c00d843f0126034200dc0450096015c2528063081600a4012802d00fe006a049c4a5005a01fe0a580e68037009400b80450052012c02b84a509aa006c03f80931f2614e41a5840b07fe024c2e0867b1f26144c2118063094a00b474b86f70df21ddc70b84cf029e02560e381230395024e25280930846018c1198e970df2385c04a86150cf6026204ac6f91c2e1bdc3bb86fb0e761d2c37e86f3094a144c29c80950133052c267409584661074016808b0c4e02541d480b702460a5422b8259049e056c0bf85830c0207f413c8b090dca428c00240958466022c0be822f0352) (ReplayFast.packedGroup 6 0x1de470b89b700ea029a028c09d01260574050805500420f7c018805100fa023c4db80a6811f07dc01083df082e01d43d3877f0bc9014604e86eb1d560144053815d012601d6260804880a31bac755809d00ea036c4db8051021501d6283889f01c101861a8869f0171008638e80e9018e03a4010806102aa02d4071808f028612ac06080e708322fe4084840b00ea139c067857b1cfd01d601080e900c202d4071808f095603040738bf90212102c03a812a818303a403a85070d2e0382030c075013202e406b80e90a0e0eac03a809901ce10648898109009203042be806101c503a607a804901d603a407f840d00ea00843c880f91bba039a075c0e901fe103403a81591c4e038a074c0eb01d20092075c11302aa00843c8804901f204b407340e98296421c37c8e1701d203f408440e980ea063a063c141018d01d603a81930afa171c04e80ff0186009484386f91c2e1bec3d984f90296022c010877f01d203ac0cb80c717f2015420c91bf0952129c25580f50a0e038c0ab816b08d61a641e9854b009200d481b8505207a1a0c2fb900b13c61b5431583690669065e03a809d01fe030c01290870df2385c0a5814101fa03d20c9c0e703260494063419381ce01d404e80ff0186009484386f91c2e00843bf809900aa064c07a8507104e01241fc922b20fa0f9c071815708d60f4c2a480d70bdd064e0a580fd8baa012203ac1090326039c03a89b701e901d602485050816027407f80c3004a421c37c8e170296022c010879101fa009c252841d0d3601d45c48b5109b2038c22a867b08d6003c0a280e5018e46fc2bd81e8832704240248505013a03fc0618025005a0634251885302b900863798021013a030c07f90870049008602481930f4e063c084907d01c6008407a912502b9064e379812d004a421c49080fe8323102c2c680ce831f0264889412d81ae04b2098c1310049014683e80488067054c02386448017002c02840018066000202dc05b0001030606080008047008c000407b801601ea051c00b0145033e0678000819b033400040ed81da00020c5cb53000106260058e82815302a400040ef81de00020c3d169000100fe005803e822f045c00040e1801603820c2c00b0f39060e00588ac8303002c457417f844e00020bec28d000105e6342800082ef002c41f4175906a00020b9c00b0ead05c675a800082df002c2df416d801617a20b5c37b000105a6723800082cf3c140004165801623820b1c379000105865a1800082bb002c0ae4049801601220afccbf0001056e632800082af3f040004151a40200020a4d2790001051e8468000828b3db40004141a076000209fce69000104e67968000826b37a40004133972e0002098c751000104b67588000825743140004127a14e0002092d12f0001048640580008237002c75641198f7e000208ac7ff0001044e76b8000817702ec00040bf817e0002032c0650001043621a80008217002c62d410980163572081c00b1ac903fe0058c5481fb002c58940f7801635b207ac00b1ab503ae0058b0c81d3002c58840e78016357a071c00b19d1036e0058c3481b30a0400040d78512000206ac00b0745034e00583a481a3002c12e40cb850a0002064c00b1ac5031e0058d58818b002c11040c3818e000202ec05d000102f60058c44817302f400040b78172000205ac16f000102ce0ba8000816305cc00040af81660002056c0b50001029e0058c58814b002c62e40a18016315a04ec0c30001026e2198000813310a4000406980d2000204bcf090001025600583a30a462512003c00b000d019e000806703ce1112049c00b029a0572042c001108e00bc05e407f9df2000203cc00b253901d620e869b0a0647aa039c05323f636ca035c0cb0001002e00080c90852168421f83f900020324214800b04e637e405e801f00ca0e04118405781d60002025c88d0001011675b8000806b000425a816f206e031471940298cfa00a451386b7144500a635886c11449006e42686cd00361b2c3618a0a80371b3450686d11479005e0168346801b194c369400b800203247a88001019210a400b800b001a0b8400080c90036009c214827700520be4301860f0c9a2f740e8892280530c3410688b08043000428380c0803700042148084802f000403281690171003e000840b09720272006c001019210a413d816d0179002e48a8000800f34840564001801e0004014800b0d06001c7b5800d0e3a01fc171400d801619ec2058a5b0816002c33d8add136e003c0058687002608cc29c85350a52102c007800b0d0e001c7b5800100521c7401384a5001a11540e3831f02ba218c089828f084e3f4c1fa400d801e1414000910f0051002e00080290296003400580071ed6003c0008029002e006c283807f01c200040148f65001d006e0038f6b001e000401481831eca065a00bc0010052002c01a8d8f001d00360058001005200344408017136e0034031800f000200a471b907704c1005e00589b7001a018c00780010052037c00b90b50df61be43b587271c2e38dc2678013094608ec4204017801626dc0038f6b001e0004014819702ba26947c2834a801b000403a400b800e3dac007800100521c740d48017136e0614252808d038d001e007800100521c740128007005a002c4db8ddf01a2052c84286f91c2e)) (q (ReplayFast.packedGroup 6 0x1ddc00b802d08ae3e9401b8122804b052c08f4023800202b42758439108d007e0128001004e00ec00f832b24ce49940c28b0b06ee1ccc27a8ec9076200fa00fc0410046059c00f807f00ca035c2c980010076027401380990c9a03240be856702d20c940758164808300940069037004600ec013815b07ee0fe406680c1017a11dc326865f0cb20c3404b8ef1003e04ca01fc487091e126a011c03b0282009400080af016600fc38e8099001a008c353903707f2102c3098e81017a026a01fc03b0162000405780270b26197c06d403b8002027404c803b023202dc71f840b01b900ee01d9265004a1aac006403d816e1a9201dc0cb004a000404e80d902b60fe401d8e3f031100ee06a800d801a03a2012c0010872026428380d301aa000406180990a0e125424586a50049003635d800c804b05140148025007600f435a84e1144100f64a18a1f00ee265a01dc6c905461af44cd40258002030c012803b10aa1ac405d403b93de1ac44f8402593d624ec03b898a804703ec03786a6803302144e189b50d922712000c0010032000c06a816f0562240a00cc03b00a2009401d82330002026401e803f0032008c0f980930106075201fc03d004a00ec11980010132068c01181d7010607ca01ec03b0466000401380990c9a038c0d18023007a01ac05082a10b71009601d8233007e00940d180230002009c30d864d007a0184035403f804a00ec11981a300460102012c099008e020c04c8163007608cc0d19262804703bc011903722b500060128399007608cc01f817100ce035434985950322000409788da80cf00ec119803f02e20252020c56d0c35000609e80990b2a064400781071eee0f3c000403f807608cc01f8041014901460c78006807f063c003803a804b01ac01240238132008a01dc18b010e00ec24a84428077026404380e300761684028803f018e110c205849100ce03cc02380d080cf0094035803f0d26018403380c48077168404c803a810f026404385a10075021e06a861a80c3018404340e38656024a050c0611205021e2dc88e50546240a030c5b90d921ac4482403b80c238fc076402581c600ec01240858d32270c35886bd136500fe04288f3007e239c35e88ec807f02640498083007d021604c80870047008c042408791da102c04388e70d9e1b2447783e511e1021e04c80a1012600fe19488d711c623a403b808680470264011803f025503be03f801f027d03b6076813e81d715ac2b390f281d303a400686cb0d7e2902074c00d141e1acc50640e78aae0542069c0b70231026e2b2809b0a8e15ca05bc8471c7e0452049c16301a5020e0b18092810316348dc817f046101761ef816c807b026402e80c3010600f404080b6818b0c840e48070801322fc062800913d5031614c829b131102ee49e80771319029e053923d02be04e40bd80c8816b02d409b40838132017406180ba8103020c196802480e301c4062402581020092041c0830049021e043802481c70474012403b80760092061c0c3004900f601e802480bb017401240e19f4a040201bc14b006d028e61b80a281b7043415f409b9e6a09ba005c0db0015013e0a5804e80a3037c028402380461a9201fc09b007d0086160802081bb035c08d4035806a2002066c09b0199036e0b9818281b3026475f40c9821a17ba063c099087d020602e80808107017404140c1813613ca037c09b00dd02f606c82c68173035c77440a7821a437a01cc03916ed029604e8dd081430df4049c32701a501d6035809d005201a403a8771014a421c37c8e17028203dc024863502b901d601480991d7e05142718029028a018c04c8ebf08160114025848b02ba171c04c86a5009201ac04e8021006205341ca80d500ea0ecc3fe8e4313ee25a434d81530066029c06f8177210e214c37d86f909461dac393884080eb0cf4024406b8052058403a806b000e0344349818111e101d6599802880d7110c0148027024e01a406c8121028a02640a48f69008a1c3c0354051803a03740ba4029831600a2011c06f004500fe27284eb07f602e2014c075007e00840508051014e0f7c01480992226012408580bd0126175205ec0210f561ddc70980ef017901d601f80210142014405383df00520264052804900c24532028c0290b4100fe01f802901320144889810280a3421c37c8e170b3201d2014c051005200fc84386f91c2e01d6081815d224a01d4064403f8042421c37b86ed06b604441ef814b1fce0fac02a829f009200fc0ae4037a10e1be470b86f30116142c8df4029805200840fb8051210e1bdc376921d009200c428289b7006e057203dc5790b7619642458057880a3ec47e5403f8296421c37c8e170bea1bcc3bf805507be18d43f882af079a1424325402980920144010803101323afc27e815d005206342518852805300840188051009226dc04c8ebf09fa057401b83df00e201ec02d8029092a124432f803f0ae6144c29c8f7d12a63f9a01bc037019100fe32c80991d7e122c248802107be01c403d89b70816014401385490ace2bdc11982870de61dfc88d914b007e03da014c099004e15dc137857900520c1c17a830103e2156429a84411fa6015a028c09d014200841ef815d00a2042c34580d5011f05bc34989ee80eb141c0704051813a024c0ae80a1004200c402885130246) (ReplayFast.packedGroup 5 0x46d340518002310a024c0010e3a341a023c0011a1d010e0b782a8808305bc152403f82de0ab201ec00118f900ee0008d3e8073000401c40378002314201ac0011a9500ce38e80011a6d00960008c8880471c740008c7480430004552401d82de01dc0318d468027008c0008021078e00a400e8013171e2e4c01680528047004c01083c7005200741ef80550a0e43240a586f30dee0fac3bf86ed0eee11541ad808901c100860008db1024a00046dd80010282014c04f8013029605142358013003a007e000816f094a10741d4808b0a02421c02c86f30f22407c26c80490bae21ea00ec0010e3a3692009c0130e3a000404e8da502c201746d840138002321a008c00100a500260008048800f0044000c0090122001c34980010132030c20580d50766390c00f8075003a1bec3b580210026053c11d91370666009404681550946033c85c83408043007437c8e170012001c33d9220803f001c4db8692803b002400090870185002600e80070d26018c004401d800e0264349840b031a02a40694009800202740b780070012200401a8507014500260b780d5003a00244f4401d8002001c34980c300ea001c04c869308160ecc7bb87fd000202740b780d50e3a007c50189f307720074639401f800e0264349840b07661a443188f770ffa000404e816f01aa1c742fd8c7313ee1adc4fa40098002141c00f800701321a4c20583b30d2218c4061816f01aa27ac4f686b713e201d484d919d006e002200fc00701321a4c20583b30d22180c3fe8027022d0036013800c803b000404e871d073226dc0948c6e8037010c90e400d81ce3e1c0a2400781aa0004006809d000e054c61b84390035001e0068001013a054c61b8007003705bc4b589710d8e25ba003c5070002003404e8c3702a61c7404c801f0036001c010803d067a15b4248801982de25a2003c007013200f4000800d013a054c00f833d0032124424a81c901e1006e3578006801b00040068439001a006c01180328037006c0068007003a00ce19e8659001a006c19e84910916039400f856b0ada19340038027013221b420281a51fa500be01981c31139007601380991c7e016c07d802f0b6605e4179840507fa007400a85550c86029a003c0010186026400f800701f600de18082f300e1001e000809d003e0cf42b6816514b6001c00c401b8a0e003601b83f9001a05ac00f8001013a02d400d90370ad6035c0644037801a05ac000809d039a02d2006c00d003e006c0138e3f0c9e0cbc2b5815b07ee0fe401b8139235d00de18081e701921aaa00fc0d5003e006c28380d5000210e400f833d013200f2016d0870dee))) (q (q (ReplayFast.packedGroup 4 0x102c00380d5029a00ac00c8051001e00bc006803700e2296c11a82e70cf643ec26780810f5e097c3a580408037005c0098003000a26dc008802100620024205805507be105c02f807d0a261bac37786e90eea1d2c3bf8f61055e0f3422a854908d615bc32c802700ee033c11983fd008200fc2e88024802f004c001800501b20084004840b03ee07f401b853909ba124424a8073134601d47214005800a00c400989b70022105c864801b0de61bdc0fb877f0eee0abc1498122802b07f411b91791c3a0102002c03900620024009840b21921bec37b86f90e961cec37687271c2e007c03189b7029601fc0358011021e05540ac80172442011c22a867b01be007401a804104be019400a804d01e601f400382db0772020c0028333007604ec29c873c806b00241198237222a00ea00ec14b0026036420581f7003a464c039401f8026102c46a814b21921be43938141002214040358155026a097c37d874b000e04940a581410022051423580090156007c01a40038006004a013c02700ad01ce013807a800300040394079800201e2042c0271c9d020e0b7878c80ff05bc6a34077804e2bda03ac099076501be0b7836080d705bc0ca406780022e6a032c099017d01860b7888e80bb05bc4b8405b80021c746cd405980021c745b140538e3a) (ReplayFast.packedGroup 3 0x1d2c021825f026a05540358501002100360018599024a062c03c400580061664092818b00f2050400880032542013a001c0030026102c002802300b2022c843814b0de61be43938e17001a016c4db8063002201ac91091bf02b219ec2bd8049019e16ec00784b70109003600180050046421c37c872702960164004801302820044280807f00d6043c0aa8159026a012412f800f01be00540198b3f0019001600480030026001401089b70022006c01e8145024a11e40128017010a003c0038051186e00aa00bc0130006001406c801b007a05142458579136e00440928025009601140368069002e129403180210012)) (q (ReplayFast.packedGroup 2 0x17403781530666051c05c80110002014c033802c8013000c2cc8187000a00f401183df01aa4a8404740058012000c00a800f0006001439286f51cb200340094005800a003e001823d000d00160018005001e004c00ac09d0209004e0a0812500060094008857d1cee001a007c141000a000c72c814b0df6) (q (ReplayFast.packedGroup 1 0x1c01b80231e9e00f2003c00500520054001400181aa001401480030012396437d876b09f21bcc11f808b0b32061c95080070d262df4030814f1afe) (ReplayFast.packedGroup 0 0x988003000a0244000800a800b000400280290006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30592 : (runProg 6 (evenMask 217) (s30592,get4 s30592 0) p30592).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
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
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [44, 4] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 61] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 42, 49] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [58] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [58] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 29] [58] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 63] [24] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [58] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6275 := (m.poolC false [12, 46] [58] 0 0 (by decide))
  have Z6283 := (m.poolC false [12, 53] [58] 0 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6397 := (m.poolC false [17, 63] [24] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [58] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 46] [58] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 46] [58] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6679 := (m.poolC false [46, 53] [58] 0 0 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6683 := (m.poolC false [46, 54] [58] 0 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6705 := (m.poolC false [53, 63] [24] 0 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6707 := (m.poolC false [53, 63] [58] 0 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6709 := (m.poolC false [54, 63] [24] 0 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6711 := (m.poolC false [54, 63] [58] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h38 h46 h74 h80 h85 h94 h104 h108 h110 h116 h120 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u116 (R u108 (R u104 Z1861 104) 108) 116)
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s30592 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3862,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1006,Z5737,Z1006,Z1006⟩,⟨(R u101 Z1898 101),Z6839,(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u57 Z2929 57)⟩,⟨⟨(R Z189 u100 100),Z4520,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u85 Z1186 85),Z6030,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2214,Z7029,Z2214,Z2214⟩,(R u46 Z3170 46)⟩,⟨⟨(R u91 Z544 91),(R Z4856 u8 8),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1387 91),(R Z6398 u128 128),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u46 (R u16 Z2439 16) 46),Z7357,(R u46 (R u16 Z2439 16) 46),(R u46 (R u16 Z2439 16) 46)⟩,Z3384⟩,⟨⟨(R u16 Z778 16),(R Z5270 u100 100),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u91 Z1591 91),Z6683,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u37 Z2708 37),(R Z7700 u94 94),(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4036 u8 8) u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1036,(R (R Z5785 u100 100) u120 120),Z1036,Z1036⟩,⟨(R u37 Z1974 37),Z6887,(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u57 Z2949 57)⟩,⟨⟨(R Z296 u69 69),(R Z4581 u100 100),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1216,Z6096,Z1216,Z1216⟩,⟨(R u108 (R Z2275 u100 100) 108),Z7086,(R u108 (R Z2275 u100 100) 108),(R u108 (R Z2275 u100 100) 108)⟩,Z3251⟩,⟨⟨(R u108 Z611 108),(R Z4892 u8 8),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u91 Z1422 91),Z6484,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2563 u52 52),Z7509,(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3463⟩,⟨⟨(R u65 Z859 65),Z5431,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),Z6717,(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨Z2764,(R Z7762 u128 128),Z2764,Z2764⟩,Z3721⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R Z4240 u120 120),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1112,(R Z5871 u120 120),Z1112,Z1112⟩,⟨(R (R u104 Z2061 104) u120 120),Z6930,(R (R u104 Z2061 104) u120 120),(R (R u104 Z2061 104) u120 120)⟩,(R u121 Z2982 121)⟩,⟨⟨Z382,Z4684,Z382,Z382⟩,⟨(R Z1250 u120 120),Z6152,(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R u46 Z2336 46),(R Z7126 u94 94),(R u46 Z2336 46),(R u46 Z2336 46)⟩,Z3275⟩,⟨⟨(R u16 Z674 16),Z5040,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1503,(R Z6522 u94 94),Z1503,Z1503⟩,⟨Z2584,Z7558,Z2584,Z2584⟩,Z3509⟩,⟨⟨Z909,(R Z5504 u120 120),Z909,Z909⟩,⟨(R Z1759 u100 100),Z6746,(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R Z2803 u120 120),Z3775⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4384 u100 100),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1154,Z5993,Z1154,Z1154⟩,⟨(R u74 Z2152 74),(R Z6982 u94 94),(R u74 Z2152 74),(R u74 Z2152 74)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R (R Z4774 u8 8) u100 100),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R Z1331 u10 10),Z6283,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨Z2407,(R Z7172 u128 128),Z2407,Z2407⟩,Z3331⟩,⟨⟨(R u16 Z733 16),Z5125,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨Z1524,(R Z6566 u128 128),Z1524,Z1524⟩,⟨Z2632,(R Z7651 u128 128),Z2632,Z2632⟩,Z3578⟩,⟨⟨(R u27 Z941 27),(R (R Z5668 u100 100) u120 120),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R (R Z1839 u40 40) u44 44) u52 52),Z6803,(R (R (R Z1839 u40 40) u44 44) u52 52),(R (R (R Z1839 u40 40) u44 44) u52 52)⟩,Z2830,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3873,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1018,(R Z5743 u120 120),Z1018,Z1018⟩,⟨(R u104 (R u101 Z1932 101) 104),(R Z6847 u128 128),(R u104 (R u101 Z1932 101) 104),(R u104 (R u101 Z1932 101) 104)⟩,(R u121 Z2933 121)⟩,⟨⟨(R Z193 u100 100),Z4536,(R Z193 u100 100),(R Z193 u100 100)⟩,⟨(R u85 Z1190 85),Z6054,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u108 Z2253 108),(R Z7036 u128 128),(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R u46 Z3175 46)⟩,⟨⟨(R u91 Z557 91),(R (R Z4862 u8 8) u100 100),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1391 91),(R Z6450 u94 94),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u57 Z2490 57),Z7365,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3390⟩,⟨⟨(R u16 Z784 16),(R Z5363 u100 100),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u91 Z1598 91),Z6701,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u101 Z2732 101),(R Z7724 u94 94),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3656⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4080,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5796,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u104 (R u101 Z1988 101) 104),Z6892,(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,(R u57 Z2953 57)⟩,⟨⟨(R Z322 u8 8),(R Z4608 u120 120),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R Z1225 u8 8),Z6114,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u46 (R u37 Z2284 37) 46),(R Z7094 u128 128),(R u46 (R u37 Z2284 37) 46),(R u46 (R u37 Z2284 37) 46)⟩,(R Z3260 u128 128)⟩,⟨⟨Z642,(R (R Z4900 u8 8) u120 120),Z642,Z642⟩,⟨(R u91 Z1426 91),(R Z6490 u128 128),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u116 Z2568 116),(R Z7513 u94 94),(R u116 Z2568 116),(R u116 Z2568 116)⟩,Z3473⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z5443,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6722,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R Z2774 u38 38),Z7788,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3743⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R Z4300 u120 120),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u85 Z1122 85),Z5958,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u57 Z2074 57),Z6949,(R u57 Z2074 57),(R u57 Z2074 57)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u104 Z389 104),Z4704,(R u104 Z389 104),(R u104 Z389 104)⟩,⟨Z1254,Z6160,Z1254,Z1254⟩,⟨(R u46 Z2348 46),Z7134,(R u46 Z2348 46),(R u46 Z2348 46)⟩,Z3279⟩,⟨⟨(R u16 Z685 16),Z5062,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1507,(R Z6526 u94 94),Z1507,Z1507⟩,⟨Z2594,(R Z7565 u128 128),Z2594,Z2594⟩,Z3547⟩,⟨⟨Z920,(R (R Z5547 u100 100) u120 120),Z920,Z920⟩,⟨Z1773,(R Z6768 u94 94),Z1773,Z1773⟩,Z2807,Z3783⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4420,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1158,Z6010,Z1158,Z1158⟩,⟨(R u74 Z2163 74),(R Z6990 u94 94),(R u74 Z2163 74),(R u74 Z2163 74)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u74 Z497 74),(R (R Z4803 u8 8) u100 100),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u74 Z1353 74),Z6354,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2414,Z7333,Z2414,Z2414⟩,Z3351⟩,⟨⟨Z761,Z5139,Z761,Z761⟩,⟨(R u27 Z1554 27),Z6583,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u116 Z2677 116),(R Z7659 u128 128),(R u116 Z2677 116),(R u116 Z2677 116)⟩,Z3602⟩,⟨⟨(R u91 Z971 91),(R Z5710 u100 100),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1880 37),Z6819,(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z2852,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3882,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1027,Z5750,Z1027,Z1027⟩,⟨(R u101 Z1938 101),(R Z6855 u128 128),(R u101 Z1938 101),(R u101 Z1938 101)⟩,(R u121 Z2938 121)⟩,⟨⟨Z247,Z4548,Z247,Z247⟩,⟨Z1201,Z6064,Z1201,Z1201⟩,⟨(R u108 Z2261 108),Z7058,(R u108 Z2261 108),(R u108 Z2261 108)⟩,(R (R (R Z3207 u94 94) u110 110) u128 128)⟩,⟨⟨(R u16 Z570 16),(R (R Z4867 u8 8) u100 100),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u27 Z1396 27),Z6455,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2537,Z7389,Z2537,Z2537⟩,Z3433⟩,⟨⟨(R u16 (R Z798 u8 8) 16),(R (R Z5378 u100 100) u120 120),(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R u16 Z1620 16),(R Z6706 u128 128),(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u101 Z2740 101),(R (R Z7731 u94 94) u128 128),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3666⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4124,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5841,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u101 Z1998 101),(R Z6900 u128 128),(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u121 Z2973 121)⟩,⟨⟨Z332,(R Z4636 u120 120),Z332,Z332⟩,⟨Z1229,(R Z6126 u94 94),Z1229,Z1229⟩,⟨(R u101 Z2313 101),Z7113,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3266⟩,⟨⟨Z660,Z4904,Z660,Z660⟩,⟨Z1446,(R Z6496 u94 94),Z1446,Z1446⟩,⟨Z2574,(R (R Z7521 u94 94) u128 128),Z2574,Z2574⟩,Z3486⟩,⟨⟨Z896,(R Z5460 u120 120),Z896,Z896⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z6730 u128 128),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2779 u38 38),(R Z7795 u128 128),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3749⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4320,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u85 Z1128 85),Z5976,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u121 Z2102 121),(R Z6958 u128 128),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R Z400 u80 80),Z4724,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z6166 u128 128),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u46 (R Z2354 u38 38) 46),Z7142,(R u46 (R Z2354 u38 38) 46),(R u46 (R Z2354 u38 38) 46)⟩,Z3283⟩,⟨⟨(R u74 Z702 74),Z5071,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1512,(R (R Z6531 u94 94) u128 128),Z1512,Z1512⟩,⟨(R Z2618 u52 52),(R Z7638 u94 94),(R Z2618 u52 52),(R Z2618 u52 52)⟩,Z3564⟩,⟨⟨Z929,Z5596,Z929,Z929⟩,⟨Z1789,Z6776,Z1789,Z1789⟩,Z2813,Z3791⟩⟩,⟨⟨⟨Z141,Z4448,Z141,Z141⟩,⟨(R u85 Z1176 85),Z6018,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R Z2193 u44 44),Z6998,(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R u121 Z3142 121)⟩,⟨⟨(R u74 Z508 74),(R Z4811 u8 8),(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u91 Z1378 91),Z6365,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2429,Z7341,Z2429,Z2429⟩,Z3359⟩,⟨⟨Z766,Z5146,Z766,Z766⟩,⟨(R u27 Z1570 27),Z6594,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R (R u116 Z2695 116) u120 120),Z7685,(R (R u116 Z2695 116) u120 120),(R (R u116 Z2695 116) u120 120)⟩,Z3620⟩,⟨⟨(R u91 Z980 91),(R Z5716 u100 100),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R u37 Z1888 37) u38 38),Z6827,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,(R Z2856 u120 120),Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3891,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u116 Z1031 116),(R Z5772 u100 100),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u37 Z1970 37),Z6881,(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u121 Z2943 121)⟩,⟨⟨(R Z272 u38 38),(R Z4568 u100 100),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1208,Z6090,Z1208,Z1208⟩,⟨(R u108 (R Z2271 u100 100) 108),(R Z7067 u128 128),(R u108 (R Z2271 u100 100) 108),(R u108 (R Z2271 u100 100) 108)⟩,Z3211⟩,⟨⟨(R u108 (R u74 Z595 74) 108),(R Z4883 u8 8),(R u108 (R u74 Z595 74) 108),(R u108 (R u74 Z595 74) 108)⟩,⟨(R u27 Z1400 27),Z6473,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2551,(R Z7397 u128 128),Z2551,Z2551⟩,Z3443⟩,⟨⟨(R u16 (R Z803 u8 8) 16),(R Z5414 u120 120),(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u16 Z1626 16),(R Z6710 u128 128),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨Z2753,Z7739,Z2753,Z2753⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4180,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1108,Z5850,Z1108,Z1108⟩,⟨(R u104 Z2052 104),Z6922,(R u104 Z2052 104),(R u104 Z2052 104)⟩,(R u121 Z2978 121)⟩,⟨⟨(R Z348 u69 69),Z4664,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1235,Z6132,Z1235,Z1235⟩,⟨(R u101 Z2322 101),(R Z7118 u94 94),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3271⟩,⟨⟨(R Z669 u69 69),Z5005,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u85 Z1493 85),(R Z6514 u94 94),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u116 Z2580 116),Z7534,(R u116 Z2580 116),(R u116 Z2580 116)⟩,Z3493⟩,⟨⟨Z905,(R (R Z5469 u100 100) u120 120),Z905,Z905⟩,⟨Z1726,(R Z6737 u94 94),Z1726,Z1726⟩,⟨Z2797,(R Z7848 u128 128),Z2797,Z2797⟩,Z3755⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4360,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1137,Z5984,Z1137,Z1137⟩,⟨(R u46 Z2134 46),Z6977,(R u46 Z2134 46),(R u46 Z2134 46)⟩,(R u116 (R u108 Z3092 108) 116)⟩,⟨⟨(R u1 Z424 1),(R Z4751 u8 8),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z6250 u94 94),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2403,Z7165,Z2403,Z2403⟩,Z3317⟩,⟨⟨(R u16 Z728 16),(R Z5098 u120 120),(R u16 Z728 16),(R u16 Z728 16)⟩,⟨Z1517,Z6550,Z1517,Z1517⟩,⟨(R u116 Z2624 116),Z7643,(R u116 Z2624 116),(R u116 Z2624 116)⟩,Z3572⟩,⟨⟨Z933,Z5636,Z933,Z933⟩,⟨(R Z1814 u100 100),(R Z6795 u94 94),(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2824,Z3813⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z4500 u120 120),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1181,Z6024,Z1181,Z1181⟩,⟨(R u108 Z2198 108),Z7006,(R u108 Z2198 108),(R u108 Z2198 108)⟩,Z3155⟩,⟨⟨(R u27 Z518 27),(R (R Z4849 u8 8) u100 100),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1382 91),Z6391,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2433,(R Z7348 u94 94),Z2433,Z2433⟩,Z3376⟩,⟨⟨(R Z772 u80 80),(R Z5258 u100 100),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u91 Z1584 91),Z6678,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R (R u116 (R Z2699 u100 100) 116) u120 120),(R Z7692 u94 94),(R (R u116 (R Z2699 u100 100) 116) u120 120),(R (R u116 (R Z2699 u100 100) 116) u120 120)⟩,Z3637⟩,⟨⟨Z992,(R Z5728 u120 120),Z992,Z992⟩,⟨(R u101 Z1892 101),(R Z6834 u94 94),(R u101 Z1892 101),(R u101 Z1892 101)⟩,Z2863,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3863,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1011 u52 52),(R Z5739 u120 120),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u101 Z1899 101),Z6843,(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u121 Z2930 121)⟩,⟨⟨(R Z190 u100 100),Z4524,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u85 Z1187 85),Z6032,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z2222,(R Z7030 u128 128),Z2222,Z2222⟩,(R u46 Z3172 46)⟩,⟨⟨(R u91 Z550 91),(R Z4857 u8 8),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1388 91),(R Z6399 u128 128),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u16 Z2445 16),Z7359,(R u16 Z2445 16),(R u16 Z2445 16)⟩,Z3385⟩,⟨⟨(R u16 Z780 16),Z5316,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u91 Z1592 91),Z6684,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u37 Z2712 37),(R Z7702 u94 94),(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4040 u8 8),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u85 Z1070 85),(R Z5786 u100 100),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u104 (R u101 Z1985 101) 104),Z6889,(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,(R u57 Z2950 57)⟩,⟨⟨(R Z298 u69 69),(R Z4584 u100 100),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1219,(R Z6098 u128 128),Z1219,Z1219⟩,⟨Z2276,Z7090,Z2276,Z2276⟩,Z3257⟩,⟨⟨Z618,(R Z4893 u8 8),Z618,Z618⟩,⟨(R u91 Z1423 91),Z6485,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2564 u52 52),Z7510,(R Z2564 u52 52),(R Z2564 u52 52)⟩,Z3469⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z5432,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),Z6719,(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨Z2766,Z7766,Z2766,Z2766⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4248,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1113,Z5872,Z1113,Z1113⟩,⟨(R (R u104 (R Z2062 u100 100) 104) u120 120),(R Z6931 u128 128),(R (R u104 (R Z2062 u100 100) 104) u120 120),(R (R u104 (R Z2062 u100 100) 104) u120 120)⟩,Z2998⟩,⟨⟨(R u104 Z383 104),Z4688,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R Z1251 u120 120),Z6157,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u46 Z2341 46),(R (R Z7127 u94 94) u128 128),(R u46 Z2341 46),(R u46 Z2341 46)⟩,Z3276⟩,⟨⟨(R u46 (R u16 Z675 16) 46),(R Z5052 u120 120),(R u46 (R u16 Z675 16) 46),(R u46 (R u16 Z675 16) 46)⟩,⟨Z1504,(R Z6523 u94 94),Z1504,Z1504⟩,⟨Z2585,Z7559,Z2585,Z2585⟩,Z3512⟩,⟨⟨Z911,(R Z5505 u120 120),Z911,Z911⟩,⟨(R Z1760 u100 100),(R Z6747 u128 128),(R Z1760 u100 100),(R Z1760 u100 100)⟩,Z2804,Z3776⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4408 u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1155,Z5994,Z1155,Z1155⟩,⟨(R u108 Z2157 108),(R Z6983 u94 94),(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u57 Z3110 57)⟩,⟨⟨(R u65 Z443 65),(R Z4784 u8 8),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u74 Z1347 74),Z6285,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2409,Z7315,Z2409,Z2409⟩,Z3337⟩,⟨⟨(R u16 Z734 16),Z5127,(R u16 Z734 16),(R u16 Z734 16)⟩,⟨Z1525,(R Z6568 u128 128),Z1525,Z1525⟩,⟨Z2639,Z7655,Z2639,Z2639⟩,Z3579⟩,⟨⟨(R u27 Z945 27),Z5691,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R (R Z1843 u40 40) u44 44) u52 52),Z6804,(R (R (R Z1843 u40 40) u44 44) u52 52),(R (R (R Z1843 u40 40) u44 44) u52 52)⟩,Z2831,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3875,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u116 Z1019 116),(R Z5747 u120 120),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u104 (R u101 Z1934 101) 104),Z6851,(R u104 (R u101 Z1934 101) 104),(R u104 (R u101 Z1934 101) 104)⟩,(R u121 Z2934 121)⟩,⟨⟨(R u37 (R u1 Z201 1) 37),(R Z4540 u120 120),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1193,(R Z6058 u94 94),Z1193,Z1193⟩,⟨(R u108 Z2255 108),Z7054,(R u108 Z2255 108),(R u108 Z2255 108)⟩,(R u46 Z3178 46)⟩,⟨⟨(R u91 Z558 91),(R (R (R Z4864 u8 8) u100 100) u120 120),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1392 91),(R Z6452 u94 94),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u57 Z2493 57),Z7367,(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3401⟩,⟨⟨(R u16 Z787 16),(R Z5369 u120 120),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1606,Z6702,Z1606,Z1606⟩,⟨(R u101 Z2734 101),(R Z7725 u94 94),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3658⟩⟩,⟨⟨⟨Z35,(R Z4084 u100 100),Z35,Z35⟩,⟨(R u85 (R Z1091 u69 69) 85),Z5800,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u101 Z1995 101),Z6896,(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u57 Z2954 57)⟩,⟨⟨(R Z323 u8 8),Z4612,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R Z1226 u8 8),Z6122,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u46 (R u37 Z2285 37) 46),(R Z7107 u94 94),(R u46 (R u37 Z2285 37) 46),(R u46 (R u37 Z2285 37) 46)⟩,(R Z3262 u128 128)⟩,⟨⟨Z643,(R Z4901 u8 8),Z643,Z643⟩,⟨(R u91 Z1427 91),(R Z6491 u128 128),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u116 Z2570 116),(R Z7517 u94 94),(R u116 Z2570 116),(R u116 Z2570 116)⟩,Z3475⟩,⟨⟨Z883,Z5452,Z883,Z883⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6726,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R Z2776 u38 38),Z7789,(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3745⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4304,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u85 Z1124 85),Z5960,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z2086,Z6954,Z2086,Z2086⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u104 Z392 104),(R Z4712 u120 120),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6162,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u46 (R Z2350 u38 38) 46),Z7135,(R u46 (R Z2350 u38 38) 46),(R u46 (R Z2350 u38 38) 46)⟩,Z3280⟩,⟨⟨(R u46 (R u16 Z686 16) 46),(R Z5063 u100 100),(R u46 (R u16 Z686 16) 46),(R u46 (R u16 Z686 16) 46)⟩,⟨Z1508,(R Z6528 u94 94),Z1508,Z1508⟩,⟨Z2606,(R Z7566 u128 128),Z2606,Z2606⟩,Z3550⟩,⟨⟨Z922,(R Z5568 u120 120),Z922,Z922⟩,⟨Z1786,Z6769,Z1786,Z1786⟩,Z2808,Z3784⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4428,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1167,Z6011,Z1167,Z1167⟩,⟨Z2170,(R (R Z6991 u94 94) u128 128),Z2170,Z2170⟩,(R u121 Z3136 121)⟩,⟨⟨(R u74 Z504 74),(R Z4807 u8 8),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R Z1355 u94 94),(R Z6357 u94 94),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2418,Z7334,Z2418,Z2418⟩,Z3352⟩,⟨⟨Z763,Z5141,Z763,Z763⟩,⟨(R u27 Z1558 27),Z6590,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u116 Z2682 116),Z7679,(R u116 Z2682 116),(R u116 Z2682 116)⟩,Z3603⟩,⟨⟨(R u91 Z973 91),(R (R Z5713 u100 100) u120 120),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1883 37),Z6820,(R u37 Z1883 37),(R u37 Z1883 37)⟩,(R Z2853 u120 120),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3883,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u116 Z1028 116),Z5751,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u101 Z1941 101),Z6875,(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u121 Z2939 121)⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z4552,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1202,Z6066,Z1202,Z1202⟩,⟨(R u108 Z2262 108),Z7063,(R u108 Z2262 108),(R u108 Z2262 108)⟩,(R (R (R Z3208 u94 94) u110 110) u128 128)⟩,⟨⟨(R u16 Z582 16),(R Z4869 u8 8),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u27 Z1397 27),Z6456,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2541,Z7390,Z2541,Z2541⟩,Z3437⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z5401,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨Z1621,(R Z6707 u128 128),Z1621,Z1621⟩,⟨(R u101 (R u85 Z2742 85) 101),(R (R Z7732 u94 94) u128 128),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4148,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1095,(R Z5847 u120 120),Z1095,Z1095⟩,⟨(R u101 Z1999 101),Z6918,(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u121 Z2974 121)⟩,⟨⟨Z334,Z4644,Z334,Z334⟩,⟨Z1230,(R Z6127 u94 94),Z1230,Z1230⟩,⟨(R u101 Z2316 101),Z7115,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3267⟩,⟨⟨(R Z665 u69 69),Z4910,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1447,(R Z6497 u94 94),Z1447,Z1447⟩,⟨Z2577,Z7526,Z2577,Z2577⟩,Z3488⟩,⟨⟨Z898,Z5462,Z898,Z898⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6732,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2784,(R Z7796 u128 128),Z2784,Z2784⟩,Z3750⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4328,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u85 Z1131 85),Z5981,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z2112,(R Z6971 u94 94),Z2112,Z2112⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z406,Z4728,Z406,Z406⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z6167 u128 128),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u46 (R Z2355 u38 38) 46),Z7143,(R u46 (R Z2355 u38 38) 46),(R u46 (R Z2355 u38 38) 46)⟩,Z3284⟩,⟨⟨(R (R (R Z721 u80 80) u94 94) u110 110),Z5089,(R (R (R Z721 u80 80) u94 94) u110 110),(R (R (R Z721 u80 80) u94 94) u110 110)⟩,⟨Z1513,(R (R Z6532 u94 94) u128 128),Z1513,Z1513⟩,⟨(R Z2619 u52 52),(R Z7640 u94 94),(R Z2619 u52 52),(R Z2619 u52 52)⟩,Z3568⟩,⟨⟨Z930,Z5601,Z930,Z930⟩,⟨Z1791,Z6777,Z1791,Z1791⟩,Z2815,Z3792⟩⟩,⟨⟨⟨Z149,(R Z4456 u120 120),Z149,Z149⟩,⟨(R u85 Z1177 85),Z6020,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R Z2194 u44 44),Z6999,(R Z2194 u44 44),(R Z2194 u44 44)⟩,(R u121 Z3143 121)⟩,⟨⟨(R u74 Z509 74),(R Z4812 u8 8),(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u91 Z1379 91),Z6381,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2430,(R Z7342 u128 128),Z2430,Z2430⟩,Z3372⟩,⟨⟨Z768,(R Z5150 u100 100),Z768,Z768⟩,⟨(R u27 Z1571 27),Z6596,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R (R u116 (R Z2696 u100 100) 116) u120 120),(R Z7686 u128 128),(R (R u116 (R Z2696 u100 100) 116) u120 120),(R (R u116 (R Z2696 u100 100) 116) u120 120)⟩,Z3632⟩,⟨⟨(R u91 Z982 91),(R Z5721 u120 120),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1889 101),(R Z6828 u128 128),(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R Z2857 u120 120),Z3839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3992 u8 8),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u116 Z1033 116),(R Z5777 u100 100),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u37 Z1971 37),(R Z6882 u128 128),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u121 Z2944 121)⟩,⟨⟨Z287,(R Z4572 u100 100),Z287,Z287⟩,⟨Z1210,Z6092,Z1210,Z1210⟩,⟨(R u108 Z2272 108),Z7083,(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3219⟩,⟨⟨(R u74 Z605 74),(R Z4887 u8 8),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u27 Z1402 27),Z6474,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2558,(R Z7501 u94 94),Z2558,Z2558⟩,Z3446⟩,⟨⟨Z830,Z5417,Z830,Z830⟩,⟨Z1628,(R Z6711 u128 128),Z1628,Z1628⟩,⟨Z2755,(R Z7740 u128 128),Z2755,Z2755⟩,Z3713⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4184,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1109,Z5852,Z1109,Z1109⟩,⟨(R (R u104 (R Z2058 u100 100) 104) u120 120),Z6923,(R (R u104 (R Z2058 u100 100) 104) u120 120),(R (R u104 (R Z2058 u100 100) 104) u120 120)⟩,(R u121 Z2979 121)⟩,⟨⟨(R Z349 u69 69),Z4668,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1239,Z6134,Z1239,Z1239⟩,⟨(R Z2325 u110 110),(R Z7119 u94 94),(R Z2325 u110 110),(R Z2325 u110 110)⟩,Z3272⟩,⟨⟨(R Z670 u69 69),(R Z5008 u120 120),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R Z1496 u94 94),(R Z6515 u94 94),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u116 Z2581 116),Z7536,(R u116 Z2581 116),(R u116 Z2581 116)⟩,Z3495⟩,⟨⟨Z906,(R Z5477 u120 120),Z906,Z906⟩,⟨(R Z1734 u38 38),Z6738,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2800 u120 120),(R Z7852 u128 128),(R Z2800 u120 120),(R Z2800 u120 120)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4364,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1140,(R Z5985 u94 94),Z1140,Z1140⟩,⟨(R (R Z2141 u10 10) u44 44),Z6979,(R (R Z2141 u10 10) u44 44),(R (R Z2141 u10 10) u44 44)⟩,(R u116 Z3093 116)⟩,⟨⟨(R Z429 u10 10),(R Z4757 u8 8),(R Z429 u10 10),(R Z429 u10 10)⟩,⟨Z1307,Z6254,Z1307,Z1307⟩,⟨Z2404,(R Z7166 u128 128),Z2404,Z2404⟩,Z3319⟩,⟨⟨(R u16 Z729 16),Z5104,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1518,Z6551,Z1518,Z1518⟩,⟨(R u116 Z2626 116),Z7647,(R u116 Z2626 116),(R u116 Z2626 116)⟩,Z3574⟩,⟨⟨Z934,Z5641,Z934,Z934⟩,⟨(R Z1815 u100 100),Z6796,(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z2827,Z3814⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4508,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1182,(R Z6025 u128 128),Z1182,Z1182⟩,⟨(R u108 Z2201 108),Z7007,(R u108 Z2201 108),(R u108 Z2201 108)⟩,Z3158⟩,⟨⟨(R u27 Z522 27),(R Z4852 u8 8),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1383 91),Z6393,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2434,(R Z7350 u94 94),Z2434,Z2434⟩,Z3378⟩,⟨⟨(R Z773 u80 80),Z5261,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u91 Z1585 91),Z6679,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2700,(R Z7694 u94 94),Z2700,Z2700⟩,Z3639⟩,⟨⟨Z995,(R Z5734 u120 120),Z995,Z995⟩,⟨(R u101 Z1894 101),(R Z6836 u94 94),(R u101 Z1894 101),(R u101 Z1894 101)⟩,Z2868,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3866,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1013 u52 52),Z5740,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u101 Z1901 101),Z6845,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 Z2931 121)⟩,⟨⟨(R Z191 u100 100),Z4528,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R u85 Z1188 85),Z6038,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u108 Z2250 108),Z7034,(R u108 Z2250 108),(R u108 Z2250 108)⟩,Z3173⟩,⟨⟨(R u91 Z554 91),(R Z4858 u8 8),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1389 91),(R Z6400 u128 128),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u46 (R u16 Z2451 16) 46),Z7360,(R u46 (R u16 Z2451 16) 46),(R u46 (R u16 Z2451 16) 46)⟩,Z3386⟩,⟨⟨(R u16 Z781 16),(R Z5317 u100 100),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u91 Z1596 91),(R Z6686 u128 128),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u37 Z2714 37),(R Z7703 u94 94),(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4044 u8 8),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u85 Z1073 85),(R Z5787 u100 100),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u104 (R u101 Z1986 101) 104),(R Z6890 u94 94),(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,(R u57 Z2951 57)⟩,⟨⟨Z300,(R Z4588 u100 100),Z300,Z300⟩,⟨(R Z1222 u8 8),(R Z6100 u128 128),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u46 (R u37 Z2278 37) 46),Z7092,(R u46 (R u37 Z2278 37) 46),(R u46 (R u37 Z2278 37) 46)⟩,(R Z3258 u128 128)⟩,⟨⟨Z639,(R (R Z4898 u8 8) u120 120),Z639,Z639⟩,⟨(R u91 Z1424 91),Z6486,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2565 u52 52),(R Z7511 u128 128),(R Z2565 u52 52),(R Z2565 u52 52)⟩,Z3470⟩,⟨⟨(R u65 Z866 65),(R Z5433 u100 100),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z6720 u94 94),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨Z2768,(R Z7767 u128 128),Z2768,Z2768⟩,Z3724⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4272,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1114,Z5946,Z1114,Z1114⟩,⟨(R (R u104 (R Z2063 u100 100) 104) u120 120),Z6947,(R (R u104 (R Z2063 u100 100) 104) u120 120),(R (R u104 (R Z2063 u100 100) 104) u120 120)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z385,Z4692,Z385,Z385⟩,⟨(R Z1252 u120 120),Z6158,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u46 Z2342 46),Z7128,(R u46 Z2342 46),(R u46 Z2342 46)⟩,Z3277⟩,⟨⟨(R u46 Z680 46),(R Z5053 u120 120),(R u46 Z680 46),(R u46 Z680 46)⟩,⟨Z1505,(R Z6524 u94 94),Z1505,Z1505⟩,⟨Z2586,(R Z7560 u128 128),Z2586,Z2586⟩,Z3545⟩,⟨⟨Z914,Z5508,Z914,Z914⟩,⟨(R Z1761 u100 100),Z6765,(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R Z2805 u120 120),Z3780⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4412,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1156,Z5995,Z1156,Z1156⟩,⟨(R u108 (R u74 Z2158 74) 108),(R Z6987 u94 94),(R u108 (R u74 Z2158 74) 108),(R u108 (R u74 Z2158 74) 108)⟩,(R u57 Z3111 57)⟩,⟨⟨(R u65 Z450 65),(R Z4797 u8 8),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1348,Z6286,Z1348,Z1348⟩,⟨Z2411,Z7318,Z2411,Z2411⟩,Z3339⟩,⟨⟨Z739,Z5136,Z739,Z739⟩,⟨Z1526,Z6581,Z1526,Z1526⟩,⟨Z2646,Z7657,Z2646,Z2646⟩,Z3596⟩,⟨⟨(R u27 Z954 27),Z5696,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R (R Z1844 u40 40) u44 44) u52 52),(R Z6805 u128 128),(R (R (R Z1844 u40 40) u44 44) u52 52),(R (R (R Z1844 u40 40) u44 44) u52 52)⟩,Z2847,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3880,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u116 Z1022 116),(R Z5748 u120 120),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u104 (R u101 Z1935 101) 104),Z6853,(R u104 (R u101 Z1935 101) 104),(R u104 (R u101 Z1935 101) 104)⟩,(R u121 Z2935 121)⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z4544,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1194,(R Z6060 u94 94),Z1194,Z1194⟩,⟨(R u108 Z2256 108),Z7056,(R u108 Z2256 108),(R u108 Z2256 108)⟩,Z3180⟩,⟨⟨Z560,(R (R Z4865 u8 8) u100 100),Z560,Z560⟩,⟨(R u91 Z1393 91),Z6453,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u57 Z2499 57),Z7368,(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3403⟩,⟨⟨(R u16 Z789 16),Z5371,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u16 Z1614 16),Z6704,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u101 (R u85 Z2736 85) 101),(R (R Z7726 u94 94) u128 128),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4108 u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5805,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u101 Z1996 101),Z6898,(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u57 Z2955 57)⟩,⟨⟨(R Z324 u8 8),Z4616,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R Z1227 u8 8),Z6124,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u37 Z2290 37),Z7108,(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z3263⟩,⟨⟨Z647,(R Z4902 u8 8),Z647,Z647⟩,⟨(R u91 Z1428 91),(R Z6492 u128 128),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u116 Z2571 116),(R Z7519 u94 94),(R u116 Z2571 116),(R u116 Z2571 116)⟩,Z3479⟩,⟨⟨Z887,(R Z5454 u100 100),Z887,Z887⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6728,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R Z2777 u38 38),(R Z7790 u128 128),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3746⟩⟩,⟨⟨⟨Z88,Z4308,Z88,Z88⟩,⟨(R u85 Z1125 85),Z5966,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u121 Z2093 121),Z6956,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u104 Z395 104),(R Z4716 u120 120),(R u104 Z395 104),(R u104 Z395 104)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6164,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u46 (R Z2351 u38 38) 46),(R Z7136 u128 128),(R u46 (R Z2351 u38 38) 46),(R u46 (R Z2351 u38 38) 46)⟩,Z3281⟩,⟨⟨(R u46 (R u16 Z687 16) 46),Z5066,(R u46 (R u16 Z687 16) 46),(R u46 (R u16 Z687 16) 46)⟩,⟨Z1509,(R (R Z6529 u94 94) u128 128),Z1509,Z1509⟩,⟨Z2613,(R Z7633 u94 94),Z2613,Z2613⟩,Z3551⟩,⟨⟨Z924,Z5587,Z924,Z924⟩,⟨Z1787,Z6770,Z1787,Z1787⟩,Z2810,Z3786⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4432 u100 100),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1168,Z6012,Z1168,Z1168⟩,⟨Z2181,Z6992,Z2181,Z2181⟩,(R u121 Z3137 121)⟩,⟨⟨(R u74 Z506 74),(R (R Z4809 u8 8) u120 120),(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u27 Z1374 27),(R Z6358 u94 94),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2424,Z7338,Z2424,Z2424⟩,Z3353⟩,⟨⟨Z764,Z5142,Z764,Z764⟩,⟨(R u27 Z1560 27),Z6591,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u116 Z2688 116),Z7680,(R u116 Z2688 116),(R u116 Z2688 116)⟩,Z3613⟩,⟨⟨(R u91 Z977 91),(R Z5714 u100 100),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1885 37),Z6824,(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R Z2854 u120 120),Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3887,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1029,Z5752,Z1029,Z1029⟩,⟨Z1958,Z6876,Z1958,Z1958⟩,(R u121 Z2940 121)⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R Z4560 u100 100),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1205,Z6082,Z1205,Z1205⟩,⟨(R u108 Z2268 108),Z7065,(R u108 Z2268 108),(R u108 Z2268 108)⟩,(R (R Z3209 u94 94) u110 110)⟩,⟨⟨(R (R Z589 u10 10) u44 44),(R Z4875 u8 8),(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨(R u27 Z1398 27),Z6457,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2547,(R Z7391 u128 128),Z2547,Z2547⟩,Z3439⟩,⟨⟨(R u16 (R Z801 u8 8) 16),(R Z5412 u120 120),(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨(R u16 Z1622 16),(R Z6708 u128 128),(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨(R u101 (R u85 Z2745 85) 101),Z7736,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4164,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1106,(R Z5848 u120 120),Z1106,Z1106⟩,⟨(R u101 Z2000 101),Z6920,(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u121 Z2976 121)⟩,⟨⟨Z335,Z4652,Z335,Z335⟩,⟨Z1232,(R Z6128 u94 94),Z1232,Z1232⟩,⟨(R u101 Z2317 101),Z7116,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3268⟩,⟨⟨(R Z666 u69 69),Z4914,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R Z1473 u21 21),(R Z6498 u94 94),(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R u116 Z2578 116),Z7528,(R u116 Z2578 116),(R u116 Z2578 116)⟩,Z3489⟩,⟨⟨Z901,Z5463,Z901,Z901⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6734,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2788,Z7846,Z2788,Z2788⟩,Z3752⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4332 u100 100),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1133,Z5982,Z1133,Z1133⟩,⟨Z2117,Z6972,Z2117,Z2117⟩,Z3052⟩,⟨⟨(R u1 Z417 1),Z4732,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z6168 u128 128),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2382,(R Z7144 u128 128),Z2382,Z2382⟩,Z3288⟩,⟨⟨Z724,Z5090,Z724,Z724⟩,⟨Z1514,Z6534,Z1514,Z1514⟩,⟨(R u116 Z2621 116),(R Z7641 u94 94),(R u116 Z2621 116),(R u116 Z2621 116)⟩,Z3569⟩,⟨⟨Z931,Z5606,Z931,Z931⟩,⟨(R Z1812 u100 100),(R Z6778 u128 128),(R Z1812 u100 100),(R Z1812 u100 100)⟩,Z2817,Z3810⟩⟩,⟨⟨⟨Z151,Z4464,Z151,Z151⟩,⟨(R u85 Z1178 85),Z6021,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R Z2195 u44 44),(R Z7000 u128 128),(R Z2195 u44 44),(R Z2195 u44 44)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u74 Z510 74),(R Z4832 u8 8),(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u91 Z1380 91),Z6382,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2431,(R Z7343 u94 94),Z2431,Z2431⟩,Z3373⟩,⟨⟨Z770,(R Z5179 u120 120),Z770,Z770⟩,⟨(R u27 Z1572 27),(R Z6598 u128 128),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u116 (R Z2697 u100 100) 116),(R Z7687 u128 128),(R u116 (R Z2697 u100 100) 116),(R u116 (R Z2697 u100 100) 116)⟩,Z3633⟩,⟨⟨Z985,Z5722,Z985,Z985⟩,⟨(R u101 Z1890 101),(R Z6829 u94 94),(R u101 Z1890 101),(R u101 Z1890 101)⟩,Z2858,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4008 u8 8),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u116 Z1034 116),(R (R Z5783 u100 100) u120 120),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u37 Z1972 37),(R Z6883 u128 128),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u121 Z2945 121)⟩,⟨⟨(R Z294 u69 69),(R (R Z4576 u100 100) u120 120),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1212,Z6093,Z1212,Z1212⟩,⟨(R u108 (R Z2273 u100 100) 108),(R Z7084 u94 94),(R u108 (R Z2273 u100 100) 108),(R u108 (R Z2273 u100 100) 108)⟩,Z3233⟩,⟨⟨(R u108 (R u74 Z606 74) 108),(R Z4889 u8 8),(R u108 (R u74 Z606 74) 108),(R u108 (R u74 Z606 74) 108)⟩,⟨(R u27 Z1403 27),Z6476,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2560,Z7502,Z2560,Z2560⟩,Z3447⟩,⟨⟨(R u1 Z833 1),Z5420,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R (R Z1653 u80 80) u94 94),Z6713,(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨Z2758,Z7760,Z2758,Z2758⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4188,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1110,(R Z5869 u120 120),Z1110,Z1110⟩,⟨(R u104 (R Z2059 u100 100) 104),Z6927,(R u104 (R Z2059 u100 100) 104),(R u104 (R Z2059 u100 100) 104)⟩,(R u121 Z2980 121)⟩,⟨⟨(R Z350 u69 69),Z4672,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1241,Z6135,Z1241,Z1241⟩,⟨(R u46 Z2330 46),(R Z7123 u94 94),(R u46 Z2330 46),(R u46 Z2330 46)⟩,Z3273⟩,⟨⟨Z671,Z5010,Z671,Z671⟩,⟨Z1501,(R Z6516 u94 94),Z1501,Z1501⟩,⟨(R u116 Z2582 116),Z7537,(R u116 Z2582 116),(R u116 Z2582 116)⟩,Z3496⟩,⟨⟨Z907,(R Z5495 u120 120),Z907,Z907⟩,⟨(R Z1735 u38 38),Z6743,(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R Z2801 u120 120),Z3757⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4368,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1147 u94 94),Z5990,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u108 Z2145 108),Z6980,(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u108 Z3094 108)⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R (R Z4758 u8 8) u100 100),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1329,Z6273,Z1329,Z1329⟩,⟨Z2405,Z7170,Z2405,Z2405⟩,Z3321⟩,⟨⟨(R u16 Z731 16),Z5115,(R u16 Z731 16),(R u16 Z731 16)⟩,⟨Z1521,Z6561,Z1521,Z1521⟩,⟨(R u116 Z2627 116),Z7649,(R u116 Z2627 116),(R u116 Z2627 116)⟩,Z3575⟩,⟨⟨Z935,Z5656,Z935,Z935⟩,⟨Z1817,Z6797,Z1817,Z1817⟩,Z2828,Z3816⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4513 u100 100),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1183,(R Z6026 u128 128),Z1183,Z1183⟩,⟨(R u108 Z2203 108),(R Z7008 u128 128),(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R u46 Z3161 46)⟩,⟨⟨(R u27 Z524 27),(R Z4853 u8 8),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u91 Z1384 91),Z6394,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2435,(R Z7351 u94 94),Z2435,Z2435⟩,Z3380⟩,⟨⟨(R Z774 u80 80),(R Z5264 u120 120),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u91 Z1586 91),Z6681,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u37 Z2703 37),(R Z7695 u94 94),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3641⟩,⟨⟨Z1001,Z5735,Z1001,Z1001⟩,⟨(R u101 Z1895 101),(R Z6837 u94 94),(R u101 Z1895 101),(R u101 Z1895 101)⟩,Z2874,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3868,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1014 u52 52),Z5742,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z6846,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,(R u121 Z2932 121)⟩,⟨⟨(R Z192 u100 100),Z4532,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨(R u85 Z1189 85),Z6046,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u108 Z2252 108),(R Z7035 u128 128),(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R u46 Z3174 46)⟩,⟨⟨(R u91 Z555 91),(R (R Z4861 u8 8) u100 100),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1390 91),(R Z6449 u94 94),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 (R u104 Z2466 104) 108),(R Z7361 u128 128),(R u108 (R u104 Z2466 104) 108),(R u108 (R u104 Z2466 104) 108)⟩,Z3388⟩,⟨⟨(R u16 Z783 16),(R Z5330 u100 100),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u91 Z1597 91),(R Z6688 u128 128),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u101 Z2729 101),(R (R Z7704 u94 94) u128 128),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3652⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4048 u8 8),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u85 Z1077 85),(R Z5788 u100 100),(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u104 (R u101 Z1987 101) 104),Z6891,(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,(R u57 Z2952 57)⟩,⟨⟨(R Z321 u8 8),Z4596,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R Z1224 u8 8),Z6113,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u46 (R u37 Z2281 37) 46),Z7093,(R u46 (R u37 Z2281 37) 46),(R u46 (R u37 Z2281 37) 46)⟩,(R Z3259 u128 128)⟩,⟨⟨Z640,(R (R Z4899 u8 8) u120 120),Z640,Z640⟩,⟨(R u91 Z1425 91),(R Z6489 u128 128),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2567 u52 52),(R Z7512 u94 94),(R Z2567 u52 52),(R Z2567 u52 52)⟩,Z3472⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z5441,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),Z6721,(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨Z2771,(R Z7768 u128 128),Z2771,Z2771⟩,Z3742⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4288,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1115,Z5954,Z1115,Z1115⟩,⟨(R u57 Z2067 57),(R Z6948 u94 94),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u104 Z386 104),(R Z4696 u120 120),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R Z1253 u120 120),Z6159,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u46 Z2345 46),Z7132,(R u46 Z2345 46),(R u46 Z2345 46)⟩,Z3278⟩,⟨⟨(R u46 Z681 46),Z5056,(R u46 Z681 46),(R u46 Z681 46)⟩,⟨Z1506,(R Z6525 u94 94),Z1506,Z1506⟩,⟨Z2592,Z7564,Z2592,Z2592⟩,Z3546⟩,⟨⟨Z918,(R Z5532 u100 100),Z918,Z918⟩,⟨Z1765,Z6767,Z1765,Z1765⟩,Z2806,Z3782⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4416,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1157,Z6009,Z1157,Z1157⟩,⟨(R u108 (R u74 Z2159 74) 108),(R Z6989 u94 94),(R u108 (R u74 Z2159 74) 108),(R u108 (R u74 Z2159 74) 108)⟩,(R u57 Z3116 57)⟩,⟨⟨(R u74 Z491 74),(R Z4802 u8 8),(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u74 Z1349 74),Z6353,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2412,(R Z7332 u94 94),Z2412,Z2412⟩,Z3341⟩,⟨⟨Z750,(R Z5138 u100 100),Z750,Z750⟩,⟨Z1553,Z6582,Z1553,Z1553⟩,⟨(R u116 Z2675 116),Z7658,(R u116 Z2675 116),(R u116 Z2675 116)⟩,Z3598⟩,⟨⟨(R u91 Z967 91),(R Z5709 u100 100),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1879 37),(R Z6818 u94 94),(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z2850,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3881,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u116 Z1025 116),(R Z5749 u120 120),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u101 Z1937 101),Z6854,(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R u121 Z2936 121)⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z4547,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1199,Z6062,Z1199,Z1199⟩,⟨(R u108 Z2259 108),(R Z7057 u94 94),(R u108 Z2259 108),(R u108 Z2259 108)⟩,(R (R Z3205 u110 110) u128 128)⟩,⟨⟨Z565,(R (R Z4866 u8 8) u100 100),Z565,Z565⟩,⟨(R u27 Z1395 27),Z6454,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u121 Z2516 121),(R Z7369 u128 128),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3432⟩,⟨⟨(R u16 Z796 16),Z5372,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u16 Z1618 16),(R Z6705 u128 128),(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R u101 Z2738 101),(R Z7730 u94 94),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4116,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u85 (R Z1093 u69 69) 85),(R Z5812 u120 120),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u101 Z1997 101),Z6899,(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u57 Z2956 57)⟩,⟨⟨Z326,Z4620,Z326,Z326⟩,⟨Z1228,(R Z6125 u94 94),Z1228,Z1228⟩,⟨(R u37 Z2291 37),Z7109,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3265⟩,⟨⟨Z654,(R Z4903 u8 8),Z654,Z654⟩,⟨(R u91 Z1429 91),(R Z6494 u94 94),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2573,(R Z7520 u94 94),Z2573,Z2573⟩,Z3483⟩,⟨⟨Z894,Z5457,Z894,Z894⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6729,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R Z2778 u38 38),Z7794,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3747⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4312,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u85 Z1127 85),Z5974,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u121 Z2096 121),Z6957,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u104 Z398 104),(R Z4720 u120 120),(R u104 Z398 104),(R u104 Z398 104)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z6165 u128 128),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u46 (R Z2353 u38 38) 46),Z7140,(R u46 (R Z2353 u38 38) 46),(R u46 (R Z2353 u38 38) 46)⟩,Z3282⟩,⟨⟨(R u46 Z691 46),(R Z5069 u120 120),(R u46 Z691 46),(R u46 Z691 46)⟩,⟨Z1511,(R (R Z6530 u94 94) u128 128),Z1511,Z1511⟩,⟨(R Z2616 u52 52),(R Z7634 u94 94),(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3563⟩,⟨⟨Z927,Z5591,Z927,Z927⟩,⟨Z1788,Z6774,Z1788,Z1788⟩,Z2811,Z3789⟩⟩,⟨⟨⟨Z139,Z4436,Z139,Z139⟩,⟨(R u85 Z1175 85),Z6017,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2188,Z6996,Z2188,Z2188⟩,(R u121 Z3138 121)⟩,⟨⟨(R u74 Z507 74),(R Z4810 u8 8),(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u27 Z1377 27),Z6364,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2427,Z7340,Z2427,Z2427⟩,Z3357⟩,⟨⟨Z765,(R Z5144 u120 120),Z765,Z765⟩,⟨(R u27 Z1564 27),Z6593,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R (R u116 (R Z2694 u100 100) 116) u120 120),(R Z7681 u128 128),(R (R u116 (R Z2694 u100 100) 116) u120 120),(R (R u116 (R Z2694 u100 100) 116) u120 120)⟩,Z3615⟩,⟨⟨(R u91 Z979 91),(R Z5715 u100 100),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1886 37),Z6826,(R u37 Z1886 37),(R u37 Z1886 37)⟩,(R Z2855 u120 120),Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3890,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u116 Z1030 116),(R (R Z5770 u100 100) u120 120),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u37 Z1969 37),(R Z6877 u128 128),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u121 Z2941 121)⟩,⟨⟨(R (R Z271 u8 8) u38 38),(R Z4561 u100 100),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1206,Z6084,Z1206,Z1206⟩,⟨(R u108 (R Z2270 u100 100) 108),Z7066,(R u108 (R Z2270 u100 100) 108),(R u108 (R Z2270 u100 100) 108)⟩,(R (R (R Z3210 u94 94) u110 110) u128 128)⟩,⟨⟨(R u74 Z593 74),(R Z4877 u8 8),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u27 Z1399 27),Z6458,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2548,Z7395,Z2548,Z2548⟩,Z3441⟩,⟨⟨(R u16 (R Z802 u8 8) 16),(R Z5413 u120 120),(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R u16 Z1623 16),(R Z6709 u128 128),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u101 (R u85 Z2746 85) 101),Z7738,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,Z3706⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4176 u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1107,(R Z5849 u120 120),Z1107,Z1107⟩,⟨(R u104 Z2046 104),(R Z6921 u94 94),(R u104 Z2046 104),(R u104 Z2046 104)⟩,(R u121 Z2977 121)⟩,⟨⟨(R Z347 u69 69),(R Z4660 u120 120),(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1233,Z6130,Z1233,Z1233⟩,⟨(R u101 Z2320 101),(R Z7117 u128 128),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3269⟩,⟨⟨(R Z668 u69 69),Z4930,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u85 Z1487 85),(R Z6513 u94 94),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u116 Z2579 116),(R Z7530 u128 128),(R u116 Z2579 116),(R u116 Z2579 116)⟩,Z3491⟩,⟨⟨Z904,(R Z5466 u100 100),Z904,Z904⟩,⟨Z1712,Z6736,Z1712,Z1712⟩,⟨Z2796,(R Z7847 u128 128),Z2796,Z2796⟩,Z3754⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4356 u120 120),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1134,Z5983,Z1134,Z1134⟩,⟨(R u46 Z2122 46),Z6973,(R u46 Z2122 46),(R u46 Z2122 46)⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨(R u1 Z421 1),(R Z4736 u8 8),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6246,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2398,Z7164,Z2398,Z2398⟩,Z3290⟩,⟨⟨(R u16 Z726 16),Z5091,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1515,Z6549,Z1515,Z1515⟩,⟨(R u116 Z2623 116),(R (R Z7642 u94 94) u128 128),(R u116 Z2623 116),(R u116 Z2623 116)⟩,Z3570⟩,⟨⟨Z932,(R Z5610 u100 100),Z932,Z932⟩,⟨(R Z1813 u100 100),Z6794,(R Z1813 u100 100),(R Z1813 u100 100)⟩,Z2821,Z3811⟩⟩,⟨⟨⟨Z161,Z4472,Z161,Z161⟩,⟨Z1180,Z6022,Z1180,Z1180⟩,⟨(R u108 Z2197 108),Z7004,(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R u121 Z3150 121)⟩,⟨⟨(R u74 Z511 74),(R Z4843 u8 8),(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u91 Z1381 91),Z6389,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2432,(R Z7344 u94 94),Z2432,Z2432⟩,Z3375⟩,⟨⟨(R Z771 u80 80),Z5211,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u91 Z1580 91),(R Z6600 u128 128),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R (R u116 (R Z2698 u100 100) 116) u120 120),(R Z7688 u94 94),(R (R u116 (R Z2698 u100 100) 116) u120 120),(R (R u116 (R Z2698 u100 100) 116) u120 120)⟩,Z3635⟩,⟨⟨Z989,Z5724,Z989,Z989⟩,⟨(R u101 Z1891 101),(R Z6830 u94 94),(R u101 Z1891 101),(R u101 Z1891 101)⟩,Z2861,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4032 u8 8),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u116 Z1035 116),(R (R Z5784 u100 100) u120 120),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u37 Z1973 37),Z6885,(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u57 Z2947 57)⟩,⟨⟨(R Z295 u69 69),(R Z4580 u100 100),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1214,Z6094,Z1214,Z1214⟩,⟨(R u108 (R Z2274 u100 100) 108),Z7085,(R u108 (R Z2274 u100 100) 108),(R u108 (R Z2274 u100 100) 108)⟩,Z3234⟩,⟨⟨(R u108 (R u74 Z607 74) 108),(R (R Z4890 u8 8) u120 120),(R u108 (R u74 Z607 74) 108),(R u108 (R u74 Z607 74) 108)⟩,⟨(R u91 Z1421 91),Z6482,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2561,Z7507,Z2561,Z2561⟩,Z3449⟩,⟨⟨(R Z852 u21 21),(R Z5421 u100 100),(R Z852 u21 21),(R Z852 u21 21)⟩,⟨(R (R Z1654 u94 94) u128 128),Z6715,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2762,Z7761,Z2762,Z2762⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4212,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1111,(R Z5870 u120 120),Z1111,Z1111⟩,⟨(R (R u104 (R Z2060 u100 100) 104) u120 120),Z6929,(R (R u104 (R Z2060 u100 100) 104) u120 120),(R (R u104 (R Z2060 u100 100) 104) u120 120)⟩,(R u121 Z2981 121)⟩,⟨⟨(R Z352 u69 69),(R Z4680 u120 120),(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1244,Z6150,Z1244,Z1244⟩,⟨(R u46 Z2335 46),(R Z7125 u94 94),(R u46 Z2335 46),(R u46 Z2335 46)⟩,Z3274⟩,⟨⟨(R u16 Z673 16),Z5011,(R u16 Z673 16),(R u16 Z673 16)⟩,⟨Z1502,(R Z6521 u94 94),Z1502,Z1502⟩,⟨(R u116 Z2583 116),(R Z7538 u128 128),(R u116 Z2583 116),(R u116 Z2583 116)⟩,Z3508⟩,⟨⟨Z908,Z5497,Z908,Z908⟩,⟨(R Z1737 u38 38),Z6745,(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R Z2802 u120 120),Z3763⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4380,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1148,Z5992,Z1148,Z1148⟩,⟨(R u108 (R u74 Z2147 74) 108),(R Z6981 u128 128),(R u108 (R u74 Z2147 74) 108),(R u108 (R u74 Z2147 74) 108)⟩,(R u116 (R u108 Z3098 108) 116)⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R Z4773 u8 8),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R Z1330 u10 10),Z6275,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2406,(R Z7171 u128 128),Z2406,Z2406⟩,Z3322⟩,⟨⟨(R u16 Z732 16),Z5116,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1523,Z6562,Z1523,Z1523⟩,⟨(R u116 Z2630 116),Z7650,(R u116 Z2630 116),(R u116 Z2630 116)⟩,Z3577⟩,⟨⟨(R u27 Z938 27),Z5661,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z1822,Z6801,Z1822,Z1822⟩,Z2829,Z3817⟩⟩,⟨⟨⟨Z184,(R Z4516 u100 100),Z184,Z184⟩,⟨Z1184,(R Z6027 u128 128),Z1184,Z1184⟩,⟨(R u108 Z2205 108),Z7028,(R u108 Z2205 108),(R u108 Z2205 108)⟩,(R u46 Z3166 46)⟩,⟨⟨(R u27 Z531 27),(R (R Z4855 u8 8) u120 120),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1385 91),(R Z6397 u128 128),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u46 Z2438 46),(R (R Z7352 u94 94) u128 128),(R u46 Z2438 46),(R u46 Z2438 46)⟩,Z3382⟩,⟨⟨(R Z775 u80 80),Z5266,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u91 Z1590 91),Z6682,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u37 Z2706 37),(R (R Z7696 u94 94) u128 128),(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3642⟩,⟨⟨Z1003,Z5736,Z1003,Z1003⟩,⟨(R u101 Z1896 101),(R (R Z6838 u94 94) u128 128),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u57 Z2916 57),Z3861⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30592 ok30592)
