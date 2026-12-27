import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1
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
private def s27493 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244363) (lf 57349) (lf 57349)) (node (lf 121508719730829) (lf 837755300651417628) (lf 121508719730829) (lf 121508719730829)) (node (lf 95507501207548606221221916) (lf 5903624711100845686792) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 193520556802080) (lf 8117459212916736180292) (lf 193520556802080) (lf 193520556802080))) (node (node (lf 92919001391241) (lf 3441023) (lf 92919001391241) (lf 92919001391241)) (node (lf 12148121763) (lf 891787497708085256) (lf 12148121763) (lf 12148121763)) (node (lf 1630403) (lf 6936669403027247153164) (lf 1630403) (lf 1630403)) (lf 140203773452463)) (node (node (lf 1812127763) (lf 900827139535339566) (lf 1812127763) (lf 1812127763)) (node (lf 1433647) (lf 846758097833058324) (lf 1433647) (lf 1433647)) (node (lf 1925315) (lf 7305793436785970806798) (lf 1925315) (lf 1925315)) (lf 17114816699)) (node (node (lf 10805780629) (lf 783720902826508332) (lf 10805780629) (lf 10805780629)) (node (lf 466995) (lf 891816092325429308) (lf 466995) (lf 466995)) (node (lf 14832803989) (lf 8117450182627737239578) (lf 14832803989) (lf 14832803989)) (lf 3358995))) (node (node (node (lf 1597575) (lf 3473751) (lf 1597575) (lf 1597575)) (node (lf 105014166282395) (lf 1035913684256079900) (lf 105014166282395) (lf 105014166282395)) (node (lf 7084401006900703232156) (lf 6493974564656153624584) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1053968771877191842) (lf 8781641085360360095824) (lf 1053968771877191842) (lf 1053968771877191842))) (node (node (lf 1206988891270258692) (lf 107214867136570) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 15503515811) (lf 806229005090111500) (lf 15503515811) (lf 15503515811)) (node (lf 98531217785703672605851654) (lf 7674638245168773726220) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 811059)) (node (node (lf 46732801187861) (lf 954870336271843392) (lf 46732801187861) (lf 46732801187861)) (node (lf 1071961176731410598) (lf 1071955127537877012) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 5436465223) (lf 7305604288900155785236) (lf 5436465223) (lf 5436465223)) (lf 2072765)) (node (node (lf 10404369013426501148690) (lf 864793392700719162) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 1564839) (lf 990899678147739716) (lf 1564839) (lf 1564839)) (node (lf 15101255881) (lf 8781442900588476366880) (lf 15101255881) (lf 15101255881)) (lf 3326235))) (node (node (node (lf 1122437) (lf 3408231) (lf 1122437) (lf 1122437)) (node (lf 53328528777241) (lf 783720900679024684) (lf 53328528777241) (lf 53328528777241)) (node (lf 8523341855) (lf 7674728314962298044424) (lf 8523341855) (lf 8523341855)) (lf 15436677288)) (node (node (lf 7600770206283894702214) (lf 878287699444989976) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1450153) (lf 9395658764) (lf 1450153) (lf 1450153)) (node (lf 14027399367) (lf 8781541968785162420236) (lf 14027399367) (lf 14027399367)) (lf 8121131093)) (node (node (lf 7822230220957683957892) (lf 116561319690324) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11216124835161333678124) (lf 846764694902824992) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1513271053890756686) (lf 7305757411287486660628) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 17047716032)) (node (node (lf 33537051025421) (lf 7822194189957278826520) (lf 33537051025421) (lf 33537051025421)) (node (lf 8120639513) (lf 16577593424) (lf 8120639513) (lf 8120639513)) (node (lf 6107586587) (lf 8781587015776552484896) (lf 6107586587) (lf 6107586587)) (lf 3211569))) (node (node (node (lf 10134560903) (lf 3408249) (lf 10134560903) (lf 10134560903)) (node (lf 106113677861009) (lf 806221308240166920) (lf 106113677861009) (lf 106113677861009)) (node (lf 11806208975238511067168) (lf 6493893502061884063756) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 16913350828)) (node (node (lf 114908697043081) (lf 1035935127148740636) (lf 114908697043081) (lf 114908697043081)) (node (lf 1342130966965370914) (lf 882803942785318926) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 745551) (lf 7305604285601620901902) (lf 745551) (lf 745551)) (lf 2023655)) (node (node (lf 1253401) (lf 864776900026302492) (lf 1253401) (lf 1253401)) (node (lf 483379) (lf 846775148047990832) (lf 483379) (lf 483379)) (node (lf 14698569875) (lf 130851816718356) (lf 14698569875) (lf 14698569875)) (lf 3178761)) (node (node (lf 121506840682651) (lf 7084324429206577840156) (lf 121506840682651) (lf 121506840682651)) (node (lf 1126004372998078618) (lf 6936606350433440595976) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 12839492374438441861204) (lf 8781587024572645507120) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 3350935)))) (node (node (node (node (lf 286727) (lf 3178833) (lf 286727) (lf 286727)) (node (lf 8117414157133615939724) (lf 954848889621086236) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 139101174472891) (lf 7674512142180183867400) (lf 139101174472891) (lf 139101174472891)) (node (lf 15101304993) (lf 114362363281476) (lf 15101304993) (lf 15101304993))) (node (node (lf 7379382255801213173892) (lf 107212585435160) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12148121733) (lf 990866690986631176) (lf 12148121733) (lf 12148121733)) (node (lf 55531042054213) (lf 8117261023746805940236) (lf 55531042054213) (lf 55531042054213)) (lf 1144045712696787118)) (node (node (lf 14161191059) (lf 900827139937992756) (lf 14161191059) (lf 14161191059)) (node (lf 3154436111) (lf 891794094777851924) (lf 3154436111) (lf 3154436111)) (node (lf 8634058124478226382986) (lf 8781532962685419290638) (lf 8634058124478226382986) (lf 8634058124478226382986)) (lf 1711436586065756252)) (node (node (lf 101715631349897) (lf 900814493138354220) (lf 101715631349897) (lf 101715631349897)) (node (lf 417815) (lf 1112510066856788028) (lf 417815) (lf 417815)) (node (lf 121510330671253) (lf 108861986488346) (lf 121510330671253) (lf 121510330671253)) (lf 3277077))) (node (node (node (lf 1597587) (lf 3195229) (lf 1597587) (lf 1597587)) (node (lf 105014032031887) (lf 1134992876326813724) (lf 105014032031887) (lf 105014032031887)) (node (lf 9298010295745849426076) (lf 7674566185375712411656) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 61029808136231)) (node (node (lf 7527046280383705464964) (lf 116561319952468) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1384489) (lf 806241099718197260) (lf 1384489) (lf 1384489)) (node (lf 7896134315035445444742) (lf 7231970430594467725324) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 2056437)) (node (node (lf 83418980840616371454885892) (lf 107215269527616) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1450033) (lf 846775146571595802) (lf 1450033) (lf 1450033)) (node (lf 5302181903) (lf 6936696429023057936404) (lf 5302181903) (lf 5302181903)) (lf 16980353213)) (node (node (lf 8043492070650799079562) (lf 102264246042682) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 2023591) (lf 936857586157355078) (lf 2023591) (lf 2023591)) (node (lf 15101239449) (lf 8781496943784004911136) (lf 15101239449) (lf 15101239449)) (lf 3408169))) (node (node (node (lf 13221601413) (lf 3285391) (lf 13221601413) (lf 13221601413)) (node (lf 10625756950164884652056) (lf 7084360466799689891884) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 17114341567) (lf 7674737322161552801800) (lf 17114341567) (lf 17114341567)) (lf 7449960547)) (node (node (lf 79724190736521) (lf 83572212662296) (lf 79724190736521) (lf 79724190736521)) (node (lf 12416589993) (lf 1071933684510515212) (lf 12416589993) (lf 12416589993)) (node (lf 13490512009) (lf 120955675049996) (lf 13490512009) (lf 13490512009)) (lf 8389566517)) (node (node (lf 5838675991) (lf 13087146084) (lf 5838675991) (lf 5838675991)) (node (lf 97318524493969) (lf 891800691847618592) (lf 97318524493969) (lf 97318524493969)) (node (lf 941365585509941392) (lf 8117450179329202356244) (lf 941365585509941392) (lf 941365585509941392)) (lf 3162371)) (node (node (lf 33537319477269) (lf 6862900449926877265948) (lf 33537319477269) (lf 33537319477269)) (node (lf 12953526425) (lf 14764703795) (lf 12953526425) (lf 12953526425)) (node (lf 14832853147) (lf 7305757426680649449520) (lf 14832853147) (lf 14832853147)) (lf 3522869))) (node (node (node (lf 11208351879) (lf 3506553) (lf 11208351879) (lf 11208351879)) (node (lf 8264866511433774596240) (lf 806225706286743560) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 12953575585) (lf 78074720927756) (lf 12953575585) (lf 12953575585)) (lf 16913105068)) (node (node (lf 97317584773257) (lf 1144021518205829148) (lf 97317584773257) (lf 97317584773257)) (node (lf 4094009357) (lf 990869989521514510) (lf 4094009357) (lf 4094009357)) (node (lf 876635) (lf 6936696425724523053070) (lf 876635) (lf 876635)) (lf 206716307161144)) (node (node (lf 31337759285257) (lf 1008892088102420508) (lf 31337759285257) (lf 31337759285257)) (node (lf 1532083) (lf 936845484885434416) (lf 1532083) (lf 1532083)) (node (lf 46734814781461) (lf 8117288053041151606810) (lf 46734814781461) (lf 46734814781461)) (lf 3178765)) (node (node (lf 103914386186381) (lf 774704904525938716) (lf 103914386186381) (lf 103914386186381)) (node (lf 35738222026781) (lf 8117197971152999383048) (lf 35738222026781) (lf 35738222026781)) (node (lf 12839492374438441811996) (lf 7305793462074738245692) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 3547567)))) (node (node (node (node (lf 9518817198302440767492) (lf 3342673) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 18144022454287) (lf 963856090218020892) (lf 18144022454287) (lf 18144022454287)) (node (lf 139100906021021) (lf 6493947543058389352456) (lf 139100906021021) (lf 139100906021021)) (node (lf 1843409) (lf 130855037943876) (lf 1843409) (lf 1843409))) (node (node (lf 7379454317793767399556) (lf 92368641548328) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 98967322116228) (lf 12013600776) (lf 98967322116228) (lf 98967322116228)) (node (lf 954875284611965122) (lf 7231844329804901122060) (lf 954875284611965122) (lf 954875284611965122)) (lf 202317723713584)) (node (node (lf 7748434236364146507923) (lf 107214464221236) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 91277957943850287122137102) (lf 936830094340128788) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14027432077) (lf 8781541969884674048014) (lf 14027432077) (lf 14027432077)) (lf 16980599005)) (node (node (lf 6789122479188201341064) (lf 94567664648236) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1515699) (lf 16577429564) (lf 1515699) (lf 1515699)) (node (lf 1540295949585891350) (lf 8781641055673546145818) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 3424537))) (node (node (node (lf 872488965) (lf 3440993) (lf 872488965) (lf 872488965)) (node (lf 855771900802187406) (lf 6420241643651337650206) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 4362592303) (lf 7231916385199915925512) (lf 4362592303) (lf 4362592303)) (lf 16040911047)) (node (node (lf 25840603750407) (lf 9664815204) (lf 25840603750407) (lf 25840603750407)) (node (lf 1333091880732508168) (lf 846753703746043916) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 1646665) (lf 8781496932788888633356) (lf 1646665) (lf 1646665)) (lf 2056439)) (node (node (lf 117108525703317) (lf 109964249825352) (lf 117108525703317) (lf 117108525703317)) (node (lf 35737416622121) (lf 990876586591281178) (lf 35737416622121) (lf 35737416622121)) (node (lf 14027448463) (lf 87970862596116) (lf 14027448463) (lf 14027448463)) (lf 17114816751)) (node (node (lf 1286173) (lf 1135012668878323776) (lf 1286173) (lf 1286173)) (node (lf 3825639465) (lf 990900781685899334) (lf 3825639465) (lf 3825639465)) (node (lf 123159665344664) (lf 107762877497376) (lf 123159665344664) (lf 123159665344664)) (lf 3195179))) (node (node (node (lf 1105927) (lf 3482023) (lf 1105927) (lf 1105927)) (node (lf 106113677910173) (lf 9298023798844391161900) (lf 106113677910173) (lf 106113677910173)) (node (lf 12819226783) (lf 8117504215927661133832) (lf 12819226783) (lf 12819226783)) (lf 1007723)) (node (node (lf 88520417992841) (lf 878297595318222876) (lf 88520417992841) (lf 88520417992841)) (node (lf 7181033517) (lf 806225706689396750) (lf 7181033517) (lf 7181033517)) (node (lf 114912455598217) (lf 6936642382528994508814) (lf 114912455598217) (lf 114912455598217)) (lf 16980549813)) (node (node (lf 10671562903) (lf 702645114417414168) (lf 10671562903) (lf 10671562903)) (node (lf 106114751766673) (lf 1112503467907874848) (lf 106114751766673) (lf 106114751766673)) (node (lf 5839167571) (lf 8117459186528457113620) (lf 5839167571) (lf 5839167571)) (lf 3318163)) (node (node (lf 51131384602653) (lf 6420223628153316507676) (lf 51131384602653) (lf 51131384602653)) (node (lf 4094124059) (lf 15973376110) (lf 4094124059) (lf 4094124059)) (node (lf 1810525) (lf 8117450194722365145136) (lf 1810525) (lf 1810525)) (lf 3522871))) (node (node (node (lf 7305658333200028598407) (lf 3375485) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8265006124671490523280) (lf 720650710592782344) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 106115288670369) (lf 6936642381429482881036) (lf 106115288670369) (lf 106115288670369)) (lf 69826572574823)) (node (node (lf 6493974569610265067656) (lf 92368305684520) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1450157) (lf 9530433550) (lf 1450157) (lf 1450157)) (node (lf 1794253) (lf 7231916388498450808846) (lf 1794253) (lf 1794253)) (lf 8523833435)) (node (node (lf 10330428900450345598984) (lf 1144000076923781148) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 11363716799950966136882) (lf 990888683031461936) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 12544308438262509879316) (lf 8117360110635189665818) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 3293453)) (node (node (lf 103914654638229) (lf 7822203199355556839452) (lf 103914654638229) (lf 103914654638229)) (node (lf 68723570860085) (lf 5682236760618164142088) (lf 68723570860085) (lf 68723570860085)) (node (lf 9298167940976811344076) (lf 8117459208518689669180) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 3260741)))) (node (node (node (node (lf 1335429) (lf 3490133) (lf 1335429) (lf 1335429)) (node (lf 10551816850933027127318) (lf 85769423978524) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 106115557073053) (lf 7674539163777948139528) (lf 106115557073053) (lf 106115557073053)) (node (lf 6913040483) (lf 120959567364166) (lf 6913040483) (lf 6913040483))) (node (node (lf 1155085) (lf 107214061830190) (lf 1155085) (lf 1155085)) (node (lf 6912548903) (lf 1112467182681440268) (lf 6912548903) (lf 6912548903)) (node (lf 954875284410613892) (lf 8781370831999322030092) (lf 954875284410613892) (lf 954875284410613892)) (lf 974931)) (node (node (lf 46731190509587) (lf 102263910334522) (lf 46731190509587) (lf 46731190509587)) (node (lf 131403519221903) (lf 990873289868673044) (lf 131403519221903) (lf 131403519221903)) (node (lf 1810637) (lf 8781641049076476379150) (lf 1810637) (lf 1810637)) (lf 2072821)) (node (node (lf 10404224882845128286226) (lf 95667176210478) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 2023609) (lf 936856486645727300) (lf 2023609) (lf 2023609)) (node (lf 14430036119) (lf 7305703374689027883040) (lf 14430036119) (lf 14430036119)) (lf 3162395))) (node (node (node (lf 4630618117) (lf 3457381) (lf 4630618117) (lf 4630618117)) (node (lf 18144022470681) (lf 6862972516317008347180) (lf 18144022470681) (lf 18144022470681)) (node (lf 4228341791) (lf 7305757404690416893960) (lf 4228341791) (lf 4228341791)) (lf 15503794345)) (node (node (lf 1216014783430770703) (lf 13087408240) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 11879653543) (lf 936847138179645452) (lf 11879653543) (lf 11879653543)) (node (lf 44535120437257) (lf 107761535320076) (lf 44535120437257) (lf 44535120437257)) (lf 9224480056518695862450)) (node (node (lf 6641530511650192507012) (lf 1135017070347386952) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 62126769446957) (lf 16577151002) (lf 62126769446957) (lf 62126769446957)) (node (lf 1712209) (lf 7674638249566820237332) (lf 1712209) (lf 1712209)) (lf 17114833089)) (node (node (lf 51129505521691) (lf 126453501788262) (lf 51129505521691) (lf 51129505521691)) (node (lf 4362543129) (lf 990906273405468723) (lf 4362543129) (lf 4362543129)) (node (lf 1794139) (lf 108862389141536) (lf 1794139) (lf 1794139)) (lf 3408175))) (node (node (node (lf 2617368583) (lf 3473779) (lf 2617368583) (lf 2617368583)) (node (lf 88521223381137) (lf 98416626425882) (lf 88521223381137) (lf 88521223381137)) (node (lf 35738221944865) (lf 8781641045777941495816) (lf 35738221944865) (lf 35738221944865)) (lf 16040943843)) (node (node (lf 114909770817679) (lf 900827138327379996) (lf 114909770817679) (lf 114909770817679)) (node (lf 1342104577880981538) (lf 806241099852414990) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 1712329) (lf 81373390077966) (lf 1712329) (lf 1712329)) (lf 1040503)) (node (node (lf 14429642899) (lf 774704907478728732) (lf 14429642899) (lf 14429642899)) (node (lf 864788446912544912) (lf 12013797408) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14430150867) (lf 114359142055956) (lf 14430150867) (lf 14430150867)) (lf 3358983)) (node (node (lf 51131384569869) (lf 9371702679952213475356) (lf 51131384569869) (lf 51131384569869)) (node (lf 855787295844221082) (lf 5460866824533992112136) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 68725987057749) (lf 8117459201921619902512) (lf 68725987057749) (lf 68725987057749)) (lf 3178813))) (node (node (node (lf 9740205152082650513412) (lf 3539325) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1368227) (lf 806241099449761800) (lf 1368227) (lf 1368227)) (node (lf 7121298999747529801888) (lf 81373255860236) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 110620845065368920025317422)) (node (node (lf 7674638256168252850312) (lf 900827139401121836) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12684992653) (lf 720657307662549012) (lf 12684992653) (lf 12684992653)) (node (lf 1794255) (lf 7305757407988951777294) (lf 1794255) (lf 1794255)) (lf 16980599019)) (node (node (lf 10805780631) (lf 837756401773658142) (lf 10805780631) (lf 10805780631)) (node (lf 16443187381) (lf 1071955129416925232) (lf 16443187381) (lf 16443187381)) (node (lf 121510330785941) (lf 8117414153830718210074) (lf 121510330785941) (lf 121510330785941)) (lf 3244303)) (node (node (lf 121508719763613) (lf 9371729701549977747484) (lf 121508719763613) (lf 121508719763613)) (node (lf 35738221977629) (lf 7674485120582419595272) (lf 35738221977629) (lf 35738221977629)) (node (lf 9298154428528259072156) (lf 120958896275516) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 3227975))))) (node (node (node (node (node (lf 155653) (lf 3260747) (lf 155653) (lf 155653)) (node (lf 6936696433977169445004) (lf 9297996768450533867548) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 95509714830349899919622172) (lf 6493920521460625080328) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 193520556703776) (lf 108864805060676) (lf 193520556703776) (lf 193520556703776))) (node (node (lf 110511187435657) (lf 3473791) (lf 110511187435657) (lf 110511187435657)) (node (lf 12148121769) (lf 891811141637423112) (lf 12148121769) (lf 12148121769)) (node (lf 1728707) (lf 7231817308207136849932) (lf 1728707) (lf 1728707)) (lf 1144045712696983758)) (node (node (lf 82814444134824463330082835) (lf 95666840567854) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 3288719375) (lf 846775146168942612) (lf 3288719375) (lf 3288719375)) (node (lf 1925339) (lf 7674728318260832927758) (lf 1925339) (lf 1925339)) (lf 16846250171)) (node (node (lf 101715094446217) (lf 810742500590780460) (lf 101715094446217) (lf 101715094446217)) (node (lf 516153) (lf 936852081955274803) (lf 516153) (lf 516153)) (node (lf 16443416773) (lf 107762474844186) (lf 16443416773) (lf 16443416773)) (lf 3178773))) (node (node (node (lf 1204363) (lf 3490135) (lf 1204363) (lf 1204363)) (node (lf 88521357582479) (lf 85769960947740) (lf 88521357582479) (lf 88521357582479)) (node (lf 9298023808194401697964) (lf 6936696422425988169736) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 195720855199842) (lf 130855843250256) (lf 195720855199842) (lf 195720855199842))) (node (node (lf 95118293082253) (lf 105562781081664) (lf 95118293082253) (lf 95118293082253)) (node (lf 15503581351) (lf 1112473779751305228) (lf 15503581351) (lf 15503581351)) (node (lf 98531217821732469624815622) (lf 8117360102938608271372) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 679987)) (node (node (lf 83417800140907063963435012) (lf 1008913531800387648) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1071953480082833550) (lf 720660606197432346) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 7449747535) (lf 7674539170375017906196) (lf 7449747535) (lf 7449747535)) (lf 16980353213)) (node (node (lf 102815008792731) (lf 954865385248292922) (lf 102815008792731) (lf 102815008792731)) (node (lf 1564823) (lf 13154803780) (lf 1564823) (lf 1564823)) (node (lf 15101255833) (lf 7231970441589584003104) (lf 15101255833) (lf 15101255833)) (lf 3440927))) (node (node (node (lf 13221568645) (lf 3424615) (lf 13221568645) (lf 13221568645)) (node (lf 53330676293661) (lf 783720901215895596) (lf 53330676293661) (lf 53330676293661)) (node (lf 12953575611) (lf 8117450172732132589576) (lf 12953575611) (lf 12953575611)) (lf 15436677288)) (node (node (lf 7600842263877932630150) (lf 878300893584719896) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12416524425) (lf 12013633548) (lf 12416524425) (lf 12416524425)) (node (lf 14027399367) (lf 8117504218126684389388) (lf 14027399367) (lf 14027399367)) (lf 8121131061)) (node (node (lf 7822230220957885309060) (lf 123154631262304) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 106114751783085) (lf 846775146974248992) (lf 106114751783085) (lf 106114751783085)) (node (lf 114912724066449) (lf 8117414150532183326740) (lf 114912724066449) (lf 114912724066449)) (lf 139654889996480)) (node (node (lf 51129237069837) (lf 6346391615862070296604) (lf 51129237069837) (lf 51129237069837)) (node (lf 12953526453) (lf 1071971067906097203) (lf 12953526453) (lf 12953526453)) (node (lf 8255135771) (lf 120957017227296) (lf 8255135771) (lf 8255135771)) (lf 3244337))) (node (node (node (lf 11208302727) (lf 3424633) (lf 11208302727) (lf 11208302727)) (node (lf 123708011454617) (lf 639585917299965960) (lf 123708011454617) (lf 123708011454617)) (node (lf 11806208974138999439392) (lf 6936615359831718608908) (lf 11806208974138999439392) (lf 11806208974138999439392)) (lf 15705145516)) (node (node (lf 97317584773261) (lf 107212853608476) (lf 97317584773261) (lf 97317584773261)) (node (lf 1417261) (lf 891790796242968590) (lf 1417261) (lf 1417261)) (node (lf 876623) (lf 8117261024846317568014) (lf 876623) (lf 876623)) (lf 2023639)) (node (node (lf 13745439023113) (lf 900805697045331996) (lf 13745439023113) (lf 13745439023113)) (node (lf 417827) (lf 846773494955343920) (lf 417827) (lf 417827)) (node (lf 8043744303020015894674) (lf 6936696432321592819738) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3211529)) (node (node (lf 86322065875085) (lf 7379472334386467536924) (lf 86322065875085) (lf 86322065875085)) (node (lf 1548349) (lf 7231754255613330292744) (lf 1548349) (lf 1548349)) (node (lf 12839366271999406669852) (lf 120958090969136) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 3375425)))) (node (node (node (node (lf 286739) (lf 3211601) (lf 286739) (lf 286739)) (node (lf 8117414155484147122316) (lf 954848890963263516) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 139100906021045) (lf 8117233999950018412552) (lf 139100906021045) (lf 139100906021045)) (node (lf 15101305041) (lf 8781587035567761784900) (lf 15101305041) (lf 15101305041))) (node (node (lf 7379454313395251101828) (lf 107212853870620) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 810742502202294404) (lf 990890333439754248) (lf 810742502202294404) (lf 810742502202294404)) (node (lf 11953868501719538221060) (lf 84671790792716) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 1144045712428351662)) (node (node (lf 10403111059) (lf 954870335466537012) (lf 10403111059) (lf 10403111059)) (node (lf 4228243471) (lf 891811142442729492) (lf 4228243471) (lf 4228243471)) (node (lf 14027432133) (lf 7674737325460087685134) (lf 14027432133) (lf 14027432133)) (lf 1711436586065756220)) (node (node (lf 10805780617) (lf 1008900884195442732) (lf 10805780617) (lf 10805780617)) (node (lf 516135) (lf 12616958003) (lf 516135) (lf 516135)) (node (lf 134705007206549) (lf 8117504225823265783834) (lf 134705007206549) (lf 134705007206549)) (lf 3326229))) (node (node (node (lf 1597603) (lf 3277149) (lf 1597603) (lf 1597603)) (node (lf 7010483411371519295630) (lf 1144000075715772444) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 9298023808193998979228) (lf 8117288043145546956808) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 13208400242012121219110)) (node (node (lf 7527046286980976582794) (lf 117660831580246) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 26940786663433) (lf 792710508217499660) (lf 26940786663433) (lf 26940786663433)) (node (lf 8486430125394151096454) (lf 7305757406889440149516) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 2007267)) (node (node (lf 83418980840616371656237060) (lf 107215269593152) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 26941189365801) (lf 882803943590625306) (lf 26941189365801) (lf 26941189365801)) (node (lf 7449731087) (lf 7231844334202947633172) (lf 7449731087) (lf 7449731087)) (lf 14093884496544902529086)) (node (node (lf 8043618172539944263818) (lf 1135009370343440442) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 2023575) (lf 936857582130823238) (lf 2023575) (lf 2023575)) (node (lf 14295834777) (lf 7305793446681575456800) (lf 14295834777) (lf 14295834777)) (lf 3424553))) (node (node (node (lf 1220741) (lf 3309935) (lf 1220741) (lf 1220741)) (node (lf 10625756967207516225564) (lf 9297969755648862617644) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 12819325103) (lf 8117459179931387346952) (lf 12819325103) (lf 12819325103)) (lf 8255299691)) (node (node (lf 88520417992845) (lf 756690508633669660) (lf 88520417992845) (lf 88520417992845)) (node (lf 11879653513) (lf 1071955127001006092) (lf 11879653513) (lf 11879653513)) (node (lf 13490512009) (lf 8781641047976964751372) (lf 13490512009) (lf 13490512009)) (lf 7852564565)) (node (node (lf 5838659603) (lf 9329115236) (lf 5838659603) (lf 5838659603)) (node (lf 106114751783057) (lf 936836688792412192) (lf 106114751783057) (lf 106114751783057)) (node (lf 1008921229322190992) (lf 107762072190996) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3195139)) (node (node (lf 51129505521685) (lf 711654511084814364) (lf 51129505521685) (lf 51129505521685)) (node (lf 12416524441) (lf 14765416540) (lf 12416524441) (lf 12416524441)) (node (lf 14698569883) (lf 8117414165925346115632) (lf 14698569883) (lf 14698569883)) (lf 3359031))) (node (node (node (lf 13355835527) (lf 3539321) (lf 13355835527) (lf 13355835527)) (node (lf 8265006124671624773784) (lf 1112470480947937288) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 106115557105825) (lf 8781289767206029213708) (lf 106115557105825) (lf 106115557105825)) (lf 1957999)) (node (node (lf 114909770817673) (lf 900827138461597726) (lf 114909770817673) (lf 114909770817673)) (node (lf 33538393350157) (lf 990890333842407438) (lf 33538393350157) (lf 33538393350157)) (node (lf 1486246157188972610) (lf 7305631307199385174030) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 2056315)) (node (node (lf 31338296188937) (lf 85771571560476) (lf 31338296188937) (lf 31338296188937)) (node (lf 1466531) (lf 1112503468981616688) (lf 1466531) (lf 1466531)) (node (lf 64327672045637) (lf 87971265249306) (lf 64327672045637) (lf 64327672045637)) (lf 3195149)) (node (node (lf 121506572230797) (lf 774704905331245084) (lf 121506572230797) (lf 121506572230797)) (node (lf 68723839311931) (lf 76974940848136) (lf 68723839311931) (lf 68723839311931)) (node (lf 139103322218709) (lf 8117450201319434911804) (lf 139103322218709) (lf 139103322218709)) (lf 3178821)))) (node (node (node (node (lf 1106053) (lf 3391829) (lf 1106053) (lf 1106053)) (node (lf 18144022421519) (lf 9371909845535072895004) (lf 18144022421519) (lf 18144022421519)) (node (lf 106115557138605) (lf 6936669400828223897608) (lf 106115557138605) (lf 106115557138605)) (node (lf 15101206689) (lf 8117504250012521594950) (lf 15101206689) (lf 15101206689))) (node (node (lf 1155211) (lf 107213659177000) (lf 1155211) (lf 1155211)) (node (lf 98967590551684) (lf 9127780360) (lf 98967590551684) (lf 98967590551684)) (node (lf 7822338331541218279556) (lf 7674566187574735667212) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1657386792661942320)) (node (node (lf 1220629) (lf 878307492936286266) (lf 1220629) (lf 1220629)) (node (lf 97318524477583) (lf 1112503467102568468) (lf 97318524477583) (lf 97318524477583)) (node (lf 14832738501) (lf 8117504219226196017166) (lf 14832738501) (lf 14832738501)) (lf 16980598973)) (node (node (lf 1269787) (lf 1144008873016803372) (lf 1269787) (lf 1269787)) (node (lf 1564857) (lf 1071960072789655603) (lf 1564857) (lf 1564857)) (node (lf 12618104419007622332438) (lf 130852219371546) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3473689))) (node (node (node (lf 1409359877) (lf 3514795) (lf 1409359877) (lf 1409359877)) (node (lf 855771900802154638) (lf 954849990474891294) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 4362592287) (lf 8117360100739585015816) (lf 4362592287) (lf 4362592287)) (lf 16040911015)) (node (node (lf 1215997190170861574) (lf 13087408228) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 10920724719606218145800) (lf 1112492471449255948) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 44535120453701) (lf 7305793435686459179020) (lf 44535120453701) (lf 44535120453701)) (lf 2023603)) (node (node (lf 99516071190661) (lf 1035937878545055816) (lf 99516071190661) (lf 99516071190661)) (node (lf 62125695688745) (lf 990890334647713818) (lf 62125695688745) (lf 62125695688745)) (node (lf 16040714439) (lf 8781370836397368541204) (lf 16040714439) (lf 16040714439)) (lf 17114718399)) (node (node (lf 18143888236565) (lf 1008922874427998292) (lf 18143888236565) (lf 18143888236565)) (node (lf 3825639449) (lf 13288128563) (lf 3825639449) (lf 3825639449)) (node (lf 117661972889752) (lf 8781532972581023940640) (lf 117661972889752) (lf 117661972889752)) (lf 3244331))) (node (node (node (lf 1006706695) (lf 3359091) (lf 1006706695) (lf 1006706695)) (node (lf 106113677910169) (lf 7084387492795500675124) (lf 106113677910169) (lf 106113677910169)) (node (lf 17114325167) (lf 114358336749576) (lf 17114325167) (lf 17114325167)) (lf 1958123)) (node (node (lf 97316511015049) (lf 878300893853155356) (lf 97316511015049) (lf 97316511015049)) (node (lf 7181017123) (lf 693632411363393550) (lf 7181017123) (lf 7181017123)) (node (lf 1646789) (lf 7231790287708884205582) (lf 1646789) (lf 1646789)) (lf 16443416757)) (node (node (lf 10268893319) (lf 783709907710230552) (lf 10268893319) (lf 10268893319)) (node (lf 106114751733905) (lf 990879885126164512) (lf 106114751733905) (lf 106114751733905)) (node (lf 6107603027) (lf 108861583835156) (lf 6107603027) (lf 6107603027)) (lf 3326211)) (node (node (lf 33537050976269) (lf 7822176177757792567324) (lf 33537050976269) (lf 33537050976269)) (node (lf 8254890043) (lf 15972884590) (lf 8254890043) (lf 8254890043)) (node (lf 53332555817045) (lf 107763951239216) (lf 53332555817045) (lf 53332555817045)) (lf 3359035))) (node (node (node (lf 1122313) (lf 3391869) (lf 1122313) (lf 1122313)) (node (lf 1335331) (lf 806232303356608520) (lf 1335331) (lf 1335331)) (node (lf 12953526449) (lf 7231790286609372577804) (lf 12953526449) (lf 12953526449)) (lf 62129856897071)) (node (node (lf 7674566190327676371080) (lf 878300894926897196) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 103915728511117) (lf 16577052686) (lf 103915728511117) (lf 103915728511117)) (node (lf 1925325) (lf 8117360104038119899150) (lf 1925325) (lf 1925325)) (lf 8523833403)) (node (node (lf 88520954929301) (lf 756691608480841758) (lf 88520954929301) (lf 88520954929301)) (node (lf 93091568025198314593337364) (lf 11811577904) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14832804051) (lf 96767358402586) (lf 14832804051) (lf 14832804051)) (lf 3326221)) (node (node (lf 121506840682645) (lf 783712103780696092) (lf 121506840682645) (lf 121506840682645)) (node (lf 33539064438813) (lf 5903597689503081414664) (lf 33539064438813) (lf 33539064438813)) (node (lf 8265136760400524181660) (lf 108864268189756) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3342661)))) (node (node (node (node (lf 1597573) (lf 3359063) (lf 1597573) (lf 1597573)) (node (lf 10551816850382935736334) (lf 85769960849436) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 139101174472861) (lf 8117261021547782684680) (lf 139101174472861) (lf 139101174472861)) (node (lf 7181475939) (lf 8781641079862801956934) (lf 7181475939) (lf 7181475939))) (node (node (lf 147336437276676) (lf 98965711314996) (lf 147336437276676) (lf 147336437276676)) (node (lf 6912598055) (lf 666609714087493644) (lf 6912598055) (lf 6912598055)) (node (lf 1630279) (lf 6936768482219049484300) (lf 1630279) (lf 1630279)) (lf 1007715)) (node (node (lf 29139004497941) (lf 107214866776122) (lf 29139004497941) (lf 29139004497941)) (node (lf 131403384938639) (lf 9932529684) (lf 131403384938639) (lf 131403384938639)) (node (lf 14832738445) (lf 130851414065166) (lf 14832738445) (lf 14832738445)) (lf 16980549853)) (node (node (lf 10404368998033204142098) (lf 837768496401563700) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1564851) (lf 1112503470323793988) (lf 1564851) (lf 1564851)) (node (lf 1108003719927611542) (lf 7674638256163890004000) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3195163))) (node (node (node (lf 4630683653) (lf 3506533) (lf 4630683653) (lf 4630683653)) (node (lf 53328528793629) (lf 7084333445201925619756) (lf 53328528793629) (lf 53328528793629)) (node (lf 8523341883) (lf 8117414143935113560072) (lf 8523341883) (lf 8523341883)) (lf 1884360)) (node (node (lf 96217938927759) (lf 9664815224) (lf 96217938927759) (lf 96217938927759)) (node (lf 11342766217) (lf 1112503466565697548) (lf 11342766217) (lf 11342766217)) (node (lf 13490512069) (lf 8781532961585907662860) (lf 13490512069) (lf 13490512069)) (lf 2007157)) (node (node (lf 7822122132367603810436) (lf 1144024269602144328) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 62126769446953) (lf 1071941381091909658) (lf 62126769446953) (lf 62126769446953)) (node (lf 62128917192777) (lf 8117360107336654782484) (lf 62128917192777) (lf 62128917192777)) (lf 17114603713)) (node (node (lf 15944730714125) (lf 138548129792120) (lf 15944730714125) (lf 15944730714125)) (node (lf 8120705081) (lf 990906275217506384) (lf 8120705081) (lf 8120705081)) (node (lf 6241869907) (lf 8781541979780278698016) (lf 6241869907) (lf 6241869907)) (lf 3440943))) (node (node (node (lf 4764852231) (lf 3506547) (lf 4764852231) (lf 4764852231)) (node (lf 106113677893785) (lf 135800423866400) (lf 106113677893785) (lf 106113677893785)) (node (lf 11806208975238779568176) (lf 130851011411976) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 16980467885)) (node (node (lf 114910844559503) (lf 954848892238331932) (lf 114910844559503) (lf 114910844559503)) (node (lf 1342130966160048162) (lf 846754799298174990) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 14027399305) (lf 8781316789903305113614) (lf 14027399305) (lf 14027399305)) (lf 974951)) (node (node (lf 10671546503) (lf 783712106733486108) (lf 10671546503) (lf 10671546503)) (node (lf 864788446778294416) (lf 16577200160) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 14698586323) (lf 8781587009179482718228) (lf 14698586323) (lf 14698586323)) (lf 3383707)) (node (node (lf 88521223397525) (lf 6420241642551826022428) (lf 88521223397525) (lf 88521223397525)) (node (lf 1126004373065261234) (lf 5682227753418909384712) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 53332555767837) (lf 108863462883376) (lf 53332555767837) (lf 53332555767837)) (lf 3195197))) (node (node (node (lf 9740205152083657170950) (lf 3359103) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1859747) (lf 846751500763291656) (lf 1859747) (lf 1859747)) (node (lf 565315) (lf 8781316788803793485836) (lf 565315) (lf 565315)) (lf 110621361578709332567638062)) (node (node (lf 7674638256168252833928) (lf 94567328940076) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1548461) (lf 720657312225951764) (lf 1548461) (lf 1548461)) (node (lf 1925327) (lf 8117414147233648443406) (lf 1925327) (lf 1925327)) (lf 16980599003)) (node (node (lf 10268893321) (lf 86871083253790) (lf 10268893321) (lf 10268893321)) (node (lf 12685058197) (lf 1112519961656279088) (lf 12685058197) (lf 12685058197)) (node (lf 117112149942421) (lf 103364428267546) (lf 117112149942421) (lf 117112149942421)) (lf 3260687)) (node (node (lf 103914386137229) (lf 8264979100320919928860) (lf 103914386137229) (lf 103914386137229)) (node (lf 68723839311925) (lf 8117206978352254140424) (lf 68723839311925) (lf 68723839311925)) (node (lf 9298167940976408625308) (lf 8781641074365243818044) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 3342663))))) (node (node (node (node (node (lf 286725) (lf 3293515) (lf 286725) (lf 286725)) (node (lf 8117288054694580748428) (lf 9371783744745506291740) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 95509714816837451367415836) (lf 6936642379230459625480) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 15101305041) (lf 8781541999571487998020) (lf 15101305041) (lf 15101305041))) (node (node (lf 110512261177481) (lf 3506559) (lf 110512261177481) (lf 110512261177481)) (node (lf 11611218053) (lf 936823494652878856) (lf 11611218053) (lf 11611218053)) (node (lf 1859779) (lf 7305604284502109274124) (lf 1859779) (lf 1859779)) (lf 1144045712696983726)) (node (node (lf 10134659219) (lf 878304193998700596) (lf 10134659219) (lf 10134659219)) (node (lf 7449485359) (lf 846758101792555028) (lf 7449485359) (lf 7449485359)) (node (lf 1794187) (lf 8117450176030667472910) (lf 1794187) (lf 1794187)) (lf 16846119099)) (node (node (lf 10268876937) (lf 837764098355052588) (lf 10268876937) (lf 10268876937)) (node (lf 516147) (lf 990895278289027123) (lf 516147) (lf 516147)) (node (lf 14295802005) (lf 8781532969282489057306) (lf 14295802005) (lf 14295802005)) (lf 3195157))) (node (node (node (lf 1335435) (lf 3539287) (lf 1335435) (lf 1335435)) (node (lf 105014166282383) (lf 1134992876326748188) (lf 105014166282383) (lf 105014166282383)) (node (lf 9298023808194401697948) (lf 7231844327605877866504) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1892455) (lf 130856648556636) (lf 1892455) (lf 1892455))) (node (node (lf 112711552966797) (lf 107215269789760) (lf 112711552966797) (lf 112711552966797)) (node (lf 15503515783) (lf 1112477078286237708) (lf 15503515783) (lf 15503515783)) (node (lf 98531217821735768159698950) (lf 96766418878476) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 111830139851395718072385586)) (node (node (lf 83418980732527781374738436) (lf 105562445217856) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1071961176731410574) (lf 792718200235491354) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 5436465167) (lf 8117261028144852451348) (lf 5436465167) (lf 5436465167)) (lf 16980549853)) (node (node (lf 120407194837147) (lf 1008908580776837178) (lf 120407194837147) (lf 120407194837147)) (node (lf 2023615) (lf 16577495108) (lf 2023615) (lf 2023615)) (node (lf 14430052505) (lf 8117414157129253093408) (lf 14430052505) (lf 14430052505)) (lf 3277089))) (node (node (node (lf 10000375941) (lf 3506535) (lf 10000375941) (lf 10000375941)) (node (lf 53330676293657) (lf 9371729710346070769708) (lf 53330676293657) (lf 53330676293657)) (node (lf 12953575599) (lf 107761266884616) (lf 12953575599) (lf 12953575599)) (lf 1638568)) (node (node (lf 7600842271574581174410) (lf 900827138058944536) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 1515689) (lf 9396215820) (lf 1515689) (lf 1515689)) (node (lf 114912455614601) (lf 114358605185036) (lf 114912455614601) (lf 114912455614601)) (lf 8389566565)) (node (node (lf 1677910035) (lf 123158389358688) (lf 1677910035) (lf 1677910035)) (node (lf 97318524526737) (lf 846764698862321696) (lf 97318524526737) (lf 97318524526737)) (node (lf 1008921229322191048) (lf 103364025614356) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 17047486656)) (node (node (lf 51131384569883) (lf 6420178592157042720796) (lf 51131384569883) (lf 51131384569883)) (node (lf 12416622745) (lf 1071971068510322768) (lf 12416622745) (lf 12416622745)) (node (lf 14832853203) (lf 8781641058972081029152) (lf 14832853203) (lf 14832853203)) (lf 3309873))) (node (node (node (lf 13355786375) (lf 3449251) (lf 13355786375) (lf 13355786375)) (node (lf 123708011454609) (lf 806222407751811080) (lf 123708011454609) (lf 123708011454609)) (node (lf 106115691323553) (lf 7231763265011608305676) (lf 106115691323553) (lf 106115691323553)) (lf 138554170245292)) (node (node (lf 114909770817677) (lf 85771236081692) (lf 114909770817677) (lf 114909770817677)) (node (lf 4094042157) (lf 891811142040076302) (lf 4094042157) (lf 4094042157)) (node (lf 745539) (lf 84671925010446) (lf 745539) (lf 745539)) (lf 206716307161204)) (node (node (lf 18143619768329) (lf 954848892573876252) (lf 18143619768329) (lf 18143619768329)) (node (lf 417811) (lf 891809487940640816) (lf 417811) (lf 417811)) (node (lf 1744981) (lf 7231844337501482516506) (lf 1744981) (lf 1744981)) (lf 3227913)) (node (node (lf 103914386186389) (lf 7822194192156302082076) (lf 103914386186389) (lf 103914386186389)) (node (lf 35738222026805) (lf 7305541231908302716936) (lf 35738222026805) (lf 35738222026805)) (node (lf 12839492374438441861148) (lf 8781641067768174051376) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 3440961)))) (node (node (node (node (lf 548883) (lf 3244369) (lf 548883) (lf 548883)) (node (lf 8117414157133615890572) (lf 9298113862040845713436) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 103916399599773) (lf 81372987424776) (lf 103916399599773) (lf 103916399599773)) (node (lf 123709890896033) (lf 120959433146436) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 7379454317793297612932) (lf 86871082819614) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 98967590600866) (lf 990866692798906376) (lf 98967590600866) (lf 98967590600866)) (node (lf 11953940559313576148996) (lf 6493974566855176880140) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 62129856716849)) (node (node (lf 14161207443) (lf 98965375451188) (lf 14161207443) (lf 14161207443)) (node (lf 7449468943) (lf 936830091722645524) (lf 7449468943) (lf 7449468943)) (node (lf 14832771277) (lf 8117459183229922230286) (lf 14832771277) (lf 14832771277)) (lf 14020088513050675216444)) (node (node (lf 12416458905) (lf 94567664484396) (lf 12416458905) (lf 12416458905)) (node (lf 974871) (lf 12617932860) (lf 974871) (lf 974871)) (node (lf 9003002017000365523092) (lf 114359544709146) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3375385))) (node (node (node (lf 7158066364012550996100) (lf 3342685) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 720663361889681550) (lf 9372080982320913285148) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 1564735) (lf 87970057289736) (lf 1564735) (lf 1564735)) (lf 16040911075)) (node (node (lf 7527046286980775231620) (lf 123154967126112) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 31339370061833) (lf 846753699786547212) (lf 31339370061833) (lf 31339370061833)) (node (lf 8486466154191170060422) (lf 8117414146134136815628) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 2007251)) (node (node (lf 99516071190675) (lf 954873085252239432) (lf 99516071190675) (lf 99516071190675)) (node (lf 35737416622125) (lf 891797393312735258) (lf 35737416622125) (lf 35737416622125)) (node (lf 14027448519) (lf 7674566191972782178324) (lf 14027448519) (lf 14027448519)) (lf 1720444884832141374)) (node (node (lf 8043618171440365453450) (lf 105562780762176) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9076653869361316282518) (lf 1112503470458011718) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 15101141145) (lf 7674728328156437577760) (lf 15101141145) (lf 15101141145)) (lf 3457321))) (node (node (node (lf 13221666949) (lf 3441009) (lf 13221666949) (lf 13221666949)) (node (lf 10625756967207516209176) (lf 7084387488397454164012) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 12819325087) (lf 108860778528776) (lf 12819325087) (lf 12819325087)) (lf 909419)) (node (node (lf 97316511015053) (lf 878294296783290396) (lf 97316511015053) (lf 97316511015053)) (node (lf 3154485283) (lf 1071933685114978316) (lf 3154485283) (lf 3154485283)) (node (lf 14027399365) (lf 130851279847436) (lf 14027399365) (lf 14027399365)) (lf 7852564533)) (node (node (lf 5838725143) (lf 138547794247780) (lf 5838725143) (lf 5838725143)) (node (lf 106114751766697) (lf 936847139521822752) (lf 106114751766697) (lf 106114751766697)) (node (lf 1008921229322158224) (lf 8781532965983954173972) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3227907)) (node (node (lf 33537319477261) (lf 9371657643955939688476) (lf 33537319477261) (lf 33537319477261)) (node (lf 1531963) (lf 1071977664975962163) (lf 1531963) (lf 1531963)) (node (lf 16846119067) (lf 103365904662576) (lf 16846119067) (lf 16846119067)) (lf 3408183))) (node (node (node (lf 13355901063) (lf 3187075) (lf 13355901063) (lf 13355901063)) (node (lf 8265006124671624773776) (lf 693629112828510216) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 12953559217) (lf 5682263784414951669772) (lf 12953559217) (lf 12953559217)) (lf 62129856929895)) (node (node (lf 114910844559497) (lf 86870747545630) (lf 114910844559497) (lf 114910844559497)) (node (lf 12685025453) (lf 9529876494) (lf 12685025453) (lf 12685025453)) (node (lf 1695949) (lf 7674566188674247294990) (lf 1695949) (lf 1695949)) (lf 8523849851)) (node (node (lf 10330428900450345598996) (lf 85771571626012) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1466515) (lf 990888681219186736) (lf 1466515) (lf 1466515)) (node (lf 51132995510293) (lf 7231916395095520575514) (lf 51132995510293) (lf 51132995510293)) (lf 3244301)) (node (node (lf 121508719730843) (lf 774704905868115996) (lf 121508719730843) (lf 121508719730843)) (node (lf 33539064504365) (lf 8781280757807751200776) (lf 33539064504365) (lf 33539064504365)) (node (lf 139103322218653) (lf 107764756545596) (lf 139103322218653) (lf 139103322218653)) (lf 3195205)))) (node (node (node (node (lf 1138821) (lf 3424597) (lf 1138821) (lf 1138821)) (node (lf 34636831121423) (lf 1008892086491807772) (lf 34636831121423) (lf 34636831121423)) (node (lf 106115557138589) (lf 7231817306008113594376) (lf 106115557138589) (lf 106115557138589)) (node (lf 1843361) (lf 114362497499206) (lf 1843361) (lf 1843361))) (node (node (lf 1171595) (lf 94567664803884) (lf 1171595) (lf 1171595)) (node (lf 98967590600836) (lf 1071955126732570632) (lf 98967590600836) (lf 98967590600836)) (node (lf 918844288368394372) (lf 8117288045344570212364) (lf 918844288368394372) (lf 918844288368394372)) (lf 958547)) (node (node (lf 15944596496403) (lf 900827140340645946) (lf 15944596496403) (lf 15944596496403)) (node (lf 105015240155279) (lf 990873288056397844) (lf 105015240155279) (lf 105015240155279)) (node (lf 1679557) (lf 114358739402766) (lf 1679557) (lf 1679557)) (lf 16980599005)) (node (node (lf 17044376608787) (lf 864786795630952494) (lf 17044376608787) (lf 17044376608787)) (node (lf 1515687) (lf 891820490371940420) (lf 1515687) (lf 1515687)) (node (lf 14430134471) (lf 6936768493214165762080) (lf 14430134471) (lf 14430134471)) (lf 3490073))) (node (node (node (lf 4630585349) (lf 3375461) (lf 4630585349) (lf 4630585349)) (node (lf 855771350710796430) (lf 7822257249148155150376) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8523358271) (lf 96766150443016) (lf 8523358271) (lf 8523358271)) (lf 15503777959)) (node (node (lf 1216014782356905990) (lf 126456924602470) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 11342766217) (lf 882803942651101196) (lf 11342766217) (lf 11342766217)) (node (lf 40136939708425) (lf 7674728317161321299980) (lf 40136939708425) (lf 40136939708425)) (lf 1859795)) (node (node (lf 117110136316053) (lf 109964249923656) (lf 117110136316053) (lf 117110136316053)) (node (lf 62126769446959) (lf 10335182874) (lf 62126769446959) (lf 62126769446959)) (node (lf 13893165199) (lf 6936768486617095995412) (lf 13893165199) (lf 13893165199)) (lf 1148555360443678910)) (node (node (lf 18143888236557) (lf 1135023663994601556) (lf 18143888236557) (lf 18143888236557)) (node (lf 8120639541) (lf 13289021510) (lf 8120639541) (lf 8120639541)) (node (lf 123159665246360) (lf 7674737335355692335136) (lf 123159665246360) (lf 123159665246360)) (lf 3309867))) (node (node (node (lf 4764803079) (lf 3391859) (lf 4764803079) (lf 4764803079)) (node (lf 106113677910161) (lf 954865383637680186) (lf 106113677910161) (lf 106113677910161)) (node (lf 17114325151) (lf 8781587002582412951560) (lf 17114325151) (lf 17114325151)) (lf 1925347)) (node (node (lf 114908697059465) (lf 878307490923020316) (lf 114908697059465) (lf 114908697059465)) (node (lf 7181131821) (lf 806229005224329230) (lf 7181131821) (lf 7181131821)) (node (lf 13490495625) (lf 7305577264003856629774) (lf 13490495625) (lf 13490495625)) (lf 138554908508340)) (node (node (lf 14429659287) (lf 711654512695427100) (lf 14429659287) (lf 14429659287)) (node (lf 864788446912544936) (lf 1112510064977739808) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 5704933395) (lf 8781541973183208931348) (lf 5704933395) (lf 5704933395)) (lf 3514795)) (node (node (lf 51129237020685) (lf 756690506821730332) (lf 51129237020685) (lf 51129237020685)) (node (lf 94905178124558541550665754) (lf 16577839214) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332555816989) (lf 8781532981377116962864) (lf 53332555816989) (lf 53332555816989)) (lf 3391803))) (node (node (node (lf 9740061028098481635332) (lf 3416479) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 319523) (lf 1112477078017802248) (lf 319523) (lf 319523)) (node (lf 12953526433) (lf 7674512144379207122956) (lf 12953526433) (lf 12953526433)) (lf 69826572574767)) (node (node (lf 7674638247921714299016) (lf 878304193461829676) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 12685025453) (lf 1071955127135223822) (lf 12685025453) (lf 12685025453)) (node (lf 1679499) (lf 96766553096206) (lf 1679499) (lf 1679499)) (lf 8255266875)) (node (node (lf 84122774184073) (lf 774706006990356510) (lf 84122774184073) (lf 84122774184073)) (node (lf 11363716797751741530132) (lf 12013928496) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 14295916741) (lf 7231970438291049119770) (lf 14295916741) (lf 14295916741)) (lf 3162383)) (node (node (lf 103914654638221) (lf 783712105122873372) (lf 103914654638221) (lf 103914654638221)) (node (lf 68723570860061) (lf 6936615357632695353352) (lf 68723570860061) (lf 68723570860061)) (node (lf 9298167940976811344028) (lf 8781541995173441486908) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 3162439)))) (node (node (node (node (lf 1204359) (lf 3408215) (lf 1204359) (lf 1204359)) (node (lf 88521357615255) (lf 1134992876326649884) (lf 88521357615255) (lf 88521357615255)) (node (lf 139100905971869) (lf 84671522357256) (lf 139100905971869) (lf 139100905971869)) (node (lf 6778806307) (lf 130855172161606) (lf 6778806307) (lf 6778806307))) (node (node (lf 147337511018500) (lf 107214464483380) (lf 147337511018500) (lf 147337511018500)) (node (lf 11745435815) (lf 806225706555179020) (lf 11745435815) (lf 11745435815)) (node (lf 98531217821735768226848834) (lf 7231916387398939181068) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 1007667)) (node (node (lf 46731190542357) (lf 1144021520219095098) (lf 46731190542357) (lf 46731190542357)) (node (lf 131404458745999) (lf 12013699092) (lf 131404458745999) (lf 131404458745999)) (node (lf 1679501) (lf 6936669407425293664276) (lf 1679501) (lf 1679501)) (lf 16980549821)) (node (node (lf 10404369013426501156891) (lf 864790094165835828) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1466535) (lf 990899676335603763) (lf 1466535) (lf 1466535)) (node (lf 15101255893) (lf 8117360113933724549152) (lf 15101255893) (lf 15101255893)) (lf 3277083))) (node (node (node (lf 9463472261) (lf 3539301) (lf 9463472261) (lf 9463472261)) (node (lf 53328528793625) (lf 7822203208151649861676) (lf 53328528793625) (lf 53328528793625)) (node (lf 4228243487) (lf 103363220307976) (lf 4228243487) (lf 4228243487)) (lf 1884328)) (node (node (lf 113810124972175) (lf 13087408248) (lf 113810124972175) (lf 113810124972175)) (node (lf 12416589993) (lf 990890333708189708) (lf 12416589993) (lf 12416589993)) (node (lf 13490512069) (lf 8117459182130410602508) (lf 13490512069) (lf 13490512069)) (lf 8389599349)) (node (node (lf 7822230220957885309074) (lf 1008922877850550356) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 11215908654132681343016) (lf 792721498770374688) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1513262256791076936) (lf 96766955749396) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 16980385985)) (node (node (lf 33537051025429) (lf 6346382606463792283672) (lf 33537051025429) (lf 33537051025429)) (node (lf 3825541145) (lf 13959299123) (lf 3825541145) (lf 3825541145)) (node (lf 8255152219) (lf 8117504229121800667168) (lf 8255152219) (lf 8255152219)) (lf 3457327))) (node (node (node (lf 79187223900077411688054791) (lf 3252619) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 106113677893777) (lf 135802302988339) (lf 106113677893777) (lf 106113677893777)) (node (lf 11806208975238779568160) (lf 5460875833932270125068) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 16980222125)) (node (node (lf 88520417976457) (lf 954870333855924252) (lf 88520417976457) (lf 88520417976457)) (node (lf 1342130966965370924) (lf 846775145766289422) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 14027399305) (lf 6493947546356924235790) (lf 14027399305) (lf 14027399305)) (lf 974935)) (node (node (lf 14429642887) (lf 810733704497758236) (lf 14429642887) (lf 14429642887)) (node (lf 1466419) (lf 1071944679626792992) (lf 1466419) (lf 1466419)) (node (lf 14698602707) (lf 120956211920916) (lf 14698602707) (lf 14698602707)) (lf 3424519)) (node (node (lf 88521223397517) (lf 6641602571436743295004) (lf 88521223397517) (lf 88521223397517)) (node (lf 9224227824150620029082) (lf 5903588682303826657288) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 68725987057693) (lf 8117504237917893689392) (lf 68725987057693) (lf 68725987057693)) (lf 3277117))) (node (node (node (lf 9740205152083657170948) (lf 3383707) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 11611218083) (lf 846775145363636232) (lf 11611218083) (lf 11611218083)) (node (lf 581699) (lf 5903651734897633214476) (lf 581699) (lf 581699)) (lf 110621361578709332299202606)) (node (node (lf 1204243) (lf 878300895061114926) (lf 1204243) (lf 1204243)) (node (lf 1417357) (lf 792714901700608020) (lf 1417357) (lf 1417357)) (node (lf 1695883) (lf 103363622961166) (lf 1695883) (lf 1695883)) (lf 16980598971)) (node (node (lf 88520954912905) (lf 774711504548495400) (lf 88520954912905) (lf 88520954912905)) (node (lf 16443154581) (lf 882808893070671932) (lf 16443154581) (lf 16443154581)) (node (lf 14832804037) (lf 7305793443383040573466) (lf 14832804037) (lf 14832804037)) (lf 3293455)) (node (node (lf 121506572181645) (lf 837755299309240348) (lf 121506572181645) (lf 121506572181645)) (node (lf 35738221912093) (lf 78074452492296) (lf 35738221912093) (lf 35738221912093)) (node (lf 1843297) (lf 130854501072956) (lf 1843297) (lf 1843297)) (lf 3162443))))) (node (node (node (node (node (lf 155655) (lf 3342667) (lf 155655) (lf 155655)) (node (lf 8117414157133615939732) (lf 8265096193911231774748) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 95509714830349899516968988) (lf 7231790284410349322248) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1843421) (lf 8117504248913009967172) (lf 1843421) (lf 1843421))) (node (node (lf 6198790635083801870468) (lf 3539327) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 12148088965) (lf 936847137911209992) (lf 12148088965) (lf 12148088965)) (node (lf 1613893) (lf 7674539165976971395084) (lf 1613893) (lf 1613893)) (lf 1076488969238724782)) (node (node (lf 10403094675) (lf 878307492533633076) (lf 10403094675) (lf 10403094675)) (node (lf 61026184060943) (lf 1112496870032703508) (lf 61026184060943) (lf 61026184060943)) (node (lf 1925259) (lf 107761669537806) (lf 1925259) (lf 1925259)) (lf 2072701)) (node (node (lf 12416393365) (lf 864785696119324716) (lf 12416393365) (lf 12416393365)) (node (lf 417831) (lf 990895280101228604) (lf 417831) (lf 417831)) (node (lf 16443416725) (lf 7674737332057157451802) (lf 16443416725) (lf 16443416725)) (lf 3227925))) (node (node (node (lf 1335443) (lf 3178845) (lf 1335443) (lf 1335443)) (node (lf 87421577519247) (lf 1144000075715706908) (lf 87421577519247) (lf 87421577519247)) (node (lf 9298023808194401632412) (lf 7305631303900850290696) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 61029808365639)) (node (node (lf 7526974222789667537028) (lf 109964250185800) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8486285992611741450374) (lf 792710503654096908) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8486466157489772093634) (lf 8781442889593360089100) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 2023669)) (node (node (lf 83418980840616371656237074) (lf 107215269429312) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 1071961176664227982) (lf 846761396367941658) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7449731143) (lf 84672327663636) (lf 7449731143) (lf 7449731143)) (lf 16980549821)) (node (node (lf 6862900449933387776138) (lf 102264245878842) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1368215) (lf 936857579513495603) (lf 1368215) (lf 1368215)) (node (lf 15101239497) (lf 103364830920736) (lf 15101239497) (lf 15101239497)) (lf 3375401))) (node (node (node (lf 1155205) (lf 3211631) (lf 1155205) (lf 1155205)) (node (lf 10625612834976808796184) (lf 6862999537914772619308) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 12953575583) (lf 8781532959386884407304) (lf 12953575583) (lf 12953575583)) (lf 1925227)) (node (node (lf 7600842271574514024582) (lf 954870333587488792) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1384585) (lf 16577036300) (lf 1384585) (lf 1384585)) (node (lf 1646791) (lf 8781587004781436207116) (lf 1646791) (lf 1646791)) (lf 8389566549)) (node (node (lf 2080579607) (lf 9329049700) (lf 2080579607) (lf 2080579607)) (node (lf 106114751783081) (lf 1112492472791433248) (lf 106114751783081) (lf 106114751783081)) (node (lf 8265082710607389065360) (lf 7674728321559367811092) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 16913268928)) (node (node (lf 18143888187405) (lf 6641539521041959993372) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953526441) (lf 1112519963803762768) (lf 12953526441) (lf 12953526441)) (node (lf 16846135515) (lf 130852622024736) (lf 16846135515) (lf 16846135515)) (lf 3391797))) (node (node (node (lf 10134610055) (lf 3473785) (lf 10134610055) (lf 10134610055)) (node (lf 7084274890716363292816) (lf 666607515064238088) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 12953575601) (lf 8117206980551277395980) (lf 12953575601) (lf 12953575601)) (lf 138554170245292)) (node (node (lf 114910844559501) (lf 107212853674012) (lf 114910844559501) (lf 114910844559501)) (node (lf 3288702989) (lf 936826793187762190) (lf 3288702989) (lf 3288702989)) (node (lf 876611) (lf 8781343811501069385742) (lf 876611) (lf 876611)) (lf 1693419988264583224)) (node (node (lf 18143619751945) (lf 963856091828633628) (lf 18143619751945) (lf 18143619751945)) (node (lf 1482931) (lf 891811144321777712) (lf 1482931) (lf 1482931)) (node (lf 51132995625029) (lf 7674566195271317061658) (lf 51132995625029) (lf 51132995625029)) (lf 3326217)) (node (node (lf 121506572230805) (lf 8264916049926136627228) (lf 121506572230805) (lf 121506572230805)) (node (lf 35738222026797) (lf 7674476113383164837896) (lf 35738222026797) (lf 35738222026797)) (node (lf 12839492372788973043740) (lf 130853695766576) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 3522881)))) (node (node (node (node (lf 548899) (lf 3293521) (lf 548899) (lf 548899)) (node (lf 1302559) (lf 9371900838335818137628) (lf 1302559) (lf 1302559)) (node (lf 139100906021037) (lf 8781316786604770230280) (lf 139100906021037) (lf 139100906021037)) (node (lf 15101304993) (lf 8781641078763290329156) (lf 15101304993) (lf 15101304993))) (node (node (lf 7379454317793767399558) (lf 107212988088350) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 94569275605124) (lf 9127223304) (lf 94569275605124) (lf 94569275605124)) (node (lf 11953940565910645915652) (lf 6936696424625011425292) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 202317723713616)) (node (node (lf 14161240211) (lf 107214464122932) (lf 14161240211) (lf 14161240211)) (node (lf 61026049777679) (lf 936847138716516372) (lf 61026049777679) (lf 61026049777679)) (node (lf 1712333) (lf 108861181181966) (lf 1712333) (lf 1712333)) (lf 2072827)) (node (node (lf 12416393353) (lf 94567664582700) (lf 12416393353) (lf 12416393353)) (node (lf 93696104730989123072213014) (lf 12617441340) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1761367) (lf 120956614574106) (lf 1761367) (lf 1761367)) (lf 3408153))) (node (node (node (lf 1089541) (lf 3318163) (lf 1089541) (lf 1089541)) (node (lf 855771900802187414) (lf 7822176178857304195102) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 4362592315) (lf 8781370829800298774536) (lf 4362592315) (lf 4362592315)) (lf 15504007367)) (node (node (lf 1171471) (lf 123158389719136) (lf 1171471) (lf 1171471)) (node (lf 1333096279248805926) (lf 846775145632071692) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 8486466157489704943750) (lf 103363488743436) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 2007219)) (node (node (lf 99516339658901) (lf 963880284506996808) (lf 99516339658901) (lf 99516339658901)) (node (lf 62125695688749) (lf 936833390257528858) (lf 62125695688749) (lf 62125695688749)) (node (lf 16040730831) (lf 8117288049742616723476) (lf 16040730831) (lf 16040730831)) (lf 1720444884563640382)) (node (node (lf 8043618172539877081226) (lf 105562780860480) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4362543157) (lf 990900775847247923) (lf 4362543157) (lf 4362543157)) (node (lf 123159665344712) (lf 8117450185926272122912) (lf 123159665344712) (lf 123159665344712)) (lf 3162411))) (node (node (node (lf 1613957) (lf 3457393) (lf 1613957) (lf 1613957)) (node (lf 88521357631633) (lf 9297996777246626889772) (lf 88521357631633) (lf 88521357631633)) (node (lf 17114325179) (lf 8781541966586139164680) (lf 17114325179) (lf 17114325179)) (lf 876643)) (node (node (lf 114908697059469) (lf 783712106397941788) (lf 114908697059469) (lf 114908697059469)) (node (lf 3959808045) (lf 666610813599121422) (lf 3959808045) (lf 3959808045)) (node (lf 14027399365) (lf 6493920524759159963662) (lf 14027399365) (lf 14027399365)) (lf 16980549845)) (node (node (lf 10268893331) (lf 139647305891940) (lf 10268893331) (lf 10268893331)) (node (lf 97318390276241) (lf 936836691409895456) (lf 97318390276241) (lf 97318390276241)) (node (lf 1008921229187940496) (lf 7674737328758622568468) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3252619)) (node (node (lf 51129505521677) (lf 6346436651858344083484) (lf 51129505521677) (lf 51129505521677)) (node (lf 4228358203) (lf 15972810803) (lf 4228358203) (lf 4228358203)) (node (lf 1126020867820241050) (lf 8781496952580097933360) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3424567))) (node (node (node (lf 13356032135) (lf 3219847) (lf 13356032135) (lf 13356032135)) (node (lf 8265006124671624741008) (lf 806229004821676040) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 12953559201) (lf 5903624713299868942348) (lf 12953559201) (lf 12953559201)) (lf 62129856929839)) (node (node (lf 114910844690577) (lf 900827139132686376) (lf 114910844690577) (lf 114910844690577)) (node (lf 11879686285) (lf 12013649934) (lf 11879686285) (lf 11879686285)) (node (lf 1679555) (lf 87970459942926) (lf 1679555) (lf 1679555)) (lf 8389615675)) (node (node (lf 10330428896601853558792) (lf 1134992877669023772) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1482805) (lf 990890336124108848) (lf 1482805) (lf 1482805)) (node (lf 64327135043605) (lf 7674638252865355120666) (lf 64327135043605) (lf 64327135043605)) (lf 3260685)) (node (node (lf 88521223348365) (lf 7084333436405832597532) (lf 88521223348365) (lf 88521223348365)) (node (lf 33539064504349) (lf 5460875831733246869512) (lf 33539064504349) (lf 33539064504349)) (node (lf 139103053717661) (lf 8781532987974186729532) (lf 139103053717661) (lf 139103053717661)) (lf 3227973)))) (node (node (node (node (lf 1204357) (lf 3473749) (lf 1204357) (lf 1204357)) (node (lf 34636696870927) (lf 9371954881531346681884) (lf 34636696870927) (lf 34636696870927)) (node (lf 139101174472885) (lf 7305604282303086018568) (lf 139101174472885) (lf 139101174472885)) (node (lf 15101206689) (lf 8781587036667273412678) (lf 15101206689) (lf 15101206689))) (node (node (lf 1269899) (lf 107213927612460) (lf 1269899) (lf 1269899)) (node (lf 3154452519) (lf 806222408020246540) (lf 3154452519) (lf 3154452519)) (node (lf 954873085387358340) (lf 87970325725196) (lf 954873085387358340) (lf 954873085387358340)) (lf 958515)) (node (node (lf 46730922074131) (lf 954870335869190202) (lf 46730922074131) (lf 46730922074131)) (node (lf 131404458762415) (lf 990890334245060628) (lf 131404458762415) (lf 131404458762415)) (node (lf 13758931085) (lf 120955809267726) (lf 13758931085) (lf 13758931085)) (lf 16980598973)) (node (node (lf 32437673631771) (lf 900815592649981998) (lf 32437673631771) (lf 32437673631771)) (node (lf 1515671) (lf 1112497972765573188) (lf 1515671) (lf 1515671)) (node (lf 14430134423) (lf 7231916398394055458848) (lf 14430134423) (lf 14430134423)) (lf 3522841))) (node (node (node (lf 1409392645) (lf 3391845) (lf 1409392645) (lf 1409392645)) (node (lf 1318945) (lf 6641611587432091074604) (lf 1318945) (lf 1318945)) (node (lf 4228341807) (lf 7231970428395444469768) (lf 4228341807) (lf 4228341807)) (lf 9076870067985174806694)) (node (node (lf 1216014783430647814) (lf 9664815216) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 1384615) (lf 891811141905858572) (lf 1384615) (lf 1384615)) (node (lf 44535120453641) (lf 8117450174931155845132) (lf 44535120453641) (lf 44535120453641)) (lf 1728691)) (node (node (lf 117110136348821) (lf 109964249989192) (lf 117110136348821) (lf 117110136348821)) (node (lf 62125695672361) (lf 12013748250) (lf 62125695672361) (lf 62125695672361)) (node (lf 16040714383) (lf 7231916391796985692180) (lf 16040714383) (lf 16040714383)) (lf 17114833121)) (node (node (lf 33537319477275) (lf 1135030261064368224) (lf 33537319477275) (lf 33537319477275)) (node (lf 4362543145) (lf 1112519963132674118) (lf 4362543145) (lf 4362543145)) (node (lf 123159531028632) (lf 8117459193125526880288) (lf 123159531028632) (lf 123159531028632)) (lf 3326251))) (node (node (node (lf 1543626759) (lf 3424627) (lf 1543626759) (lf 1543626759)) (node (lf 123705863954577) (lf 135800021213210) (lf 123705863954577) (lf 123705863954577)) (node (lf 1581121) (lf 120955406614536) (lf 1581121) (lf 1581121)) (lf 2056427)) (node (node (lf 97317584773263) (lf 900805696709787676) (lf 97317584773263) (lf 97317584773263)) (node (lf 7181131811) (lf 720654009127665678) (lf 7181131811) (lf 7181131811)) (node (lf 13490495625) (lf 8117234003248553295886) (lf 13490495625) (lf 13490495625)) (lf 991351)) (node (node (lf 10671546515) (lf 756690508969213980) (lf 10671546515) (lf 10671546515)) (node (lf 797232803100295312) (lf 10737836064) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 6107619411) (lf 8117504222524730900500) (lf 6107619411) (lf 6107619411)) (lf 3547567)) (node (node (lf 51131384569877) (lf 756690507358601244) (lf 51131384569877) (lf 51131384569877)) (node (lf 138001394393243) (lf 5239505895649074839560) (lf 138001394393243) (lf 138001394393243)) (node (lf 51133398294557) (lf 7674737344151785357360) (lf 51133398294557) (lf 51133398294557)) (lf 3522875))) (node (node (node (lf 9740205143286557491204) (lf 3441021) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 811043) (lf 792708304630841352) (lf 811043) (lf 811043)) (node (lf 12953460897) (lf 8117234002149041668108) (lf 12953460897) (lf 12953460897)) (lf 69826438291503)) (node (node (lf 7674638256168252850316) (lf 878307491996762156) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 11879686285) (lf 806229005626982420) (lf 11879686285) (lf 11879686285)) (node (lf 1695939) (lf 7231970431693979353102) (lf 1695939) (lf 1695939)) (lf 17114833147)) (node (node (lf 10268893333) (lf 783713206245113886) (lf 10268893333) (lf 10268893333)) (node (lf 12416622741) (lf 11812134960) (lf 12416622741) (lf 12416622741)) (node (lf 14295916693) (lf 7305757414586021543962) (lf 14295916693) (lf 14295916693)) (lf 3211535)) (node (node (lf 121506840682637) (lf 9297942725255005323292) (lf 121506840682637) (lf 121506840682637)) (node (lf 35738221977645) (lf 7231763262812585050120) (lf 35738221977645) (lf 35738221977645)) (node (lf 9298167940976811278492) (lf 114361826410556) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 3211591)))) (node (node (node (node (lf 1335431) (lf 3424599) (lf 1335431) (lf 1335431)) (node (lf 88521357615247) (lf 1144000075715608604) (lf 88521357615247) (lf 88521357615247)) (node (lf 139100905906333) (lf 8781343808202534502408) (lf 139100905906333) (lf 139100905906333)) (node (lf 15504007331) (lf 120960238452816) (lf 15504007331) (lf 15504007331))) (node (node (lf 147337511141389) (lf 102264246198330) (lf 147337511141389) (lf 147337511141389)) (node (lf 15503532199) (lf 666609718650896396) (lf 15503532199) (lf 15503532199)) (node (lf 98530627489893313900199942) (lf 7305703363693911605260) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 811091)) (node (node (lf 46732801155093) (lf 900827140743299136) (lf 46732801155093) (lf 46732801155093)) (node (lf 855780697969049742) (lf 1071938082557026324) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1695823) (lf 7231817312605183361044) (lf 1695823) (lf 1695823)) (lf 2072797)) (node (node (lf 10404369013426366930962) (lf 1135006071808557108) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 1466519) (lf 990899682174271556) (lf 1466519) (lf 1466519)) (node (lf 14430150857) (lf 96767761055776) (lf 14430150857) (lf 14430150857)) (lf 3293467))) (node (node (node (lf 10000343173) (lf 3359079) (lf 10000343173) (lf 10000343173)) (node (lf 53330676293663) (lf 8264925065921484406828) (lf 53330676293663) (lf 53330676293663)) (node (lf 8523341871) (lf 7305793433487435923464) (lf 8523341871) (lf 8523341871)) (lf 15436677288)) (node (node (lf 6420178585566483398790) (lf 139651064135806) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 11879653513) (lf 1112510063635562508) (lf 11879653513) (lf 11879653513)) (node (lf 110514274869385) (lf 108861046964236) (lf 110514274869385) (lf 110514274869385)) (lf 8121131109)) (node (node (lf 7822230218758660702340) (lf 116557561495636) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11216124826914795126824) (lf 792721503333777440) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1513271052884099144) (lf 7231970434992514236436) (lf 1513271052884099144) (lf 1513271052884099144)) (lf 17047716064)) (node (node (lf 51129237069845) (lf 6420241640352802766872) (lf 51129237069845) (lf 51129237069845)) (node (lf 8120639529) (lf 13960110160) (lf 8120639529) (lf 8120639529)) (node (lf 6241869851) (lf 114359947362336) (lf 6241869851) (lf 6241869851)) (lf 3178801))) (node (node (node (lf 9597689991) (lf 3375481) (lf 9597689991) (lf 9597689991)) (node (lf 123705863938193) (lf 2023475) (lf 123705863938193) (lf 123705863938193)) (node (lf 11806208975238779502624) (lf 5903597691702104670220) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 16913350860)) (node (node (lf 97316510998665) (lf 85771235917852) (lf 97316510998665) (lf 97316510998665)) (node (lf 1342130966965354530) (lf 1112492471583473678) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 1646729) (lf 7231817309306648477710) (lf 1646729) (lf 1646729)) (lf 2089207)) (node (node (lf 7895918115861830975622) (lf 837755302262030364) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 434227) (lf 846773490995847216) (lf 434227) (lf 434227)) (node (lf 14430134419) (lf 8781641052375011262484) (lf 14430134419) (lf 14430134419)) (lf 3490055)) (node (node (lf 103914654638235) (lf 6862963500321660567580) (lf 103914654638235) (lf 103914654638235)) (node (lf 1126003273486450842) (lf 6493884492663606050824) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 68725718556701) (lf 114361021104176) (lf 68725718556701) (lf 68725718556701)) (lf 3309885))) (node (node (node (lf 92918464454789) (lf 3408255) (lf 92918464454789) (lf 92918464454789)) (node (lf 12148088995) (lf 882803942382665736) (lf 12148088995) (lf 12148088995)) (node (lf 1614019) (lf 6493947545257412608012) (lf 1614019) (lf 1614019)) (lf 140203773452495)) (node (node (lf 1812111379) (lf 837765197531136046) (lf 1812111379) (lf 1812111379)) (node (lf 12684992653) (lf 806241100255068180) (lf 12684992653) (lf 12684992653)) (node (lf 1794243) (lf 8781496933888400261134) (lf 1794243) (lf 1794243)) (lf 17114816747)) (node (node (lf 101715631349909) (lf 837761899331797032) (lf 101715631349909) (lf 101715631349909)) (node (lf 9002857885867424759956) (lf 891816085010481203) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16443482325) (lf 7674728324857902694426) (lf 16443482325) (lf 16443482325)) (lf 3326223)) (node (node (lf 121508719730837) (lf 837755300114546716) (lf 121508719730837) (lf 121508719730837)) (node (lf 33538661785629) (lf 5682263782215928414216) (lf 33538661785629) (lf 33538661785629)) (node (lf 53332555735073) (lf 7674737355146901635140) (lf 53332555735073) (lf 53332555735073)) (lf 3195211))))))
set_option maxRecDepth 524288 in
private def p27493 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3dc606e8f7080c7018c1d64f739ee604ea7bacef500ee3a561de8e949ee700740434f718126146c0fb803d014d3dae25980391ed614fa7b6c0311ed93dbe03b87678fc21d9a7b6cf671ed7202c7b4c76b01353d9e25b853e9ecb062c048c2cb011f023c00980909ec711fc289857d009e124a7b0c50d0c16152a7afc0551de9395e26c85b48f9b0e3c3528e570f990a5616283ac851b0a5400c828c81870254034831b01853d7611383ac8b8b171435c4f5b8016067a7acc00900e93c8679085271c453d5e26f80889e6b3d5c0e68f349eaf324c0e08d669eab1d443cf47d1871e1fa43e8479b90de1e6a7a9c027027d3d4644088630dc93d3e2bb85870d713d3602082c705293ace23f851309ae010c7594f4b88fe142c2494f499ac6323c64081b91959358e6b181b5039e35e26b1cda50386358a7a3c7630ed721bc3b54f458c1615127a1c4830a113d0623f804f092938ee1b48e3a909309543a2482b905621243f84c8b9e8233240e28c8a9e8307040ec8d8e9dff087c77f4e659cca0d0279fc733063a1a226b4c4471e7e08ca63ecc7d039a06dc0e88c8898fb35a40ec81c518f935a664a81c11ad10f761b483dc9e7f0e5c23c484390ca210a42ac8550d493cf60cf800b05bd3cee0a8845104553ce600f828e9e6f007c1454f35836e321a3c2c829101501f6437878480f701f4000807a9e6713642db4f3189b21532797c1290f0f21743c34f2d81fe067a418c86310611e663cc886d0fd5207e432881e87b70da41ed4f2b80be00f4064808a9e53172430385f69e4f11641254f259de21d1a791c29106ee0eb2790ce1510a7148c70e481390a6204a78fc36f05253c76286860d0a8d3c6e0b0813a9e2314343068f109e330c0c4c04f178d9e1ae278ac6fd07b53c4e24286b89e23136c2a347db90de1f6a787c3c908f11ebe20187af10da1f62786c377027d3c2e2708eb69e1305f40444f078a1a18342a547dd90921f723b9c7e10ee53c162be85f28f4b21243d2482990de20a2781c05f01f538de23f8e369e03025c77fc1071ced3bf604a805f01a2030277dc03101393be631886869def06ec75b4ef5806201e2758c1b51dc603fc758479d90921e72389c7130e3a1ae2779c1810b0a041c026813a9de311a423a83ac9ddf13bc27a8eed86da0dac0164eeb8c6212f425547c5905e1f12774c811105a14f427085e29d5b00e47564ee78046005c28e80ac9dcb0134289858909253b8e01b81c701353b86111822507593b7e14c8e289dbb145c05644978086135424b4edb8dda1b6433a872a9db30d9c09783c506fd3b5e30a87469dab01dc3bac77510da1d82769c18104e1201e40384ea9da31fb44054ecf80723b3604e8ecb8a7a3b263b987e110213b1e30485f69d8b02743b680790ecb21743b24ec38a0e13d432f4ec18aca17c2747c09501263afc07b487b9d1e21ea75fc4f5012613f404a85450a96136c07843d586c2065c1ea4ebd86c20f5275dc0f711453ae643e887a9d6f03fc0cd4eb59d5602723f6c86f0fd93ace2be84929d63066c757ce410ed13ab604d848b1d571dcc3f087f29d531fe442e877891ff391405a47d390fa1f4a218c42f086223fa374c6d70dd13a9e228831e9037053440d4ea5812e3a8e2058e749d43008c00a818102750dce6958c73036a347a118c23106e53a7e26c85449d0f0d7c3618e869d3b15cc35c4e878dae0ed47434e9b830204e274cc4530d0d3a5e09a85f290371b5c3608e3d0dce3a3c40d4e95855e39561c78e550f4d39b610c838f1cda1e8a3e4c1d719111d5e3ab87c886e70d7c1b94e9390ea204a748c367082e0f0c368837e9d1f21f442f42b39d160aca3d6c8510f593a3604b8095045921a63f2886390ca218a3aac75510d13a2e3d6885110cd3a261b383c306fd3a1e373837104631f1c430422d845a0e8c1184e859a3a070c6a147e78eae1f9a741c6050be51e46432879090a721d43c7475b8eb6214c3524e8197ca1e323e3c8750f8d1f2e3ad87cb071d1eae43287aa907f21f441f4e7f82da0e3c72a878c909f21444274e7d831602323cac4b315051d563aa87949cf706140464be590fa206a192cbe717c612cc5f2432386460e841924e798c1206040f98270854f09e4153478990921e2273bc5c9035139d61b486fd07bd0f661b483d89ce731a468b81d919f911ce0f78093008a029a233c47308ce0eb2738c09305fa147402380a88fdf21743f74e6f8a3601140fe80a69c6f012471b4e6d90ca1f3a255c481095539ae04980490a2e02a2734c2ef01511ef636c843f0e5e0c4444188510f79399e04a80c29ccb1dac43787c09cc721b43d7474f813a1db43a787ef091939863b787b5909220aa3a8c7510f69397e32985088f6321bc3d84e5d860e02da72dc64d060a0b6a72cc5910d4a207472bc87510a91fd643687f49cab21f43e54e53888a0c9a728c2bf0115393e0b382489c9b1ebc43687689c97016c05b4e498a1e14bc2a44e4789c60b6a722c7691c8721b43ba4e4190da1e6271fc79b10de1dda2a7c531018515362a684ed0a9d38f62a885909c77113c38083dc9c7314dc0634e378a2e125271ac433047e1182719c6df0d0238c615186369c5f166c0aa85b69c5b186431142598146096410642b985920ae41d64e2b875e0f9422d4e298c3218aa713c27d050a00b2372c6d70dc9) (q (ReplayFast.packedGroup 6 0x417e28e82fd008e02b27c6c6531f19417628e80e305ee02aa82dc7890edd411e01c9046a0b314547cb5051a0a2392a048c0e901213d5e0208f56a0af025c083813904fe00b282ac1390da604ea77ec0d10a6e030c7708efc9f4314dc7d050539d561232828c7770ed60272827c657209b195435c504b89420c04824c6250d0d411e714809ca08b0b9c77d504385ce40b477d45c5812a14dc32985c4a08311fc28a8508a07f19343c0503d8aca18242f9503b809604ea81cc5151e8140de3298ef8a06b009c147503385821912754cf7f06fd050e2508ea91c9504f60a180170279171631685c4a06300c43bb902f8ed63d0e173809c9083172c35c47158c320a6431586cb1082200431145c58a32197c39287150b8a3d0c35c502da0461da2815c21f1f6940a617882c1204f012c1478027027540962258832a04719343ac50218ece3d7a80ad01501353dbe7b787faa03f3d1c04d501d8ca6406e1788662a03307542b68eaca02f0ef4311816d0f2e20f280ac76d0eca01da809c7691c863fba714ce290ed13e160278f84a02315b4092500f9c8a392a806c7190d71402e28c90098e3e197a715c7710ed21d447218e2a897f145425f8f96a00f15b4245500590fa400e3bb876b013d40062698e369fff038c17b8e6a9e2f120428a84bd0a1212ac25484910cbe18bc2ac86fb1e2d3ff6383865e9ff7398c7fcc7690141126602784989fef1d1c3a286f70e69093e733824f018d113e22787010e693fd638f87469fe7188c41787fc9fe3391c7cd4fef8a563e727f6c4ed1fd713ec3314fe9809a3eea7f3ce4d05b53f9677080c1018a019c18a83ac9fc7030403383ac9f77161424c479d8a563eea275c79d09d53f8623d8055096a1d4c3f9848a9fbf194c3314fdd9f22122a7edcfd11fb3195c32a8fd78aea160c35c4fd58b7e067a7e9c77301351356021858509a93f4628a86629f9f012428b8fcd897a12527e5c6150b6d3f2607f81bf0335055e0ab815b00593f1e72180b48ef71e743bd80b49f07012428d8f829f8b18c42534fc38fd616fc3ac44d589aa124a7e0c06500593efe25a848a9f7b1edc4034fbb80a63972316c27b0c593ee630a85b49f6f20144204fb583b63e927d9c4f90e0a031418a83da9f630c040634faf8b7e06727d6c1d5006e02827d5c1db1ed93e4e0258f929f4f39042df8fa703353ea672085bf033e3e9e00687589e5b16fc7964fa5820e06a27d1c03101351626289804d0b1212627d0c0d70632399a77cc5331df105fe02980b482e705cc0bf83ac8c5b18b43104f9f81ae0c6429b80c49f3b014c18680b69f37014c05b4f758a6a01ac0634f6d820e04ea7b3c5b90f013cfe163808c9e431c0422783da9e2b0c1c7254eff800e02d2775c02702713b7e26384aa9d3f18c42554e698a6a01ac0604e3d80a61da4717ce43016d38ae05b800905b538a6721887d8606392a43ac05310e70c0c05b486f80623dd23a7c0390e9d21b63718e2e90cb14847b6485d8a423d9a42dc5371e7d21663088e9e90af1b6c76f4855812639a2429c6db1c5118ae36d862a891711ec245448f88f6123a246c47b0919164636e859090a31b7471e46e78dae1b9a2c9c6dd0b251cb636c872c8e5f1b64397472b8db21caa252c47d0949127623e849c894711f425144a188fa12821b8c35f06e10dd61af8374893f11f424f4839885e38aa41bc1db1dfd20ce1b48f14902b3c8429088528fd314cc77547d78fd21f5a3cbc7e90f2d1ffe43287fe871f21941c7475d90ca1d723f0c86510291d4e3f087528f6f1f843db47a18fc21e823c5c7e10f151dfe3f0877e8f0321bc3c0401190de00423a5c8330e95208e4198822903320cc40c482f90a220e2402c87510a9200e43a8872900321d441b47d590ea1f52081c87d0205017643e805c8fbf20bc3ef474d90ba1d323fcc85d0ff11d6643687588e9321b43a446a590b61a923ffc8570d491ff642c86a489d7200c27547cf900213aa3c0c7ff09d51d7e40284ea8eb31ff4275438f8f9e0e3a081c781020501763ac805c8ebb1d7402e474b8ebe0172008c74b00211d4e3a980108e9b1d3400847498e9200427ccc1dd014e13c40d44e4b8a52392a7cbc0430929125e23f84969dbb024c76e4edb887e3b6a73bc0971ced06ae04b81aa834f025c0d341ad812e06b20d7c097035d12be24084ae894f120425340bf812a02fa71cc0951c71031e04a80c687c30da41f043df86d20f7a39ac6df0e6906a604b81a88ac7120c2b140ab812602aa056c0930159124e23f849282230db4088437f86ce0dfa718c6e11c6118de3708636895b120425644a9890212a2310c4850c41124623f8490893311fc24c449588fe1252062c0950189030604a80c08a9f02542a740a9812602a2053c093014d166e371859a818714dc0614ee588fe3b92737c0931cdd3e562b285f29f270eb40bf837702713e463f687629f0311ec7c0848a9f1f1724782c6091e093e3629985088b8b171c2e24f8b890212ec7724f058a263c1277fc0951dfd3e2627684f90be53e1e18983ac909720bc4254f858a263e0e23f857d09313e0608e80769ee705f47b94f6581d2137c7b24f7f80960a3a7bec05b08fa1d8c3bb87f700ee01e405a80b7093e052421e82971ee93dee3b1877700ee02d40b0820f04d1018e03080629ef30aa47bbc6250c7d) (ReplayFast.packedGroup 6 0x430c32786510d222134427879102da0e341c487fca2233694887c0e31ce1442e18687771c9543de3fa87651b91433e0238854a14342846e648438d222134421881f0c561a7c2c845578aae16448878820a1430bdc38f8668a0b301140fe901d85de02b280bc7eb0fe61fd43b3901c9fc32f94428427784ee09d43d44fb78ec61fdc80e414ba1ee0a3a08ac11521a2052c6574dcfa1be202c404880d0fda1fd43b2848d0916128403c86cb0ace18646e48781218619447db88569b93015482c414b9be612c48818237006a0154786814b1a8634d43b5809b013a06c46b182e3012e041c33184fb0a02140c3818d95a1423e920a5c055006a12c42e8814b0b0234d43b587ed01360274246848b03620b8c365910b101220343fa876509423d7c03b82990c3205ac3d4c2af0f52188a69ac0551e1a00d423d87630fee202c03b849f0a7a0594120809b1d5a1db440e87ef0d9612320a5c4b10295326e2d0856282973c346a24115806a11ec25890d1022a372464d814b1b964064886876b0fda026c04e848b05c6175c7ef90c31b9d052e25880551b2a00d423d90170c1234d40a5805509621d8c3fb8f5f15621282400c6250c79045686881151be50b4e2e9848a82971fb47f0848a822b12c408a8801195e044c02a803508f644343b587ed01360274246848b0362159436590cf0386176c2b385d70a7a1e04404864f05a61fd43118011093e20d41b2814b0205433e6d28f81830240a2400ccaf006a11ec4008d4322221dac3f6809b013a122c17185d70cc6191c3c0480180aa00d423d8f81203214f46d285fd10021dac3f6809b219e122c171811d023219a403b801105820a343b082cd1d22390c72590f301ae33ea400c47b20322e1c5c28055006a1d8c3fb807700f212840b08169100206c40dd8d7921f23df467d41158962045465790178226015401a910d0ed61fb404d809d091a122c0d886cb222a202440687f50eca128424f807700f218640a49016a22b0b8c2c0910b8a7a17f4885510d806a44427fac6091fe9045601a84b1022a31c4694860922221dac3f6809b221a0272889c5030cc5444602a87630fee01dc03c84a1093e05241de816d05321e4c887c7ad055d045602a8035022a202440687f50eca40762508cb180f22ac6312875b855218f208ac055006a11ec29e85fd022a1fb4246848b0d9615942b48fe1191e1d6c64081e1155b17242f9475b95622ab407f801104ee188c80e883519621d6c2e190c29fc315943b5809b219e06c408e81190be601dc00885b90eca0b4c3e741158a7a015401a847b0ec61fdc03b80790942127c0b481630532443c400811d022a122c7f087eb0fe61dcc15790cf0f4e0b4c5f287590aae1642887c5fd191e3fd623b8ff490030a6423d809b1d5a1db42b787ef091a0abc71687a990021ea2886c48b05c606c42b2910b8cc6140c2f94f81806a202c406876b0fda1d947c0809aa2131b9c434845aa20f01140fe80aca0c300cc83051058ae615fc8275103a2023b2486f5101806243fe0e7809aa1fb437429e505d83ee417287dc18d02f20eb27e3cfc70ec143e606b821f04d143de1398010a09b19a433186f9209943d6748828ca1e70b04178835aa1e31d343b650ef89a637b2876c71f0c1e17dc281865ea1d711dc13850e988ee0d6a873c5ff04221494871853ca1cb1dfc40850e39012390c0bf50e1842202d286fc5ff0a7943763b38810a1b70154786c0311e19436638f85f0a1af1fe440647858f0a17a286acec90139434e2df8780a1a314846f950cf806e02720adc15b00e143363298688a19713e405e8fa4a19304141d644eb89d6067a843c301210d431e383866687bb1bf41ee50c585520d5a861c527207d3eee02285171f75430602d8529016942fe2cc84a89e3700d42458f1b00ed41662de85bb006a12d424f80770292416278dc5651e354166245848d093e12842b586191cb1135e26b9058a17b0c1c05c50bb86060b6285cc1ad20ce06a285bc2c70521426e032909aa16b002c16d4e5d8a563972859c51b03d6029a858ce43215942be1da86e6a15b0c34725508da11a39da855c7f10fe61e243b390a7a14e0492851c03b00aa12d485150a9898e3a7a853c00700ed4296029803b214741847c89006a14311340d650078076401a06fc0df10a9427e10780b89e1700cc02990610ec61d843cd8e431e1542762be84bb0925426e2658e9e82f7063c0bd83aca1331dac7714f8781823e1c7335097878a0dfa493c489124d42561398e5aa1271c7c2fb50918af2413a7c3c4511f0d034e020805f01a63942847c1e7020e06b2846c2290e0714240d6870307b5422e3b190898ed63e8a843c20f018d407e30385f09e1b071c80f9060830f061c78650858c6e18f2841c5370181420628a901c9ebb08a47ae507f90321a9240bc5510c3215c4311882f102d20762a885910ae23a4c40e44d58a2a135283ec5bf04221dec0cd41838306018a83dc01f052141e60c38177075941de0b587d110493e362408f8c9edb06147b64e7b807e39ea83ac1e71ed941ce0208089011a41c615f80f680df01bc1d64f0b84223c2c05a506f81fe0492836c107007e16040c2813aa0d7016c2948211036a41a605a8e4501351c9628c87250b1617e2833c44d106541960298076a0c7414c04d506182ce01da74fc5331d3d))) (q (q (ReplayFast.packedGroup 6 0x3cea906c2bf051d482e0cb88dea41319d4379911ca40f098c1ad52058dda1cb2225c44b0d11480e29288ff91fe3e8a900c097081e39d27adce631c820b7416c84e91eb5422e0188053211601e2744c30106a9066e379872c80b33a240cd405780ae01641c751ff858e03c27f8c7691c861dc43a88ff0a09714a482551fd83820f448fdc0a123f310143eec7dd0edd3a2627080b4826f1b4c09b8e88a3ef1c84332500585ce4012456c8af115a00b27ccc21f03ba3e64053801d09da03027aac5bf07a247547aa911aa3eb073c04f51f3867e0edc1a0420184020be28f8c1eb015915662ac859aa05f40bc40551ef80d600b289bc0d9226d47b67218872a2df21cc721916e85f3011c17c45118a22039405351eb8a22039423951e98bfe15028f3c229020e1c0a17cc2f90159393e0e58e4ea237193488d51dd80aa12dc8ee885ca16342c44044fa987a219347d440638786018a8f2c185011d3f1e7e380768df70c6437d4f3980263ce28f1c5272365478611282b8a3bf1494029853f23bb437403c51db896e217486e8f5ea3b316fc108819c8f3f017c2a744e78eee1dac89444e589ca003427391d507a21e7c8ebc75105bd47561e881c5033d0876085821d0351474e0e88f26a3a30dec14551cf80d63a7a8e6c1f108de10aa12bc0c704ae399a69ac5211a69444e2789112a3970ed41ba47d186c210e43e851c988821cba2a4c50f0a91471e39486669e83142c7a051c58a4614fa325c64b1fe5470e440872ca383147417e8fdea097016c72187f5209602da8dfc51d05fe02aa8dec5bf0372066a8ddc1cd014146e601a84b9091546de01c848a9e8b14347a251b59dc209ba8d9c05509413e560d88f94a363143442c51af8c2215328d6c6110b6d46ae077854c8d6b1ad435591ab0a1616328d5c6b50d5612542c64563821e158a8d4c7210cc10af615e835aa34f451c04f47ff8a321ffa8d2c4bd2071468e19a824aa31f053442845178a22463a037c06d00dd124e28b8492955b07ac55651a181020f2c0c8519f8b1e05842d8519d87a61f328cdc2e9013943f625c80530a4a1da43b68e430eca02dc05a807922f6051c21e8297077a39fa436d0fd00ed16be43685aea333015425a8076a32f009c00c813e9ea7012c7a982929d170abc74586e6a22b0dd43e39114a32b15442b8511590c24452765cecb0135464e0da9120a32301ac29a84a89f8b14cc7e2518f807a029a8c6c4bb0921462e25c853ca0f7004c83d51898a461a3429f51878c12445a8c2c04b027e460e0138290a3030f9c4ce517f8a5244c28bec95112ba047c4b24a538a4a14f2528c1d30135293e0ff813c948f1b04373498b931614ec4c443ff87fa0ffc1f98a5293bb291c52489dd07ca2782524ca4707d20fbc5244a4d8c621a1c18f8a4b80d63b7a523c9df148e0fe4526415382a6294452583e5149d054e0a98a4d07e229220a9c3eb07f6291a0a7c153029e00b28bdc4b9006a01da8bcc039013945de29280b6a2eb149476ac0531daa02da8b9c1f922e31c8c2fa516f901214fa831c03920c545b60ac802ca2d7014c05951698a4a02e28b3c5250a7d459601d848aa2c714fc01d9124a2c3140c278865ea15f1b0c857515f8fa621c28aec4df0b693ad601c8eb50915456e290853ea2b31b8436f8682a2af014c03c515580da12aa8a9c04b02711d3e23d874ea2a3390c72550c9809604f409d83672191453e031808ca29b1da404e514b8a5e151247fc05311fd45260ea9129228f39842f15145a25612cc8a1c80b22831fb4803513f8eda1dac3f7880b091614f42b285fd0be944f602d84a08beb17d427885faa27711441904f0b83663c2a89cc03921fd037e01e80dea26f14c42a3513584020bcc055513383c239da898c05b093d44be796812907e2179a7e4c5bf1f9120ae245882b0bc544b67648540865700c40298f9b016a3bd403b843d028e0cac14b886ea25712cc86f5129806e075404d512780aa127a892ced10915448e0e191218072026a88fc40f10651bee29b8e6681bf147406f46698d7e1b92330c66109e619a237cc6f90df6142288ec43f0e550c7618e82250189446e18282dca23312cc29e51178a3607dc2f951158d861b9a888c6f31d79443603585351ccd3e5e2858f969db3107476c50ef8da23b6286cc6150b614346292853f21ca02da850c6530cc9402628785449b9f14dc3434dcba1ae217208acdf721de045461e4b638136215e72290ac909b1ffc2819008903f158c82647ff8c0e43623fec65320111e4602880c08aaf016c05a4115822a43446f990a100aa00d423d84b10aae1e445af8b631b9e372a327c64f10ad1e4602a80350f221fac3f987ef1c861d9c406906100ee14f486f8d43047a01140bf82f70152033467d479180aa00d423d848d091637e486f880b101220343fa87650942127c03b80790db605943278857218637241b183650021193e422882310a1155e6e690a100aa00d423d84b10c9e1fac3f987ef0fea1d9c40684a1093e01dc03c885d02920ef414c88430c9a155c3ac464f80aa00d423d848d09161b2c88890070ace443432787610eca1fd440684a1093e14f442e86db0c32174c3ac90c30ca21a44426881f0ffe0e24428464f8d96015403b8079077a1e443fa864e8f230ef424f814902da3f843c6464f901214f442e85d30f02) (ReplayFast.packedGroup 6 0xd8c23d83650e921fac3a9848b0bae0b44403459d8f9e14bc23d84d90b3a2a0402990f1039e2d2430990088b3b1f3c26c8e9f1e124314297847b06ba0074009805121e206c40e78f6d00de3f143188e9909e61514309859d0b4604ec57c4f6d8c620b143214f098dc63f125dec2eb214d2cb615f909d16e52c260ed82210da6110c1354a8581d63c223e7cb0d177a3db47ea87cf21362cb23e7cbbd1faa3db486287cf21362c223e7cbbd1faa3db43e78a8508f6014403290f1039e2d227eac525007211ec1b2836300b612cc3a490f10fd6202424585db0a792a167b6803f150a02640578185011339ec83880888f9f3db45de8a8502fa1f3c028803f1e7d1f3e292803908f60d941b187490e9a1da43bc87cf01393db65de8fd5161a43148888a671eda29b27eac525007211ec1b2836300a61d2487887eb10123f52888cbbd0a4a00e423d836506c646343a490f10fd620240e78a711fab46e42ed918a9edb2ef4542803908f60d941b18fd50e923db48a64fd580a2016c0298e9f15013db6292847b06ca0d8c3a687790f9f02dc05a820f1f6a16e416887ce961b070c8918eaf1fa92a168888a85038607540d884b1007211ec1b28363161a48048db85650bb6294c405801100b64744898803f1ed948061b283630fd61d2402d84c917652c368888a85039e07640e181d503622d2c5868b2f170605f401f810706f604e2542c1c303aa06c4258803908f60d941b192010e921d843f58809236e176c5298b0d165e2a14083920780963c6a900c05b00a6131c540511188f64444878918d80a62a3a888d1110962463489c876b1016221c2648ba6a31b12c423d8ead224243142b287691c823f5489891d1231a13245a451d189922c228c6c03f02fa3eaa898c4c916593f561b283611fa9444623d805b21e30d941b1803921e2448274cce990d0543be020920c8123137404882cb240e153278ec52d098a3c72862c03906ca0d7c894856d2189438e02591d0a18f1dc43a8909d85ce4272862c1d51e5f3cbc3b64f95a36e3e5489050bb88f63ab276ec0491db93c060f38f009f2f1d4491144d189a23e5a853c36106be073422c8400a13b0d841b190baa11b01548bd506fa286437a816c521096e46ca812c2ff015139460768e509e1300fc7844fad9d563eb20bdc17b01193d2601c8f428a2f038428b4f41835213e40604f3b86023e6a789c50f0a953c1626c91369dd304b40164ec385720d6a75fd02d22413a3e2b28eb49d1b01ac8544aad9f4a1134381494f89063c4a4a6c017003642324a5c5e50c8e431a4a3c2fd0ccd1e2e2ff84b9006a15b40b381cb1dd21d9c3c590a6928706cc837493fa0961d82492c4cf1e81246618090c4921b17240f08f0492071454267849491f714548c644998a2a1262289c513213923c629290e321bd23b63f587f30fde390c3b3880d016e01e4199853e91bf146c55648c9a00e05b22bec4b52261124e024857d092522c62668ee4910f149486f47e5808a02b23f1c1eb1dce39da345c6130a99103e20790248d0b1a2c27d86848e1b147405644eb87a2193427546d3820e069a22ec61304d110ee377870c877331f47a441358da604d484b4025877e1b9a00ac0971d86253400a83e31cea246401288fb07ce0fb41f98925121a237c1dc813721de252c440893f1192218c1e08a46804b0094492894b07722204431843b11e20a0c912443b877e1ba21dcc0971d86253400a83e31cea48bc48c40259d86253400a83e3012e39d448c83e5121a0fa446f90ef119211744a1824507720a0c4788025129e10ec4a3833b08c21f8c75c92091161117604b8ec3129a00541f18e7512320fa446f8615242d009604b8ec3129a00541f18e7512321ce439b89251286252c4a383e907ce10bc1f288ed0776237c47d890d10d643bc14187e7119223c4122833b08c10056443845d124a005448c87e50049221e22e89251d86253404b8e75123210bc4818887129e1cdc47688b11d1e252c43582370776484a443c90308ba249404b8ec3129a39d448c842f012a1bcc4a38887242248c2443c94708ba249404b8ec3129a39d448c842f06720cec47d88b111e24824141871f110e243490a87e72431240e22e8925065248c43f2c7e510c623b64a587d587761ba222ecec3129a025439c894f08ba246421d89031d7e11dc9178e8d10fe23b43ea911119fa08446d34ebf9d86253439c894f08ba246421d873d245e22c443f87d522223a3c12a825d241623b2481cec3129a1cf4049809508da11bc75f922888bb025c2048e74804b10bc915894324660094913845c804b3b0c4a682431e76237c481841f065a23ea00acec3129a009400a92011d4a0a4a919cec3129a10bc41c922b08be24344a1841d0486237a918c0971d86253473a8919085e489c22d522f9d86253439c894f033710ec0cd4f3b846e091411f88c91e7623b2916ceb9240948ae30a92270c22024c04a845b065248a607b88b0a44f0eec4a54ec38e0e3b0a912d0af1219488e3b8809ca44305240b6521f876e442636191088eaf1d5c90ec8790e15486e35e86e6a43308dc1d7845ca42f107c2f69214a4131bcc217809524121cac481866b068a0c8a90ac0970126082446f83e91e91484e3f3845ca4231f8c75c92090e56240c335832286e31b0c1b8520f825e080a79dc097012a)) (q (ReplayFast.packedGroup 6 0x2cf45a0909d85d607648fd4e4d934e0d841b180390a32198c3238e4d05ce0ba45af4b1586c20d7c01c8b8516da0bac04e87710fbe10140e981c1162a40ac5985019812a3c040f391e6870300e45c28b6d16a6086e1758bbd0fba027202ed139039e17fc02e876f0972440c3da84e10bc901768628b0d07120e041c3838508f644e40e785ff0ede1dac87887a510163cbc3ae805d0f461e3410d816f0491269e4d3806323522b6c7cb901915ce40ee28786629f2f00e432382e91f2e2a0280cc063134e198484e8063134e2cd453191a915b6198480c8bcf0a46427c56b84b908f62c3486281d915a62b3c756810703b615940c0903aa13f12e40319103213b1c7c57450198cc21c1c03189a723522b6c1b0835f00723f7c28c8ae903b2026c3b887df203141f6896809aa0e7041c0d75071888620ca7f1cee11fc53fee03380c0963f2f348628b1e97731b8431e49a79ff62ee41948381070e1a5c3508361134d409618082d8934f0b043308357062a20cc4bf87a9134d3fee5dc90f30582198420b828c97732cd41b28363007211ec06b91a917722d0453882e9013a1dc43b487510e922a047688ffa977346a406b80db166a198438390710e3e0d841af803917722f0c04d87710ea21f7c8129019172541c633082c1063214dc32990578d121ce41aa50258a46409425c91031da22e12812ced114f53fee02a8b5d0c8e2d246e7c6311b9d2f0e0e681cf17092ee601c8df717862ee45a582e91da2073c7fd501985d210127eac7070cc13f161bd828c9f530ba48fe4f99838a3ea27b6c1b920f93d5619d921e94930b947aa43ff87fe2922797c52122553cb628c90ec9ca31374728409181d602422bec5290af93ca62df91d489cb06e48ec400f801e1392528c03b14a13c7635f86e69e2700c48dd4dcf8632373a784c47b2031040e1b281029db314748124371876a0dc2754c0cb1f312d96294913c950b1b0c8e54a778c1e45ca533c51b22690c7629b831c8f3f06fc79644158a36441a100c51b0401035606a879e826f105409b46598da23b62316c6590c59175e27d866480c7018c01c847b06ca0d8c2eb8a8505c60bd404e8a670ed2014c3a44a6794ce29da2ebc03908f60d941b18b65150a0b8c04e87710ed21d443a4805b0bae426c5e78bb386c20d8c32682de950b2d940318a8517071ca43304b6580c62c8e17a91a88e9b2ecc29f45578a32471a058c0e908d60d6a031ca670aae018c5c185d70a321d340588039164a025c2e482e91f1a2c8a2ebca6716c905c6754828c80c7155c3a680b100c600e423d836506c62cc45b682eb013a1dc43b487df0e922ef402d805316a62ebc54484cb0bae05c2768c64d1501393604e8bc99c9a0b7a5d9ced109192e9e3b8864d23ad2e0e3a6803908f60d941b1805b1705155e1788b350e9a2e9c28c803905d23e5c2ab4ba780c600e423d836506c62a240298b838e921da48cd4b3585962cbe26f8644964702745e787710c9a1d445404b1b8c8e2a061b0836305d20b7a3a6ca6716be0bc43a647b383ce41b23a6c063170a02c459385c9012e146401c847b06ca0d841b18a8116fe3e345e7852b0c9a0c3417087b30ea21d343be805314f6132c0b881e7213e3e92540c51908f60d941b1805b0e9a1ecc2abc36106c6198c7ef86470aae2f3a52fc151046502c605881c1171517ee0778f12816311ec1b2836106c643c489087710ed21d447208199033e02c427482e082e32c6c0b885fb14be071c0e98b4094bf02bc58d8a5f02e2019401c809906ca0d7c890876d0f0e048c0b090728bf7018c5e485fb03da2cd22fdc7290a322a040e38a6d0aca181c2fd4a818e5214647948b2282e32c6c7b2807302e22a045338b249503077c542851915012cb62e485f6950b018c5338b6c82e308dc031803907120e041b2869d0d2e0d841af8b2d150a2e140b88b6c950b14643048a850b9207842fb4b2d80720e241c083650d3a1a5c1b0835f164a2c9c0b8ca5103a60bac3b8876d0fbe1e1c202812302e21c24401878e950b00e41b0835f0e0e2a145928b2714a2074c17591f8950b182428c85c903c217cc2b28a6d03a6299c5af4a818b921ca47634a6d80720d941af8f2f2241299e01c909d1c9a3d0a52fcb1b00c614b42ce87cf16da297c0758b53218e3b8a52fc52d0a911f3e07685488b3b14b47a2408981d63c72031c7cf0b3a061404484db007e2c341ae8a5f166a041c5338b5701d6184c54281db161209c4031813894cf1f3c2ce808909b611ec89c81cf0ee243c43a88051165a39ea044c0890f9f431458d4557861a0b82044c7cf0b3a155c5e7852b007211ec057836506c606140448ba700b61d348788779036207640e78e5d016a2e0c5a58b69041e11ac0748266811306145868b2f007e026403284c90bae02223e7c59d1faa2ecc03284c9058e39ea2ebc065099239ec2408185007e076c82b459d8aae2f3c01c847b06ca0d8c54780530e9a1de47f745578b3a155c84d8bb28aaf167458690c50f9e00e423d836506c6016c29487490e9a43c43b487790362073c04e8e4b0aae175c10784b114da299c5914a6d8a5e299c57c8fa509e22162533c0eb0d15167658690c50f9e00e423d836506c6167402d85290e921d3487887690ef2073c04e8e4b0aae083c2eb84b1096a29b45338a711f6a184c278914a8baf) (ReplayFast.packedGroup 6 0x25402f80411dd92b8e1468e9106b52b6e00b903495a7086c56981ac95af06bc1b68ad3821e413a567c09918fa358a540c1cd03b236f253dc20d20e60822538c5bf038617921ffc1b107fe2c0c0dd8b2894c7298c1d38a6d80d23e1a531c0d71fc9297606b806b1cd2088c7c344af8dc21b8c03584ae8f230bc41608bb9051a0d9c3c84a5b839a37e252bca5703b207546944a579b4a074c69749ff9b5207646e2484d81423aac245483b807207041e88ba701411f8606b8315044a02fa3ddc5bf18391e6680387991f911ee62918e248f23035c7f6879106260c547f182bd88e20af23c8c0d71cce03141ab806723c11d7606b831908ee0d623a5c2f517051a8e7d690068d43435429f469d8dc212ba34bc2f50aad17ee28c865f0a0617c22ebc5191099153e27685d6880b149c893438985d230ea1c3c37b1ea60a341c2c161055201ea091c16720c2001c09143818b7e36321afc5e50bd21384244853c85b30d9c1b4842884370db41b481ac81ab3e448dc406380c603547268adb05b22b9c287821b15ae0174171836106be00e404e8f970ee21f7c1c08ffd08090e0628781b103b207045748ad30e3e1834596431189ba191216ccb7301aa0174171806306ca0d841b1835f007211ec04e87710ed21dac3a887df0e92202c0288b1505b22ecc2718bcf05f62b6c1888401066a14fc0cf84b11d3e2b8a188c06301aa01741718b730072027458a84e305f62b6c10d8ad7036207641888ae914c61c7c25c913e862307640e081d315d22b4c5b48ace84372dcc06a805d00c6086c17d8ada833f12cc29f40d581aa067c58a86472015067e01c847b06c60d9402e82e3013a1da43a480510ee21f7c3a8819f01aa1744031869d070e0e1434b836106be0bec1c482d9176627fc18083110a9e1ee406d880307022cf21c4c05d01aa067c17d853114da068630685fa833f39340d080d50e3e01741718039013a1da472087710fbe1d4406a851906ca0d8458a8bb309d21a845de86a307121d2c0e0819e8e970d7452b85c516751a8e1ae8a5b0b8a2d72350c35d14ba17145c9448f8966456a1c4c1e115d9068606a8e4d03422e1453641a180ba0b8c01c809d06c61dc43ef87511c9a035428c85d100c60e1c1c2836105be0b645d984e306221eec3dc880307121c7c0d043898d3a1a5c1b0835f169637dc1c0c1cd0e1210120d0c7e1007202743b5880b08f60d8c1b287690e9217443518389070e1a5c3508099034215941c085fd0be217d42e48203022615c21c0c53d231612cc3ae41a1807202743b687ef1d6a46e424784b30e9620ec31140d583420174171836506c20d8c01c847b013a1dc43b487510e92014406a80d9150103561c0803908f60d8c1b2805d05c602743b487490ee21f7c3a881a10a620d8472682d9060203543c880551716143c5de8b49098240f23c8ca7b177a29c21c0c1a10a620e0457e80d9170a1e421c0c03900ba0b8c04e87710fbe1d440d0850f00c60d841af838116a62f0c4ff84050e0e2c6c32f4a81a04a153a4ffc05d05e22d7a1c0c03906c60174171809d0ee21d440d0850f06c20b7c32387210cbd06865b983811c9a00e423d836306ca0174171809d0ed21d2402887710fbe1d441b0835f03422c345408bc916da2c9c2008e5b05b22cec18083350a6e216c12783d913fd2a0601c847b06c60d9404e87690e9201443b8875106c2087c5ab82d9163e0c040ed8a80834300e423d836306ca0174171809d0ed21d240288e410ee21d441b08b151cb60b642748bcd060238e4107821f03422cc2540d0cb018d0e065b98e4d07022d2c10d8df687030ca41c08bc3007211ec1b1836500ba0b8c04e87690e9201443b5880b0ede1e943b887df0ea20d841af8b1505b2138c5408401066a2c02540c36106c60b645a08a810bfe47a410791a29c9b0bec02e4b57807211ec1b18365013a1da43a480510ee21d441b0821f204a02fa57ec03908f60d8c1b2805d05c602743b4874900a21dc43a8836105ea2d5c57e821f20560b6427c8fb096e72dcc5c2c2f100b92d4e3ef875105c61a741c383850d2e0d841b1835f170a2d4c0e684051da20b64188870910061ee25b4c1e120d92bb62e48ec680bb018c02e8aec843700e410d47dd81421f7420049a783c2087c73b801d0181021e161808680bb01745b480d90a623c1c4d34b6d96da2c340ec8b2696db2e140e08b30934f269c02e853116d203648d4903b0f2311ec5af8b6d16ae076410f879121e12da65b491a91c992da602e903b16d140f63088544a077143c3318bc98c8e2c525e1c1d917862d025b4c9a723520e0402e8b5f167a44e43b88751163640ea592c10703ca012c1bd8140908317344204a8186c20d8c72d82d916d22e4a536c51906ca0d8401c8b5f14da2c940e0809b0ee21da43a88e41033e13a45404a6d832607842e4909f03a640f45364b1f86ca0d841b1803908f60b9c7a18b150ee21da432687510e922c7c16c805116d30c0471c4afd95fa43145b64b57964a2c345b64b1586c20d8c01c82e717923d0a333c4f10a06199a580cb5706c20d8c89c87710ed61d4440591e909c60b9c16f405d934e018c88986610e0e46a47268b01070201745b4909d1bed2c0658a8b0d218a427c84e8b0120562c9a84ec36106be00e484e509f964a40ac57e405d86c20d7c01c838100ba)))) (q (q (q (ReplayFast.packedGroup 6 0x3b40488b4716860b2c26e835706b61114047409185c602425a0c2c12052017417180390652489c6118ce916822d1428790270362026c1878fdf1b51409e02e90290a1e33a45a28b4105c600e47ef8da90a560c3476a91d702c21fb481352278c2e01728ddc5291be540a616091ba903f444c40f4fd3842246f202ecb3500b9211690488449d131ddc72187ed1012122c2ed8a52970f3ce4895435f8ed6475a120cfd506bd017604c805d046e03cc171804b0582485433090f3051e2ee48a6827904f6119c387873d0d72165c0bb85770b6108ee7b491d68473149401c82392316060e11d82411f8d05ce11e85e480bb489c6fb82e300720264160805d19d203cc6118b41168a14948eb835724521dac180848b013645d42b281b102c240a202eccfd187a0b0402582e31bee0a3c13c8bb90a4a485401c817300ba06c404d87690eda390c3b28f9b12320c0412e835480bb012c1718adb00ba37dc01c9019204e1fcc0c18fd282e705cc744846506b5060e292847b0fd61fbc3f68e43101a475c7cd8a5303062e1a744c16104c23a248ba52298fd61fcc72187671231489e1bd82e3244b0b041465223a0ca149452980b502c209ae2fe826a9f2f11b439087469233455c48c8f9a85a33cec1aa41838baa0b443ac408f807e022c0c1808e908b2d948bf90c11c960a6c4298f971089487e2248688a3cb137c8f2502789161594813521980ca2db2863c36d218d485e0f28fa4a33700e48cd40d389be034a90ac36706d60a2a909c6e10c8548464438ec99d9244e2906c1c7039a3012905c1d918453d862988f60a413392c3398b64a40307340e78c3a8b3b130c2ce4f2381b6419a5d3ce310c79007e0258ba7003e019c79151fd85721912833c4d9235d2c9e7808ae920ce2c9a8fdc4d90c89161e01c809d0eda1d9426c8eb50aca161a84ec36721390e1e1768386a26302743b5880b0ed2390c29291c702fe08f452941238072071c0b38ee30eda1d943c3807b2262048a153c069054d08e6292880b101220343b58e430eca3e8c0bf823920c947e60b08b1484cf077c13351f183b207046c54e8b877e3a2a8f3c01d09513f0e7e190069da7184c76951e18c1a14342fb4fc780a63f1a342c6df0d09102e20581aca3b320244068e430eca0caa8ebc7630eee0caa8eacc090d4631427b9c1f31ee5474626c868aa397041c80c51c79df63d1c83251bb85da3f128d1c6df0e89455629286a0861f14ac02987690eda390c3b280b5016e0c3c03b513f87a23eba437c5330c6244fc8aa886f0571467e077868aa33714ac1868e2b9c5602728c6c7450e8e45ce37b84530e6945c642081aea24b449429f514d8da20a3289fc6310c8521be18b87330d0909ae107826a861f051c21e830f10dd44f6318863c9ff30f440e08f5b1ff13e563b587ed1f29185e30b80ef1e61152e27b84ef0a953a762bf8e9c8c17182c8a5513b807217c42fb85650362213289ac5c903da17da58ac37b1629161e308838486fb0df42c386d4964f079c5934efd8376026a068c3d11eb5021e02f80d1010e3bf2898c2a906de0a32896c1ff22e144ae0c28bbc8e8718543a151118c2a1d12883c4430813102441950ed9ef20cfa80cc1810b02406286ac4b51ebd38b67168076830f012c0c350cb890a09ec01645b38b3616ca863c367027d43160b08bbca15721ec39545b78b6e3d0a853c4b3097231325aec185149d16de5ae8770870b16dc1c28644a13f43548ad4ed18072027475a87690eda1594768509d87860eb2817d02f0a7d423e13d8636a0ff0b1c3225073a05e456a836c06b0a6a12ac7a0d10d05462c32754cf411d5140ee1e8911aa06b1a0431e4f418026005c065821f03ba3d02812c5bf0ada06fc2f143778b36436209ec3770279358e0358d63221923264128797119140660f9813a9b9f06040f8837b0279193e02a864e9043373c410464f806a193c03c4ed18eca1fd4768464fa24e128484681490c9d40462c790d88c9719243254fe5843e44ca0c4c13506fe1b442fa4087808206240434fb1958e2b0c7704f5781a2017c0c58f569f5b11ec3fa8dc90eb13e5e411918e9cb315ac2b38e589f2300d40b390070ada072c8554f8780ee01e40b082a92309293e2c08a4e8eb71d6c03c4f538a46379a79fd0dd23151c5602a8521006a202c404880d0fda1fd43b291b9091a46cc38a80789e57181c2d84f078552477276fc27b0c413b46893919f21193ade29a84c7160218942554eab85562f0a74fc55120fe465273dc52318b52bb6240853515d90d0622c830505ca0d02726c141004e0a4a716c1170e91373e4178622949714d45254d638a6a2c341518ede979b2f942c84bc98d962f0e7168853107e20d2320c4df0c812ef602084df1e7d2e9e1b3836b05212e4e26f8b1e970b17fc6f14175807e05d4082813a96e718945804b6d89be39ea2c5c58b0d712da60f281ac96bf05441d6417b89be05ea5aec84b16012c6e1728b1a960319345804a4f86f6293a257c535095d2d5e0dc803502ce03fc8084b5383663ada5a4c36f02512cee70a84b518a52cc628d91f0852b0adc14a4b2d821606ba594c1eb164f17242fc4b1f858e3caa153c633054d2c6e22c81b707a20d047ad87be962b041c0f29152961b39a489d910c96030c1433c4afd8ca6373a576c5c920312ba62e4908e95cf) (ReplayFast.packedGroup 6 0xe1e1788ae28477148488c41198d32046402e8387160a08ec8ea851910261ff462a423b960a0e1c01c8119013a1db43f7848d1d6a017423d832904763562351c663209e131c2ca91e7103d0e1e08c806300ba0ca45828acf070e33ac58c86a3189630a62639032963330341c3c039013a1db43f7848d1d6a11ec11d8386960b046466c86a31a2e046475a85650bad0d7e38f860f0bf508ee365809d0eda1d9461487688233046460c811904760d7c1718b831e120b8c1948c51189206c40dd8cff1b15046611d805d06be0b8c04c8b0502322c62694d20d03a6308a08ccf0900ba34a41c482e302320b0487a8660989300e423d8c48960b08ec02e835f05c602645828b1981e62b8a582c74b1e1211ac62b811985c600e423d80531bea06c45e2811895c70b04571866086bf2c8c7848d2905d233ea11dccd900ba2c146ac8063164634a458c852506be484457d8a57047534a61718d138e3e1982685c2e91a512c66600921118150d7e2928b1906be34ba582cff5160a356267fc2c11a2508ee01c823a960b2c8c67f852505c6018c01c8b0514a638b41748d0a9c5b11dc6fa4d0b8362350c2ed84771a152c1601c880b23b21dac5828b1903b2026a6fac5251b53422c7d182a90ed20d547218f3a9a2719841468adb2226102a685cbc5091533fe1748c0499b3017466c4ced8a42462c38ac5210072202c404880d0fda1d9438a848d09163eb436585670c9530661748df68233122c08e811920ca30648ba435f84720d7c7d14c29a38e014c61491569893418c756809b0eda1d943b486cb00a6422c8328c299c5a05a413b4c198ec60b361668010978b014c3f587f30fde390c3b3880d24452eae08e848a8a9b03b426d86050a992d1630984db2355278e108913e80bb2cd402e869985e20b2e2878fed10b105ce287852d10b1024626c91ac80bb024402e811301320b2c34c80f313c6314c4f182f100723bec3b6876522ae0aa43b787b50ed2390c8e389190cc226241ab84e10a521c1c26383011b6a384c8b581cf02e5278e0318329159e0e1c5a28c272422312a1c3c03922620e1a34cc09100ba1a6475a89e30302159401c809d0ed21fd45a18c49202245fa5a1c181098e3f2a4f1c23700c6044c01c91c71df61da43b68e430fea1d948ab8b4313c609ac2948e1496870aa411b913d168609ac2958e2284d70ef40298f9b016a0a5c1354b439fde2f124f1c6db16ca2eaa34cc2370122018c02e811306522b3c1c38eb50aca06047e584c718990e3601c8c1b1ff230ea1c3ceb5007202743b687ef091a1b2c3b287691c861494767915508f6471c8ab85071f360ef41c6869902da1e4c3c7884f1d2615c42e986910cde1d62165c09100ba278c1c3809919fe33ac6fb8f3516861dc43b487511c8639046768c1918520f4410882cb1dfe0662676c5190e3e197c3298fef1c4533ae2928ce59d9e3ad42fe856515e31c7c2fd49e380ba0e1c01c8cff13c637dc5a1876d0fde122c2b28af0968700e477d80a103823062578c1f31f01278e0f9805d012214642928eb51d9e15942fe85f30b0f140c80d43878a320bd40ff87290cce3a3c2fc4091966a0242165c4e109c63cf20bac03f02ea05041b683ac81630b2c17a80b081230174048858717f9024602e8b43022600e404c809d1d6a1dc43b685650fbe1d941c380f313c602445fc8d0b19da344c02a8f5f039e0bc41548af11bee19841ad870708ae101c1b78f8695e30bd4330895908360d6a048ceb5007202743b687ef091a1b2c3b5880b0eca1da43fa809119de3cbc687409197f6343469a809093c7345401c809d0ed6202c5a18d1719de2bbc57984c721be148c4378d1a870f017468a8387046e3ad401c809d0eda1fbc24686cb0eca1da43fa8b43022602445fe8039013a1dac405876d0fde12343b287690fea3ad40318d0f15e233a24b1c5211da102465fd8d0d0a423d7c8469127077a46540a480908f9b1e5c0b6438796862ff42638063070e33f468b81d915e21f3467281db12c6278c1a78644870f00e404e876d0eca3ad42b2838699d3456c290902d0c9e19b47d647cd83863ad42b38039013a1db43f7848d0d961d943b48e410ee21d447fc8f2907a2002c00381011f5e0b7c03b8ec5087a194430d83bd052e1f325a1c5d10072027475a87690eda1dac2b287f50eca2d0c6748ceb1a1e345469a8bfc99ff14645748f01089a2d02675cced17e633ac846852102c2449c2c78f2a99d302645a180f3168b131c1788988968707cc7964b418e960f6c41986570cbd2b7e28185f895a7148c68d4acf807202743b687ef091a1da43fa8e431d6a21148aa4aad9c861fd442248138c9a466a3e7c03f01d23dca283cefb007244c487e426b828e10f473f4091902605b2047c52514a609ac05a405d85d20174171808f01da0b2c26e835b0f9e153439e854e811f0b8c02e850f2052023c01c847b0122141c756809b0aca1da47ef86611c861fd402582c115b648548a68bb9103e163c8bf8aad09861912556cc391fde37d2283c0910a1e0b8c01c847b17ea2b7c56e8ead013615943b48fdf0cc2198c3fa8cff0caa195c1608adb229a1ae440f858f080a165467c40918a1e08dc17181b10582198480d8adb1fda444c5dc914d0a0e14040488acf155a2b4a048c4d90b0218147c48f44811f017417190291682)) (q (ReplayFast.packedGroup 6 0x135458b4e61910e073c405876b0136027c01782e31acf0dac1b38292963b0464561405d8a7201cc0798b1d006a359c171805d1cc244c455e4b1d95de014c7308abd173e2c7458b4e618a4a440c5614d679ace0176568805d152d359e01a8d67157a08e448c809a9acf48445614d6596ea0bdc68ec36b06ce011c1494b9589722a4248cc0310a4a1da43b68e430eca246257ec4b902311e2e15f8ed082472d645ba878b024611fc04a836b06da2bf4035804f00592bf657e8d1d096e2ed257ec0d3152211fc04a8afd009a3bb40288ac3163b01341b3836d0062161409f814102c206c480a4afd976a2c7468e41238f162dd457e8122963b2b0c86d8b1c94ff1e5453f84b717291e5625c87948247034c53581229a6b1ca416c412395222e8c58e8ac305e2048a57ec78b16ea2e8c1b48afd15d2359456185d101a62a445da8b37096606d48448d349acb120404a836b06da01ac025802c9a3b034c5484afd95862e8c0698a9109722f2c73f91030a462ed457e8bd08f172dd4066878b0df6004c42a478b81a6025429c836b06da35945e88a9101762ed4240806b005a01240228ba3163a1e2c68e8bca9acb0e6c1cf822f17a20334734853901762ed22d9c4b10d6e0e7c2d94d29806e3b2a692c36b06da12047e04d1d83d6086a685c48106d60db401f8fc099cb160463a4cb583da086a63ac03f030a431a604c36906ce2f9e4af895d07ca25825e6c2ff0e19086e2e4821a96d329e43468a94907700e417480a110761da40058e411e51107617a82c10cc2107414643d7820e0f5c5b44513809e144a5d3c4551ee92d462338ff68bd339842f44b41979a1e3258cc65505930b241474b11820e082257dc1b51b012be628a8fe8953f00c41bd804b00aa3d7c03b82a902c23bac8714a9b8c0e44b205dc0bb09360bc4025866b05820a3c13d82c88ffb437483042c984f2421205dc0bb019a39c205dc7fd01760b247c28cb501a62f9c25a8a9b192506261e2818895370b040698be718ea059c01980550c7a18947b791e28ffb0b2405d8c7501a62f9c6498cc32166428c65a40bb8592126c33587fd01762a7c1608a9a953f034c5358b1881771ff401c82c10592149c25a82f100c60e1c330828d15b6444c3838e9106de0d5418a80bb153e3dcc3268af90a322e0c5a08df7035e3ea46914af99ee62c4423e8d291aae44843b4876d0fea1d643b287ef1b912a7e8898039181214645c18b411bee06bc7d48d668ffb0b2406987fd216631023fec7fd14d712c481947fd85820b243fe90271a8d1ff686d82c91b5a0b245a68b5122690e263fa880123650b261c48a6b0966149c06982c917ba2a7c0698bd920de2fa2164c38914d61ff41648a9f8582126c3358a9b85e2198428c828d1d22406c1aa8655174d0b26293847d05922a6c54f8c771e5e19344058809101a1d643f690f685930154259852720de41843b187610eca0b223fec38d07123b24535438994d61ff41c4438d85e2344a1c4c52709662be473f82c101a60bc41c3866122260a3456d8e9106aa0c0405d871f164608341c481a907192be60698c0105e23c246158ce5170631423fec039096601543fe8e7f1e1a34d43b58fa3013a06c40e681b505c60b0456d828d070e19848898e9106aa02ec0d48d1d170634923fecd6520222be457d84b31a5e33b42fe87fd1a16258a6b2d0111aca3696405880d0ed61fb43b28fa3237204748464d6589663c24293918b0bfa258c59182e91b4929ae5358d6501a642cc5f14d659aca29ac25b80550582149c1788661051a2ee41b3913518e641843b2880d21be1c7c65b4d6594d6325a56bc80d10b929ae6b28ad701a643d45358c0714d244d61788faca1eb149c771876b10160b0406982f10cc20a341b38bb91f5a1c7c3228c430962437a56bc4b70a4e440c86d803105820bc41c38661051a2ee41b38e9106aa0c5405d8fad05820bc4146836f0cc2453438391131772352428c874b1682406c69f8ad71f52347a6b2c0d31aca3094859c2c1204f134c3224d6585e20b041c38661051a2b6c5dc911306ce0dbc748835501763eb401887070e3e2c8c1068da303523ea46b250118966181c38f896319630b8c33042c98fda1fd440691b9205a101429e85650c4a163c2fe82c8875701542598809101a1fd43b28cb120590b26069863d0b620b240c8839f07563f6c6644ec998de12cc2938c95200e1fbc4068ec90a793f6e303871f0a3217ec882865e9beb14646fa4fad9fb6126231fc4d30c7d3e5e063834901813e1e43186689f0312dc86d4f73896a436a42ac51d10a93cee2e487fe9dff002c170494d8a36025485985c903d62532769c3bf055d010e23f80431dd92a8e21184210e520812550caa315420eb2768c04124293b262ff8c969d5b06ec6bc4267843e099a747c6e30b61183e30782709d0b3a140e081d91a493a0e0d282029cff3b247974a5b839e296a726c5810ffd38b610681ac9beb1ca489a4d29838e33ae0e78d5699b348346948c0098a30ba461142df86f60b7a604cd2d1e1236f2593c581164d2c666288f0918110b7e0258b18833b06640ce800b09d20b7a625c05320c1207e077881e88170a3456d840a9893084477f91bc9633122c2b28e4c960b2b6c78d4a4f8302293a571c50d0b921604741481f83e211ac76947fd8bfa3e5a08ccb350231) (ReplayFast.packedGroup 6 0x39c2196c89f11360f94451424b8a2a3f32124c521209212820d2c4d32071054e1b483670e5207e4214405d860a20b2021c043049206940a9882b00ba2f4418282fb148109260d2815300862d64211805d065214e41ce839b0ca6092429b824b196a1acc3b5880b179647a42908a4d1769092629c805d0846054c0d28aef065202bc07b8303133106960d289790491092e1cd839f045e0312124c05d0d1a2f420d2c05d0d1a2f440a98653034a148477c8bb4834b194c359876b10161dbc3d280430e4201740a98b5908460ca429c86af07361adc1cf8981179617fc86f84b104960cb404a8537018a083c124822f02c206940f290410b1a473c2d9432d8a720174194842316b2010c0a98721049612c441580f7084a0bec19644258ca61c8420c898b0a9e1cec344424b87c60da41b3842508ae092c10780c501ee25bc4af895d0d921bbc385896d10ee218c85740c58a6e031471c498193022d640e78bca8d672604021882b0d65031678180c49303108c56146b3813e06c417d86b282a70e7402e832907360c840a98bcb12f3010c32986cd85f6155a0a9c05d073a010c194839b0642194c18f853710562d6421189790d9a202c3b587ed23ea1c8416a897702a62ad455b9007153a26042b28c7514c20eae01a83aa930346e42458a61005e197c02f8eee92f301741948521073a0e6c1908653063e14dc5da8977873a0e6c52641538962194c8e782d502a62ada366cb590bfe14f41b3804300ba0ca41ce839b063e0c8425891cf0ca61c8416a888d14fd0b5628a865e82a712cc55a404380ba0ca41cd839108f22d642118539073a010c5c6845902a62ed436680f7063e0b544ca865b135e1a3477c882d86062bd2366c48107360e4423c882d073a0da41b3806b15ce3bb407d804b05aa26744d08b0d1cd219741f78f8d1d0630220a9c36b06ce054c24d805d16b22e3422c842306520e6c1c884790a720da41b380fb133a26844d689af0d9a25e41f78423158620ac04f87690eda1fd43b2897692f312c481c8a7e92ef01743468a911ebe25d6755902c8baf0dac1b38153808242da021c42302a62abc29c805d084620ac0a985d706520e6c1c88479073a010c07d8a7d130e3bec3b6876b0eca202c4ba8b810a6a2c343298a4c92eb12dc42e833b1ebd010e41580410085175e194839d073603dc18f8f1915b9010e1b5836d012a017c692802d00862e045be84b309be23e20a9c53900ba108c5ac882b06520e6c1c8847906d60da41b3836d08b227740a9882d130e23dc07d80f700be00b401f820d0bde175a415c42300ba20ac17382e5155d20ae171842306ce25dc4ba8ab5105612e44468a609057108c4ba8ab508f60174359882b157a14640ff8729153a428456586070a461a348e2864d101620243ac87ed0b723b048b2482b884625d455a86b303622d641b5836709c22a74025829289c317fc01d906f0ada1384415497785ce01724bac04f05f6359a446c2fb1e99141e25c8506905b025475d478b8a424512359c36906ce1c8421444d5808e0bf4149432d89aa0cb44c38335131d0cb6197832d135d13564c0899506722662211c2fd1a390d764e280a312ed0b6625b906085ab0da41b3821b933a26841f889b082eb12c471b41238966046202ecb5902462dd46b2805d043605d454b82110a4a0e6c1cf839d032608ac29c836901e62984446897902fe0f443bf8aaf05ea25d416a82cf12ee0c9c3298557157a16fc403417595de06d4292821102ea1e2c17182f5013e1da47218e41016a001c0cc83d1171909360ff8d3482eb06d4108920302ea0e6c1cf8193045614e41b4836701e625544bc83d114fa0bd40ff846d154505d60ba824d005e0bc46b3424d8a4a06d404d87691c8639046248bca82eb06d40c98aeb0bfe16fc16c8ad109aa15940ba820905ea093463a8a64849b17fc0da836906ce44043b787a50f6a29c4383842308ae09340b090c7009a0d7226ac5e3234e20b4171877322021e2c5324175873a0e6c1c886b306ce0db40a08175009a29941aecafd15c10b665758193022603fc77182050ed21dbc72087b51e5229c456e870705ea0b6202ecd6516ea2d64091805d06ba13545618b371dc61dbc3da820f02260da41b68a6f035e083417a85b9038e2f2c2ff89c30bc9135626a8ac293871c1c33344d580ba0e6c1cf836906ce071c77187690ede390c3d284d514de08ac5998ad5138e27242ff852501720b3c12589c307ca0bd45c64a6f87360e7c1b4836d14b308cc0d344d59dc61dbc3d287691c86071c0898539073a0e6c1b5836906da0814106809705ea29640d784ff09e229bc19384d50a4a02d4028802d05ea199c20d835506b201fc0794a6f85ea1c848504a5987360e7c11944d586d20d9c57585ff0496115c390842286bb048c1cd839f06d20db459b85c9046606ba11cc2e91025086e178878a80bb0da402e821b15d208e42c48b2a847313541b48ae915aa29641cd839d073e0e44550853906ba33940798a6f0a0e08e41718919224113561b48ae909623b9459584b919ca29ba10dc51906d20db454e8ad115ee149404b821b0b9206c40f681af1606083c174809f0ed2390c86080b916160c347c68b2080bb29ac02e8b1d09aa29945688ad515d62a5c04b8d0b15ca148486f880b0ed647d4171878a89ab2b0c7308a8b173e))) (q (q (ReplayFast.packedGroup 6 0x13360298f4923da1da20d0c03f0342369a01fc4cd007e144617e8414807f133428b8caf0a2233f40f08d7b042206d42668039224241ac3b48df31c86153461e803f00ca426c7288dfd1b9a182e29590bc8a9b07846bd8caf0072144467e906b1be6130c0da91210ed2390c108850d02fe14ac3058dfc8a2f22c46f644cd8a2233f46a284cd195e00dc0f08d7b20d616746f944cd83c235ec28b84cd1bda46c42968df30a9a30f407091ae8a9b12d478545178962136c7858c3c819f033c7b044cd899a124a288c531236107860f08ded044313347b141e18c0a16746f981e11b4e143411088df151632bc6a28f73187a136c7a2850d0c0a08845458d450b3a37cc0f08da711be32bc7b98c3d0a6214bc67e8dfd0a223b8a110c59d1be607846d385650b0235148d885310a5e33f46fe8221195e071c7b99121187a14463b48e431e2a15346e64221807616746f981e11b4e07ac28b8c3d096a059c7ee906483c307847c781e10a1a269c65780e50a2202ac00b8220934f07845518c3d134e33f46f6850d0b9218342f9856517162e3c2ce8df3237612d47ca91d71d69269e29880d9134d2a8e28685c90c1a17cc10e808909b6062c2b987158b3616d222ecded187a17440e781c303aa369c6bd8d450e2a37dc55787f30ece35ec6d38099036237b425a8055006a2a8c29480771ce6058410f80d908b92abe25a803509161594554c1810c263cca551cd7b1bda12d402a80350fd61fcc721876700ee3bd40b08da7013206c45c58b8f04d6184c739821f01b209a238ac5d1013230f425a8b8b171e076c089852103022aa473987150a7e44642fe85db21f22a8c75a8dcd0fe60cdc8104715896a1c52554c521096a141c55491d914a52aa605785210a72026425a8055006a17f42ed8aa30fda2f147bd847701e92a8e25991b68d1703ac26e868a8117005c00e808a95431114228826e953b32cc02d8c64952b133454a42218b9244cc0d691e10442447a54bc07904d6419254ac5851e952a4684c8776951717240f385f287af17341eb461b8c363fca541c0371dee3abc77e4a7d8e3e3b1a2fbc6670bed29e6422848c94e31a34721880923d129be3cd8e43189129a601c847b0b7e29a2532c7770fee202c5324a698eb21da44b1430f8ed2390c3ce830e94cb48248b34a618f2a201a52ec87b215d29360e18fa294831a34291854093bb00c405049c983d20be23ecc3d11eb61f6420049c7842243024e2c04b06f60a4a4e1ccad18e206fc64046218caa18824cece6708a203024c0ce6b1dba25e60f780f892eb14d452e49638386026a44dc4b70a42440a0acc55f02b204423dbc04720391e8617391f48f2b1e843db8f3c8d6f372c81646b380d614d425545d783ea417a02ec1a500ba2e8a1b6c36706da3a6a26ac0051cb50ffe2928f9a86ef174c811436b83763da21afc0d30231017602e825786ce054e178922480bb01740a9868d04ae108c56591c11585095e02e8153034a175c021803904ae2da47a182e70eda1fbc1af889b14fd0d7e75a856506be2a2c8038a690302012c863425782a60b9c12b82a90972010c35b839f1df63ad43b685650eca185403d838502c2131c1bb425780860d9c146897905c6185412b428b89723ad401c8efb0eda1fbc24686cb0eca1da43fa897521a9095e25c8eb50aca2bc43228963098e2c2c7848bb082a7175c12b828b155229e425c804312f2054c57f8eb51e1215941af8b6e84af29e41b5836704ae13545544257855200d425c8043073a0e6c0a9809d1d6a3b143b6856500a20154029876516ce2b6426390a90a6a0c8412b838482a70dac1b382e305d20a4c5b0804b02a61aca02ec5d707fe0dac1b3804b12f20a4c15482e305fa017453c8a61007202743b887c5067e0c041828a95206e1e5484f8a8280bb12e401a91dd176a477c1ce839b105a0c7c56c903700ba227a4bcc36b06ce012c14849778a3a032c239428b86d60d9c02382fd0515227e19f87c10f861f143d88765101e01e429f80091c8d0ffe2eb897707fe1e5444f899d13022b2c55b8a972162471244fc5d712ee0ffc4e18ac30f2a25e444f49c3808626c60658e70935f07d48df43ff80860e741ff89af01962c324d7cb95130325e423d8043130229e45348a952312148c326880b10121d643f685b90916401c2b29187151526064d78af513022de24d7c47b0086148c8e2880b10121fb4721848b0aca3e7456890070c9a2bac3ac86090b72445a1ffc3ff133a2b2c5308aa9152e26b625c918921ca1e724cec979133a12e44d68af516f20b9c8aa49ad89720d9c29191c50d42202c40682e30ed61fb43b2809b09160a3415491df00f60474568499d94f22a54532898b85ce204a1ffc97900860e741cd806b0a6a0c84586824f1eea09545ca8043043e262c1ff876b101647145e843ff86d20d9c04e809b05c610841ff498b80860e741c88fb092ef175c4bc889b12ed2606292805322dd25e601a803b14d125de2eb879512ee19ac4bc82fd14c22aa454e8ab723ba2174155880b10121fb43fa91b9091a40b42b7c56f178525e61b391c1051a29847838ab692ef00e444d8795113f227c01c909f1769227e1b382e3051a0aa41738a7923ba2d9a44dc5330ca625da416c09506d60db424091ee9057062c7dc46b395fe3c245b745b38316137c7e5442581ba) (ReplayFast.packedGroup 6 0x8646d341758eda1d9461e8f5f1be605d48d28dec82eb1dac405803f1bee05d41788dcd231237f43b68c3d0eca3d7c6f9808f1d1a33f20bac03f1bee1db461e87651ebe37cc3b5880b011e33f40ca803f1bee1db43f78c3d006212340478cfd00922e445c680d71b4e05d410cc76b10161dbc3da85ff039e09020cacdcd23123a346fe41759fb637e2047c17505e202bc024803f049203cc11b8df7195e30f4018817500a614945c58b8f0a2e15341688d45011e202c404880d0ed6390c3b2809d1f463e6c05a8ef500ee10f414b8147077a0e3c3d18219032a258c6fc82cd08f611f46f68f8b1be5023e01f8df7187a01240ba8249195e02bc07985170a9a0b446a2828b00a611dc31f8df90c1a1da40c08e43011d18fe38f866714f9183661e803f1bee09246578fa3015e012407981750a2e15340188477178a294c1688d45149a176c6bd8ef3237237b22a6c525036209746d442d1987a05d428b803f1bee09246578031015e012407985250a9a35ec77e81bb05a1153661e81750a2e02bc024803f049203cc6fb8caf0a4a15346fc81d522520b4684587690552390c23b82d08a9b02bc024803f049203cc61e828b0b9229f2124c175187a014c01f8df70a4a012417b80e30a2e369c124854d1a8a059c8308f0b1f8e1d946bd820f101a437c3f18df88a9b05d402480e31b4e30f417b8517007e37dc02284150e1a37e40f190e71af509260ba804901c6369c61e82f70a2e00fc6fb802f00661c346a281e3082a35ec8738df882eb02bc0248c3d007e03d41248ded02ea00cc6a282fd130105d66e6803f1bee149461e8053009221cc3bc87650eee01f41248ded015e03e407a82fd0932417c0ba89810aca06c40ee80791a8a35ec15480ff06d72d241464249987a00d401f8df7097202bc02480f91b9a03d4029852510e61ddc82f87ed03de07dc2458d450ada37e2024cc3d0092092467e828b80a600fc6fb852509e22e2c5c785190a3a14546fc8caf1bda00c425c8f092206351487e8fa3224606c46bd8fa5041e3a2405a4249807e37dc1b58dfd0a32147428a8df9195e37b425c82491b9a153401f8df705ce0a2a124c03f1bee00c437d824900d60b8c6f9875d1136369a2a6ce8d1be50dae01f8df70a4613c428c851d0a2a37e46578ded09723c248818d451b4e40ac6bd80eb8c9a29a2024cc3d01d6373402482e306d63f7c6fe4543898e21ba1b5cb8d17220b8c7d68ded006a00fc28b836b0a86202c3f6848b0aca3fb43308791058202ec8a686a31be5150e01f8df70a46462c2fe8543221a0d646f9854988ee02ea2a1c66b007e2e445c6831506263fdc2338477017637cc263859923210dae171851702320daa28bc03f1bee2e445c684b91f5a37b2024c0eb187a00fc6fb8049195e145c25884b9207237b228bc03f1bee00c404e8dcd0a2e33f417889188a2f00fc6fb8031013a1dac40587690fea1dc43a882491bfa471428b864d05b60bc41c382c104e63dfa28bc03f1bee0c04339910d205a37ca124c03f1bee02743b487f50ca61bec18c853700a201ac1248df2809330f40758dcd10aa01246f6803f1bee12e417b8989098e04521b5d0cf195d03ae61e80eb1bda00d401f8df709720dac6f980551ce232bc28b868d2312427c43291db101620346d282e303620aa43f687651a8a2b6c9034517807e37dc6fe828b09bb0b8c7ef436b987a03ac6f6803f1bee0dac3468dfd099b18c422ec4c70c750dae01a803f1bee12e45c58b8f1ce232bc1b58cfd0a4a459c8ec915486d739c4657910d060200d401f8df709720b9c75a86a1113e1d3c365852305562f0c6fe8631137103ae61e9001195e03ac01f8df700620b9c04e876b101621748d28df281d700fc6fb80310d1a37f4173809d0ed21db43fa876501d637cc02a84b7205a3bd431282a90c7d03ae3f480130495038629084b710d9022674c831e807f06840758caf171e2e2c01f8df90112147c2978dfd0a5a37cc2988cfd1e2a1dfc3bb87ed0ef21d943fc89251bda0dac61e80e11ce10dae23e8035096a122c2468dc90ace15ac325880681d7022401f8df901d630f401881731be60684298852f19fa37f43ce87770ed6026c492845c8343143c42c40eb8a2e143c044803f1bf2136c308914b1bfa216434585310a5a369c67e8df322720c1c80740e7839e4012072c4fb0cbd036e3089008811300fc6fc8dcd0c2e369c04480e701b603b46578cfd187a44043b48e43034213cc2a1850b1bda046425a8df301d618c40728ef8834306846fe81e18a5e21620d0cdcd0112039c657803f1bf2185c6d380ed187a44043b48e4301b63fbc67e40eb9fde37f2072c3490c85022630b8da7007e37e44928ded09b2152472485310a5a37f467e8df3011232bc0e7803916c5022606f8855187a011425a90a51a8901360268a94807f00fc6d380e5187a02245a28dcc811303ac6a2803f1b4e039461e8f71195e07846bd81bb011237cc306850d200a33f426e913681cb03ac6a2803f1b4e18340f08d7b0a1a00cc26680d901de039467e8dcd195e06ec1b587770f3a37f480281a11be5145e4928dec899b00fc8e88da681d703ac67e803f1b4e14343068f0481d700fc6d3860d0a1a03ac29591bb1bfa0686261914a81d700fc6d391eb195e07cc306858111623e246f681a11b9a133461e80eb1e21)) (q (ReplayFast.packedGroup 6 0xf143f2802d00820642099c61f098e18da096c3470f9104561748ff882230f140968110810705c41528185206608ac04187b702660ca409a83670582169426c84c7022a1f2446587e5050209e42f982e9158e119a3e4c8130c7905c6160808302660ca409a8f3906a205c22d2c8cd11ba169436088131d160a6447045f3939e279443689da8b4b2344466886d11b908ae1528083026604d4505822b0d96286a115c083026640cc2d28a110456221c51586a9140204d450585f3088e272c8c78823110a066a2f9c1330d52020c8198a010456221c51586f30b4a28441b081351416154436e909d0dc2066c510887f100a186450d422b82661aa404190331402239c47281351416169450885ad142a0604096811304f21f94034822b139605348c78823110a066c515873914521b1c2ec881c81071414819825b025e081c2c382030a36020c8674587878a1f22282c6a9054a04b409781ad09e2161a152d033078a11dc2f9417186862462099c2c10c7a2ee41788505036240cc35483c510260d5c130808303221364263813302e2236c05680cd09da13bc27982a5110e01c4344908f0fc9236e09681b1078a0d9c1dc80f30da606b47ae84ff054905c61e290330b5a0bc40d8813506ce17d4368817104f2119a467c1810d5b1ab44678e8503aa3ab2467c6ad138517ce26f81908a0b40cc2d6850509ea025c04981b1026a17cc23b83b89197236c46588cf10da239248cc95712ca256c4b6886d852e21b246fc1d51a7d23262798ade91633cd46fb489f8dbe1cfa44dc279051d08ae223822a910f1b7c224909c9027111437082a3213908ae52c822a8f93096c09781908d4f1a9c0c0837e8d6304bc10646ad8d5a1ac463681c518ed1ac60de87c88d5b074c742411186fe1ab408842a585420a943f246a988860f6c35486b11e4220cc1e2881308f121b63608e8a90271cfc1b382b9100316b432247fd8ffa2a9455f81d115651ff63fe8b89039a2d523fec1cf03b22d1a354c25304b61aa422187fd1f4a0f623fec4f90b9b13fc2e640bf80d20c4c05f46a9878a110c1bf86a907b519ce3398bc28fcb04cc77445cd89e21732336c66d236503862908035096a015411d80e11016202440687ed0fea1d94245912700f2159c0a483bd119216423f1c03520a63bea0a1c05b0a52050a3d1c03d019202a2385c3e30e1510fe33a843f0dce21ec397475386c60d943a94785812a14dc72f47438e3e17d2381c5ff0f0a437a37dc663209e1c6433046a38cd638c2349c6750e561a4c42788828aff07ec2bf45cd87b20f6c08385cd0599023e292808f110d193e36586290c4e0ef43d4464380aa0382310c62f0c41183685d90631ed62ab43b4457f8a3a0bfc3f24463a2be3af222fc4630706117a2b9c6c3046308c4857454d839e071c6a14517846e02ea153c2b7054d13762578974899711f486144bf820e36521c7c2f10cc10d7e1df921a863b010c5a642d18a523df2166c0970e050a2e2b58bc28483087c06b8e68843314845388f1482eb014c186917682871a2434183010c4a050a061c0c3063a3f8a028c1c30a5608447d3876921fe00040018f6c809311dc3a1403f82ea01446578039043237f4024803f1bee426c6f9852109660d7c6e682411d9e3ad404e85fd0aca1dac578880b1bf2437c2d98da682eb05d46f642198092086459a8dcc849312cc5674219809200fc6fb8051195e1a3410c82410492135c6f64249807212cc84f424180a20b9c6574219809237cc10c84bf1bd908666f98051195e00e401f8df70d1a148c02484cb05ce3d0c409877119fa212c0cacb730d6501460248051172633f2028c2fd00a105d626b804880a300fc6fb81750a46012401e8b91171a037c28e870d1b9a02a406e8da700a237e420a81eb1a8a35ec10890bd0eee1e6c5a985b90ffe15fc2b9904c80a305d402480df1b9a00fc6fb868d0362148c8f4880b101201f43cd8e431892397478a8d7b00a200040038df303c6351425f8ded0ada43140924175a38237f2047c80b14de2022024c03f1bee30f4024808f19fa05d465780cb1b4e065410c8df300aa14841208df921be20343b290611a8a09247dd8dec849300fc6fb82191be614840ca8049011e33f40ba8caf0196369c1208df921be20343b288090fea202c3f68c3d08fa2e2c5c78035091612346e490c30c9d090661e82191be601540ca8049011e33f40ba8caf019a37340658da7007e37dc5c88b8d05fa171420a8dfd1a8a1ff48c442198902023c67e80950a6a05d4657851d043214242dc803f1bee3f3c6f6847b032a01240668dcd1d1a37f42919189207e202a10cc175195e00fc6fb808f19fa01ac0ca8049019a37343298dfd0a464624346880f10963ada0cac175195e30f401f8df7096e12e46f98fcf1bd905d60478cfd012a30f401f8df717222e340ba84b7097237cc6f6806b0a6a23ec7ec8f1682eb30f4018808f19fa01240ba82191bf243fc6d380d703290866024803f187a00c40ba809d1f46023c67e8519043237f41738dcd01ae369c05d8ee3036a37cc6a28aed1af5086661e803109ba02720cacf431b9905d60ba8df917222e347ed417582ea0aa43b487f5007e37dc61e81951be6200481641958ed6202c01f8df7011e33f48d28ded032a00fc6fb876d0fde30f4018848d011e33f402480d705e2) (ReplayFast.packedGroup 6 0x9622bcc2e5007d0426084804b03fe0dec2bc81408cd3140c3929090845f2674117461fa3122f0c81646038d1a47748c482a910160a3c3d890948c0303c483345f780a6455c3ba8e5c8be7015449f80788bbf0dec44644d585ce13547a145dd92ae25ac19d89608b27046c0b68755215d11462288b5e84bf097c051820c888311048c79205104622120aec15d22d910460a7802482df05242a8811f0b263a040b743dd88220f722c3c0cd219d12f6172911a89531ca42fb4463827604fc1bd8208887712d408c4439896a46ca1eac64d0a4e201a1e2c25716e90e861a79026870706d4108895486c30334735435f9c7a3bea04ec031013a3d1c86a405780ae470a15ac0310d410ace4cf83e513550ac63f48013097a13cc24a42639192155a129c35f077e0aca097c12f196d08ae020822a837f06fc63f4083806e020a115c2b51135065e01e870c83130ea4536412f95f636ba045cceb1a590096012841708261982041c1d52252416c095402581160adc1e2808301160e8423c802503023a42012c3c50106022c1d0847904c21aa4012819713560f14041808b074211e413086a9135204bc1e2808301160e8423c82610d5225fc1e2808301160e8423c826104c61aa44d28083078a022c1d08479046e177c0b88188832f00941e2808301160e8423c812f04a6098411585df0d8e0fd437782b110ee21c443187d304b2065c04183c501160e8423c825304c225ea12cc43907a9065e0c48a4707063af40cb897284570f14041808b074211e41308263136e04bc0128083078a022c1d084790302020c1e2808b074211e4130823706fe1aec2ed822b137500961e2808301160e8423c8261026a26d41e2808301160e8423c825b04c604d42fa8261136604bc1e2808301160e8423c825b04a61aa409a85dd004a28cc52a8439032e0fd43778ebd1af21f5c369887906fe1aec1584025825e17741e2808301160e8423c82530d5204d435e825904c2177435e802510c2200c4d182b187ea10ea12cca2f146a10e40cb83f50dde118c21d412f878a020c04583a108f2096c130813512ca0f14041808b074211e412d8263025e09844b48707056208dc2ec896d04571b940b8c8310c0104be041808b0d5204ba0a6c6c108c904be1e283a108f2098412d813512de1ce40a6861e822320c430140a591ae2364016408b8116029412c8111026a04bc1b08a1b026a0d843608a08829b2594360896c825f020c0a6873d1d22022c0528259022205c41d288870d520d9c0978ef10456061407d80f108d314c426c9008885b19d488e422b8952257a097c11102e2022c0528259110e28ac3548a010de608ac4fa842d074a020c1b384691de2288c34985390b0e25b4154812e88d3280401f846905ca27b2234ca2b0de60a0c2f98261025d053604580a504b2044444386a9026a05344fe8a1f1412286c1588464829b04d4088808b014a09640a683618d7e1b2c505414d826a1aa44438171085a044404580a504b219840a68469050604d434781350cd20d8450646698d4e280451486ef03361764334887e8d4f1b94232885f245a280a347ca2b141e281451686e50bb21bbc430866990061c2230fc95f0be725b4254c46512e111a650386cb08d10d86505836113a50536330808b014a09640888171088e10b4115888701061aa409a8263095205344f889f913ea27cc365828306c227420a6c135085a12a40a68a1f1412286450d8edb05623d420a6c42d09521b140a68a23144e0d8414189d486c30094916885e829b10b4254814d0be628120a6c6c5085a0d842f98a2b139a1b5c14189d9052e0efc012885f0f9605342d18a128be719d476d88811106218c427868f0d2214e419986690b0f25b44eb808101f512a65018a2d13ee28745128a290de619d43958f8711010ac636086c71451096612d920e814b04d4052851b20be196480f8503128d06261df8a46825f28ac4fa8a2313ae066c33a82970666220434987bd0f5614e405782b100e603e2052c08b06ce05c41d28ef120be04bc103408b82e2111c3548135014a13cc28181ab035e096c32c812f0b0e005c80f86b109522b6c12c84df011502960b884470d5204d40c484f1035606bc12d812f0b0e02943ff820c814b02941638ada8313221c0c486590e7e06242c3812f04b601042d686070d621914254c283234202a2234ca1513f6285c232c6e5032321ec0cd418984561aa40b88447035613e40d3801d078a1b4c1bf86ab1d22221c344873f0b5a168c0c8411182e2111c11588870d520f140d8818902221b4c0d381ab06fe168c00e84f90a061aac2d68689032312a431b863a82230624131873d036204d40888465012617cc28084f308d202b40098019032117ce09a818904c61cf423285a58a3a197a234c18905062002232c1b1077223248054189836205c422386a9026a11940c486d308d21d0c1dc450584f61ae2234c1b120bd062623281b103121414234803e8a0b00fc0eb81d11a6111a66e181c91ab911962348170868f00fc190c1d31a750a9660d8be9038230ea13ccc8b007d05c61e2808302e108ae04183c5088a05c623c86a7213904b618f90830641020e096822b01061414088817109de13d413c8477032108ae1608887010613cc27686890a0a044481984ef09ea05c45dc909d08ca0644099863c8323))))) (q (q (q (ReplayFast.packedGroup 6 0x1f9c71a8839111e22840d1888b04860fe422f413587ca00fa098c111114a04d447b825b083e00fc09a825b026208dc138831d11ee22840d1888f116610cc23088bc863b23dc45088b9081e0cd444c42718222468c47b83e50dae0d9c44e425b8222468c47b8191078a1b5a122c435085e2472098c1311179064644b8339117104c612d81310322044447b823f90f61d12098c8f7026a044412281310cb222bc45288f7077608fc454889d148e223c43081a30f8e22841f2837084b704d412d88f70da2227212dc8f70e3a083445e81130d76239209ac11111ee006c014813504e2096c35d86cf0e3a1b4482a81c91182237447388d3023e239212dc111026a0914138819111ee222c5ad848509061c4c12d86b88323152c18e41718222229209ac1350e4223da09ac8f709fe00a485c8135119e222a09ac3b9111504461c588f70056006c010802911520d0c11b841702e204d47488889022622f439e83c1117222b434a88ab0b3e229c29d81110dd105c601580290036008447b838b115206443678343087e17ac45685d1113a08dc0b88408882f23dc1f18417113a3a1c45e443f88fe006c24180291d3616321a1c8f7071622a43678191111613bc00d80a7068610fc20b889d07c611fc2418723117a16341da81130ae510fe242848304b60efc35c839112410efe1cc83a508f10d0e277801b0322029c1c588f70a02121424184f706521ce423b846d078a22a444588b90d9e096c35c86e122b216ba12dc4ff00521bf438881ad0771064612d819111ee1b0409b86cf077e0d0c45e811311122274450889707820fb42b9434391ee106c838425b91ee0e2c12d419191ee0e2c0c8825b915204c6098846483231b941c58191068622a444488b9117a226409b83c1087e1b0c44e419191ee106c12d87970dca1214241872f08f2104c1cc8391103a1ae437e81908f2f106c1a6872f874a0e6c36b46e591ee1ce445f4191913a22840c884088d830e2c45444658d9e0efa1d9c6cf10f5096e128825b046e23dc1c588a91112223c09b86cf077e051c44e8113076605b43cb886b081342bc45e43bf88fe120c2f7858c87170e2c47b8739117222fc45e83bf0d8210fc23288991142111420445af90462f521c5c8f7112616bc39c829f1172208c45e86c10dca217c41f8eb911660a7c45a88f70e7222fc429838b0e5d16be449856511ee140424184f7090224f434186390e7a16ba49ec73911ed249e174803e92430e6c23c4919912622e419d88a491ef1404277865e91e71bcc476d0ab215d0a7e2428481053d23961da911491b70f0437342458056006c0108029114a22b4122888884af095c89a4059836a016246cc035233119a632b866891af0b9481d4331876e0cc21fac2f523ed0f5623e83d4854300e4246425987ea0962099c2a102650c6e2979008854f0c6c15348cd896633b2168c03105a10c3e018830e80d300d487e401f80d2007a465c47b21e123262908f6a8c7f146431f483b838220ea270c1cb09c1230e461893c918f0a6c44c440d881a3c82461c489128904864a484891281046e090890b0236231a0dec8c3037632a40de8c82918734fc68f81c118e52076015801b1039223628084f7110f111490f488589de006c05383510159220e367858c852300ac00d82908e4f1c9c186830519e121fe02e8b9890f71b7c37b894e90f30b9c65948778bfa3b32438c2e7208d21b61e8819c90d340944a1823d1f911a8634686a09063390c3fa9208904f00c476a429f853e18da411c8b50ce222fa40ec6d10521204e4938920900b201447b83ed120d20161f383e511e5200644e83e51141067e346819e8fd312cc294803909163ad489287eb065e4542306c4b30a52183489047e59c8a3bea35fc1bd00761afa02cc00b0012390472180588eab0a04144802c889b0c348b44059842201620ebc1b10d5a172c85c41c983ae11340e681d1039231da393cdd506063422228c47b100d0f2e1e58450837f1d540df8ca28ce711141a5854c84630f04118454d84c23c3a0ebca57089a31bc0eb8c94889b11342a687271959113652b8c8e87bb0a6c33941a3834611341ee434d878e0d3423c44138786104c23c47d782ce44523e5cf0f07c63a1a230c3bb08c221a478e469587820524910878d0f2e2f9443585910d2a1b9a090c121023a230a1b9c373037632440d98c828f93051c3e842318d86046c11842a38d060a8c34447278396074463847178ca61a0a0f3c1e715c519a6387865e8bf31b8c2da454789f213c42a34451853a1142131c72904c5155e2c08a9a84c7155c33482628af7171c2fc45058e2e1c9c24c857b0a0a1c223dec37b05f61c848e641bb8362071c0dd8d6b1e5a1d523dbc4f923c112a628c84a8894f1b8c37084a6898714b426190088f5711bc3908ed68eab06ec0ea8d8e8e4b0cbc8ba42f98d1a40ba0fdc1fb05f11b1e28084ef05fe1b1c332470985f6271236bc70f0e32253a363c7170e4e253a1bfc6d106fd1b1606589ae8d7f03fc2df856d200e1fac3f88e410f121ed489746b18a4212dc86f46ab852e0ccc7694677853619dc4294331852e0cc4157450b8a161242354c56d08f6178c41387590c8e198a353c2f70e1917862dc85e08467079c2e48f01097e08ca1b0c2ef06c11a4e0298525006a12e4476468f89721fd467442598dde) (q (ReplayFast.packedGroup 6 0x1404042c4ef0cc500ae01085ad0222006c01480850b4e04fc01585ed083e097a015c01b00560a4a042c70f0042006c01480850b5a04e42d381510236017458741518052006c09c88dd11a6230402e811f161d021628084f7010a456436b4085810a0ea436b40858c2a1214240863702aa1cf4042863d02e20544210803e82e304441a782fd01f5021624284810c6e008408880850c7905560aa8369090a120c1f083df074a1c4a0aac4ff00521c8485c4151900a244c1218904826b1b7c01081110a0213bc09a80850cc61b5c17182a9090201745d48a8705fa027455c41358dbe1bdc09a82908263429c59d412183d22f32052c3b710350096183803920a1008627b802109de40f2010c021014a1d1483f80210222140427b86150c8a00943448349238203ea052c8f70e7a23dc08880a504c20f24322802506a622343908478814b17e447b86d7073e120c2408714804b191414f863a80431404277865f0e6e029436f802109de121424184f70a8a04c40a883b30e260484461853b1bee0f94790802482a313dc2778545004211fc2418481073e19142cd8151008620ac53f4151804204442408ba9096a2a1c04085b48263029436f86f7026a00842428481121e2444244890b07660f1419a863b1c6623f2052c6df0dee04d409880a50e72241a09ac48509060912098c7391255029601080a507661ce440940a5804213bc27b83690d5e1cdc39c90af0a8a248c48989291026218429d80a50f8e044c54240a588fe120c2c684650e4623541f78df6804b245c244891a804300840988745004a00840988746804b0094010891f0262468c242848310f61c4c3688909026a068a012c021123e24dc1b38369121224541f28e868043009439c8151004a0444015801b004200a449b872102aa0d9c1c8839b1212153423c83b5118a08dc12a825d11d602940a3859282ab24ec49a89370a0213dc0aa817112021a2433a8333065e23bc47c829f050624cc484829b215e217c41f8eb90c561a6c2164171804a054449a8721033606441e38170832308c40124155804a24ec49a815102aa066c0c88231a4261b5a0cdc485090219ac3388e31126506461e38501090a120c27b81710e2645645bd4171888a24dc088867308f2231412a83c10dd223ac42f8eb923910556012893b126a13dc0a8850112021a2433a8b7b0dad0546012811106960d4448088f9220e0b3c48a402582220544012834b046100960b8893902a224dc35e8449022200942a688c511b6217c3e9819102aa11e20c8c11109fe00ac00d80210052095412e88eb014a06a412c8e3b122905562418481072e166a012c151126e13bc224850108de009446281910cc900960b88151126e11240aa80250f9624220b8c93902a224dc49a84f7026213bc2a284490dbe04442428481033624cc71989010b6a09840b888ef06660a5c1e2825300e608c407d86c71e1d08c6480811106a211b447c82cf03473c8448a419b82a204c427b84ef0a8a11247bb81710b6906461f1802b0036008401484130832242411880a482e304441a9850109de02041308f0f01f60bfc33241518e7e04c63228937026224ec0b883bb07820ed448f88c512121cf42d48025127224b40aa8151125e11044754171926e24d449d811102e2247c1a982650e7a0f1c49c86bd0dda1b9c42f88611d72200c76d8901088a1c2c23c4171926e24d449d84850906115c3a086e910be21ac41f8eb90fce05c41f18191122a0da437e819b12121b4435c83a51065066e0c889151276140427b83f711f2103c344890112620a7c33b893283230f941f38909050623e20b8c43508b60cd419c890111f2103c0cd8914826324dc322873b123e0eec39b89390d7a1b9c433884f126a1214240863b1c660a7c480866b066a1a42088c13111ee1404242848309ee1cdc0b881a30c4a1a0c45e83bb03220d9c3688111117222fc4118435047e1ae4375872b1102218c78e88b2847f2dec160863c822306440b88111047d064609888f70e6e22fc45e81a30c4a05c409888f70e6e10d412d8191063a1bcc45c889d104623b212dc8bd04b6227452e8171086a22f41dd81a30c4a04c447b87371172208c450872b215e442434d885f07ee20fc44b862b081e231a12dc171086a22f444e83bb07ca44220d1c1a3117909161b386d10d71068e45c88b5034609140b8813111ee1cdc45f889d112610d48578f5510ce0fdc40087ad112e103c3558898848b068c12286e102e204c447b87370a02121424184f7053e1a241e2871304b6227444b83f71d0d096e0b888f7081e200401f424582e204c447b8737022224640c8829f063a22fc44e866b085e23ca11fc919050606420d1c13111ee1cdc0b886e10da2121424183670d721bf412286eb0902068c42f8eb9117e10b439586a31131068e3ea817082630444452813111ee096c2f788a9090a120c38d8711047e22741d7827107ca22841b481a30d72223c37188ab103622f2138c8f702621c8c01f425b826223dc4458723047e22741fc803e84870fdc47a423f91ee04c4388871b0e46121424183670d720e641bf823f0b023a3a11fc4ff09de196474b4131826200ac014801b004222b408888f7047e0444452824311ee006c27780a9014e107c09a831c847f22741b386d1047d090e08888a5117a0eec47b90af10d6) (ReplayFast.packedGroup 6 0xede29080030d620154406876505b2202c2ff847d20be0edc1a98d8303c6352a1f7c3ef0bfe148423e851d1ce2417c1e080c90f163cbc607880b03c60edc60f41db806a12dc29091dd0532076a1f7c0550d6220343b282d907de0d946a643ef8d62202c2ff852108fa417c1db81e306ca36121efce2507be39c40648c5687bf400429c80bb07be378a1b1c363101d0f7e34681911c190f263c58bed04be31ea1e0c52108fa39c406480cd188e310c618868d0a82202c40783b70f8a30544e48341186d0efe6c2868d1ad90ede414905f0362434c2df86470bca1c1c2d2439b868230121a8d05f036213a432385a50e0e17943268c5883f7148423e81fb06a2434c60f868d182107ee3f687b10966148423e81fb21a61e0462c8c33151a2a242e185c111ae2c0461d86270afe302c01d9165091a1b2c7f941fb9836307c608878b17fe07ec1a08c1286a708ec406876510121fd440587ed096600d41cd8191237212342b5835287673e1465d43af8c0e0eba0c8c03503210ebe38f889f1fb50e66678872719ee0e6466f439fa20a17c21cdc055096e148401a823b0052190c405880902ce1fb43fa91b9091a127c365881687331a3458d4331876e39541984391863206a21c5c6db0dba12721bfc6510f010dc623e80350c8646e409a9077231d0db60b3864286d3123424586cb0ace186a1b2c03506c90d9e0e881b918250d962598f2f10161fb4245848d0d9620343b288090fea17fc1a9819086c71f141a0435389660154321902d00f205ac30c829917861a343d44191832247721a8cc590d1a30ca1a7c585030a465a1a5d20b18550ce619c85ce8037006c3aa41578036055a1a4c01b0821057600d815c829f006c0a7434380361e1219cc01b0df10b3600d82cc865f006c284431d8036389a016c01b00590c2e0e18d6a86132dcc32042f98a4219841718eb51d9e15942fe85fa85a70bec33042cf85f646a2164d18910160a4e3b587b109a9000e0018292853f146480d429384f230b2148c30102290a3e163825f01ef03dc8f24279858e2cba138c2bf01a60bc487983570456394a130c2f1170d097e02f912a842f1a3410b419f8a4a067a10bc30721a1015e172864d060e235c3a88e630f621df43af87bf108e182c72e85c323e619ec10b805684b715b42f1425983c6417a12ac77b1f5d067e78a90e5033d094e32685bf07a21e541ea41a98dc21a120a1c0330021000e0a190b30005050e6d881a9000636e41c7871f05e212dc03985390286094c05d824381e6090c1c3414385e23fb4160865302a203cc08c835718be40d40a1415182a20e3a129c2f1096e32646e28f091a66090e0258171858204ca05ac0350a4212dc85680b50eee05c48c542318a4212dc3a69125091e1adc8ee86190d96203414c87650f520ef446c41a98006066e023851d05ee406c16091c11631000e0018db9033606a47c28d96835308fc8088c8c8297015423e885d23ba202c154814a833736e400182431f0a06a429084b70462066c122c6532015066e346819b193204ac1738876846306a402a8521096e2174404880d0fea1d9489380770b1e058483982311921090e001823f8e3e0bf43304231a24a159479541db8e9a2f248924003834a367c00181a91b6208c43b481da846336e402a84b70fea40b431282310ec61d6a118c76b03b73d2464b41a9806200d464841a38556187a0cdcdb305f23242001d1c12002000a0b8c7ed05a6132a093c0350351000e6dc819b024e000c01a80331b66365c695905f0afe078c6d18a491ad5049e17e8db9096e05c40938db31b2e011c30141279b72147402a8521096e14e43318655008e0b2415480790eca203409341718336147425b81a31b66365c8c4880b05ca132c6d185bf02e106a629084b7091e47743a691250d6e202440686cb0ada18643fa87650c46449c46c883d02920ef43e641a381c2148428e8055096e068c03c87630ece198c3f686470916174c22841a38552011c099c28f0c8a04cc31e41918a4212dc247874d224a1adc404880d0d96186414c87f50eca188c0c88bc28337148425b8daf1b8a36740cf80350d1a1adc404880d0e9a449430c87f50eca1b2c3118191880a236441a81491fc1051e387900c816b014c2928809101a390c3b280b7016a455c832830b0612051c74a4171939235aa0aac0bb1b71054629b865306320bc4160905682831a048b9413983b61b4a09ac36306ca1d22095c71f0a321984171913b0a06402a093cd9f1b8e36fc0cf8db882370c346f341118256000c09340ad80b614a47b6800320d5006e47b801b015a1b5a00dc01b08fe2e92056c01b09de11fc27b885910fd02160a085ab027100ae01885f28037006c47b40298a4208ec86b84a0804314841d5853c8037006c26c8020803700ac09a87450036106c088825d010a0ca41df872f00521b5a042c01b0836044412e83c5010a0efc36b40858a0204441a880848037006c01581350222140427b87450e3e1c8439780290dae45641df888506961ff446888e911c619d45ea402987220f141948478803700a4277801b05fa02b2014c71f005604d4088850109ee00a439087190e8a098408d86d70dc2456413c8bd511d2238c33888e08237006c1b3836d087e1ab40a84029822213fc0148849035100ae015811b05060d9c5dc86d68237))) (q (q (ReplayFast.packedGroup 6 0xc221fcc04f07f2016c10b8ca48043106c010433f802e460a010c04f083e332c5668ac9067e015425b852108fa069465d803500423edc216c0350fda0dfc8dc83690ba61e02212d1410fed107e24d8003083e0cfa210c6551dbd107e3c8804f083e06443468ca4883f069414d433f89360cfc001441b80ba0eba19fcf57009e2fb4027879117be126c29c841b2312203c42587c50d1a148458086250f222f7c3d5863d17c20aa418282e5067d106e258903906490dfe2de837e8833185487544178c0e1d0a208c20f0b7e2a0a207c4b70ec21d944188ad68813171c19743f9809e31a21f7c4b30a421da43b687f50eca1fbc8d990d5211a46dc1508299077a18641eec6cb0f510f2638385e8877f14dc683437188fa0dc20d1d1790ed6202c3b687650ed21fd42598eb50e9e1b2c0d190d487331c8401f42f98e3e0be20dfc1bf1a750dc63ac87f50cd90d5e387874085df17fc0e7907c8537013c65c4275809e3292121c6690d7106767eb849882870ccc80740c997d6013e02780c9008e0bbc5988a6b04e90326064819d0966050c6e9419d819212cc258804f093647040a182431ee2000c100819d20be07ac14d419d809e032424d82431ee208040018143238212cc057905f03d61c9c43e87770efa1e6c3d887c506ae1a341df819d1bdd0d5e7b8800304020d5c1a0803e86af37bc58d8d8485372c7c1cc8d088287050c064424386ae03220a1c4b10926013a064c04f04ea023e0f5905e809f013c064809909360db4115404f809e026424d822b084a12c471b82d8809f026424d822b084a026424d808f221e013a047c0990936013c8008143011e26c41214143a002011c14d8521011e12dc2598c31180e417c0fa81dd02863052047c08f06db077482f42d78ab23ee213ac23f01910676172819c81bb07dc82f40c9a0020324706808f81ba032404c849b011e09d406f829b0936347c60a836d221e000a047c0dd0132126c04782759ffe08aa047c0dd01be1474064829b0936443c2c38003011e334c1b68bf681bb09d40648099093608ac06e90011ba5037616b8e7101ba032c8008c1519be470402a82171b090b5e0238e7103ea037406590010a42050c67b82e504a64704684414381fe11f402d88730eee1e6c869879f1e520b5c0a18c3686db00cc2ff836c86a317fc00141f583ea2f3213ac0c9053609d48008d3684eb032414d82752002347a13ac2750536026424d822b20be39c40fa80cb19a2470466d82e504a509d614d80c900b6085c80091c11a99052e19991568193026424d814b0455029e01e80c90a3a3b6410380a68297443c1b8827506a239c4065814b1ae2338c0cf91c11b21052e17e8035008e03fc0a583c919e61a348e08d1887930edc6f14351853639c406583512382357a13ac29b06e20f2473880cb01ba2fec619827518350f262128c0a86e3443c1b88521006a08dc093805508fa417c73881b101960f2480387eb0fe61fd43b39127205a45ec03c86dd029205a414c83dd07be33741b291c119cd0f7e3f587f5205a00d402a87f30ece01e414c917b0a42449c0a486931062210a1eed0070fe21ed43c487eb1c8215b42df80ff0f321afc7e1879f0bce04a43e886f50d9248721e4c3c90536333c1b291c119b50f2614d83b71a790dc614d905f1ce207d406e837087831ddc3fb880b108a123a13ac0ff0076067c02d847d10fa1ddc3bc87ed00221fe48b2848d04ea15bc5b2419d84220f440db819c876f00d4349887d237212343bc8e430d961d943fc88090346455a14dc51105350dc6606803f0d7e30721b2c68d024d04f609e90c886af12dc25984b11c6e31121a9c035101620243f68e430fea049c8dc848d1c962d942b583dc85b312cc25b8c4284a70714129429b8132126c11581ef83de417a0edc1db0d6d09ee07c8e70848712cc25b8bf6845709e4027421385f63f1207bc2c70c81013e07b91c117d612dc001822b0d62202412180f72382084c02784d3092a13b4279904a84272fac02d85ff0a4212dc35888f11016202410982150fda390c3fa8e4b224e40b414d86dd06e232e2121c003045603dc8e0852104861ac479790df17c609862589038848720343b2822b01ee470429080030086090c54c8bd7096e01541b282d90ca6319462e82d509321c1c28285650e0607446314243901620a4001822b0bfe03dc1218537012a194c24c82d52082159438385e0848703dc8e08beb01ee470400183b7045703dc8e08cc8843330dc16c8d3e83f715ac75540f7834a03da0cdc87d194d03de0fd819b0006090c07b8261058e333410c82f10455086610c8c9d21623cba130c5ff0a7203cc130821904f60bc4160838721e60d5c025844511360c9a13dcbdf06a63272130ccbb06a62fb207bcc650f1631741b28bd7058e098429c80f68487332c6338cb7033e328c17882c1048608ae877822b04f5090e1788539048509ee13d83c0833714e40cd82fd0456011c04982c71e722b6c86583c18c6e19021a8cd3b033e335a0cdce71033603e20fdc1a500060d440fd853907820f2405d8cb9194a2fac3c58f2f0d1a31e440787c50682177c01f43c9879232ea1e0c1fb00060d441dbc5ff06a632e21a8ccc903f740041ef8003076e14e41f780bb0bfe1474738905f078203243c58f2f1016203c41487c510960d440fd81e31819) (ReplayFast.packedGroup 6 0x324822801081d33e040dd80e900050326015823080ef012c8e5402b89660324014c029020601dc70684b7015e004408c801100c618340d884b700b600ac08e81130096047c5b88de50a0e299420782e30fda435478d82a915b5047e4388010823b00ac00881910c1a047469d81d3059e00fa08ec0110c1a00c425b819f0fd209246af811d0e4900ae0088063032218340d884b700b6013c329812316e2047c089804b0a0e0b8c7f6802b20960aa43b087eb1609047e091860d023e0d1a091c653096e092417183371fda00aa08fc6530c1a06c425b82fb1fda444c330802b055209242058337037d01de16780110052040c02184b700223e8c43280770286422a081c029015e09e400881031886048c008827910e230ca081c02904f2311405780110246148400884b30c1a076c0ec8f0904f208ac08f40298052040c7064077802200c402a84b70a423e8c43287690eda1fd43b2912723663bd403b8299077a052415787a7107e2f942c8869f0b760dc431541038936051425b85210022440c0018029020605f40c581d903aa33dc3de8cd2831712dc00885211f461da4160838882fb00440818145093612dc2909103031505161188029820612cc00880290232126c0c58329002205145918a5a828b00441f79120805300a4093c27918ad00a6081801100720ca423e817d00aa049c11d80290ea62042093c0110a42051473f8127096617542ed91b70fd61fcc3fa83710ece449c8d990d5211a052414c884282fb040c0be81a3034d08ae115803e834f00440ec84b31e1209e45f7822b17e9068e0088103093639fc0c5c791000505f6008847d0a4244843b484b321761dac405823b0ba61d643fa838b20c6159c365849b1cfe000c13c806305e2192c5fe875d18b5040e13c80110a42126c167810302fa06c40c58dd11a0a37ac62182d905d6074c0e681c100623b343508d49000636042fe8e0f020e087c815818116120efc2e681a683170044167804302fb00440be84b70a423e8c02a876d0eca3bd415483890ed105f61188103831605f416780110936040c0d1803f19e6074c0e681c11a76000c6b8902b22260b8c1f78efa831705f4167801104f2010c62b417d8022448413c818b02fa315a0c5c011096611f429091210ed242ec3b5880b0476174c3ac80390fea0e2c3b687ef00c619441b4417d82fa062a118c279188908ae0088039096606c413c8521093639fc0e181db00060b8c16f87f30ece2a7c60e81f183022c520d1c01105ce068a014c055002212cc01486db1199076e75a85db1d9d066e08480270e11062e0d183ee82fb0044890876d0eca232425980551dea0cdc1f741458a4212cc00891210ed21fd41c5876b10161db43f7876520c642ec02a88cb0d1d047e1738c02822f403c771410986f607c48a9410380860042074c6091be903862c087ce81ab073c0e68dfa81930be4008404383b200fa010c4b120fd004600882370042010c1d740b582122c941eb858a810f1ca40ff82fb06f610a4215844307c1008624d8011046e08aa008c02100220354010808701920ca401a8231096602d4027852108fa0f7c66491b9091a038407483c081ab194c14f40c9804200440279081197102d6027849b0006004401082f10eba31a2010c021048a0042010c275034a008404384b7076e0a6a030c041058e062c26f808d00c2137c0c582d70b65021e13c80c88043013c634805d0042015425b80110cd6126c001804f054e14dc0d2865322b2021c6518cb703b600d43d5861510b632b487d82e501aa1fdc3fd80b50fda1d9c63b848b00f2012c2b282a906760ccc7d59185027a32241b781b10fb1035601a8055096e14848d991270c4a163c31e90d90552159406a8078816b013c00882e50ca600d429b9159054e015425b849b00061fdc3fd87db0fda1d9c8b2908d00f2047408f833b0666101c3ec84010e0e32241e691611e4a087c5964087802214dc1538055096e013c290847d010e02d429e8cb9006a3edc074cac1158a10b205ac0110ca6456402e84b70c5a126c001804f0a4220243fa91b3224e18942c787171d3243ec1d58c7321b21cc47a740878066015425b804f0a4232e480b900680430084027827917ad008600885370936000c027805d0ca645640438bea8023013c010801118d602d4665838d009e329c0748cbb0966040c02780e9197612cc02d8521058e066c3bc87f90942189432040e9890e0eca05ac49b00060044010804f18d62b34564852108fa02d40748bed096e069465d803506a6049c11d842d07be1ddc3fb8a79237102d624d8003002200840278c6b194e069465d84b3016a040e1db8bec816b013c0d28cbb0966066c3bb87791c861fb43fc8809200e45fc11d8c7b0b1e17f40be915c8023106c010849b0006148423e81a5061212dc02a80b506520c94207829b006a42341188079077a20c43f591b9091a1b2c1e082770022155408b814502da1e343c9878f020620bc74986230ae219248694325816a0b04178849b0006008418484b7034a013c2908c6518ce05c431e804b0c4a317421291b2816b126c00180210612015425b804f034a0c9410b8ca3154e2aac05a8c9c864b013c6328c6706ca3182184c1a506120324074c0e904e10c2602785210a72126c1fc84b3064a2a746328c9d058e1a3472e877d1096)) (q (ReplayFast.packedGroup 6 0x9fc143865902ae09bc53d407183460adc0ad82cf238203d401084cd0c5a0abc0388283065a047488880a480e30adc16791c1034603d4888807082b70e9418f81a8823b1ae4087831d02b645c2052cc7d04122f9a038d1131fda086c8668ea714f5005601084cd059e47040d1801b04ee042c3878719007e03d431682af0ca62ee4322863d0d7218cc038865d014a1ccc39b90350cfe005408e809710820cba08ecc7d041217744b4822b1bad005611b90fb03ea0cbc00a88a3023a22ec2188460814b1d1488885a70b4202944208562814b31f4116820912c225b44b2896712aa02944ab407192fa261c4c7833b1bb5006e08582cf0042133431682af00360adc387865310663c840c88e7507460e940df84fd1fda043c038831c8037042c3878719059e18b401084cd055e2ee4322863d0d7218cc0d38ea3021e3a94329883303220e8c00d8fec834f194c19f8f2103221d1427c85a71935042e01084cd2382068c167803f01ea18b415786530cc2197c27684f122b21d043a387330e623c840d382830c8a18f42d385a10c66185410c810b0ac61ae2085c37d06f208341d6810b035908661048218803701c400d423582ae08d20d1d1c105e20b041aa81a3206a4442152c2a503b2071464242af80ba2ea2152ccab1aee070c6f842a390a21f24412429f800636d214dccab1be237a47848d4082bf165c0af427784ee00fa046c041229e02341e18f3684ef0b941748c9e84eb157c124c15d0b3506ee44381ba847701942648e7c8463341c6d882111b0508be253806e82130604084422b970a367a037c06f217e0eb20b7c95d12da25444b28967076a05ba10dc21b04560ff41f989a0845726141f489868437257c4ac83e712c108661dc895f12c225bc1f5803e837b0ee44ae896f12ae257c1d886c906ea0fc43778756825b0cfc83d81af03221c04221812c82db06f40b641f58aba156c2d841e3807221320edc6e30d3906fe1ab900d0e8106f60de83ed230106f64cd83f7134104b6096868883770a8c18f8688834f086c15983eb07f6266a08fcdf723e2047c66141a386b60d5418c80f2833f0c5c39990cc83371c141ed41919e42112c1ed40a9808a147438689790151062e25d9190830701140f1870c82f717fc616416d930626141f28986828701ac7d0413fa15201b415c913c818308bc060403d807a0482058c4ed09f242e432f4021a382062c0109081002205440588279030502c6010813f20520e1c0a89081016209e407940b1816205ea09fc13f00420bc484080110cc2054c1608f39229a05440c18bbd16da425a09fc16d002237dc01082f12102194c80d82c11fda444c28c8adb1c3e06443b48e4302864304725820f060204fc0d7419185d2068a0b6c021210205b20bdc01102f638220a1c011028636fa0c1cd0308762fe20bdc0af093604c408c416d815e004424d8e0902323d940984021a382008208fc1c5190d0086010818a81cf146432f402184f2069c0108245032103167148f428043008457c80c5023e039c00888711a29039e0088d0301ce36b208fc0c500422be40088181023e06ec01080c50cd6044c11b8af9030205b408fc0111a06066c08f40c580422be400880c51c1200446298237022619ac0b6c4b500aa00e41738f431d6a02743f187690eda159c2b582ab055a2f0c3fa8765094623640a48b4102d9031657c8183013203ec329853722b20b9c0bd80c51cce433422a819f013a0aa400f417b80723d0c3b687650ed21fd43b8875105ce19ac180819f00aa236425a809d0fc63ad4155856b0ace2f0c8d984a309c605242c8817b05b506ee4388bf88273087c09c41a78022377a0d1d1f522f236b20bec453222105ee30e882080bf017c1638041054e05ea010c02102f9060e0088e0882fb00440d28e08804300840c1817d1e1212d40cfc01118a5008600884d71c1205f40c180211e1106460088e1e831700446624183802235620bec011238233120a2c96321fe35aa0a1c011138e363209fcf21219904f682f89791ce1048e0fa80f91db1047e6fb81d92009047644888b70676228a081c097020e00b2044c0890d0d03a6025813f162204f2064c2e51bb9013e1728c62805714743d14011834a0042014cc1d03860a92008c0c9005600a4008803100aa12dc290847d0ed21db43b58e430fea04d43b2880b1c960e2c77a853f06660b42014c029005600440648031096e148424d8fa31df606c4171804f0a7a060c091404f80223bec0188055096e148423e8809101a390c3fa81350eca0e2c195402b8056032425b85210ed21fd400891b300aa1db43b28ab11de900ae06480111f463bec074810305c606c401580c9096e00a400885210936047429e804f023e048e31f8002809f17f40148519036200ac02781bd0b92424a08ec2e3005600a4008849b101a1d9408e811f00061e441748cf6823f14640e681b5164e35d208ec0c9096e01540088ef5055200ac014804f093606f408e8003023e33dc0e98cd2823f2b6c7f2411d8056032402a82790022073410c410381d21d2c01440e9819200447d1802b0052126c074810319e200fc0e681c103a6000c6b688371a6d03a606480111df60b8c7d181b1096e00a429080e90eca203429e85fd095103a606480111df60b8c7d181b1005612dc014849b153e040c0748d368207) (ReplayFast.packedGroup 6 0x1c8421340498e420122086c10d03ea0472104c14d1de107d68d2810d1ba507460e881c51ad507ae28a8fd90921076e7cc8c1c82eb087c8158fb30271050e61c800f838616fc007413f80223132007c64d05d20f440078a60821b42cc08640c38a6612ec253863105623a6409f40c1818614d40358599018102ae17b851d10aa02ac0228206801b16fc291864d02ea1ddc3cd8781001a3ca2086c10d028619ac05841d78a4647a46d841c99c0605c629984c7094e21ba0a1c3c5033638445d28542821b04340258143058219ac1788132821b32e4591810d0022050c0b88c29187d05c60b880111f461da47218c291fde34020a1c0111c060b0489e8e10821b2c8c0b8810d0a46050c2ff81c903b6301a0e4c52314d6440a0a1c7911b61043662285d1028608dc1068011021a44043b787a50bfe05c40088def1a9a38140b38e4f041e39a47ba834505d2279c4de85ad0b4646420a1c1c90022380c0a18db0839300446a68db301ae07240eb41db94d634a20dec41d0379075e0088e051b0a104473441c98482087c7cf8e04837b0bb467f41299e3e04a20adc15b242d06ee51d89ef014626520d3c011197d067e2df81c3228e448a0ceccf91a2233840c38cd483370044701409f85d6399404f419789ce3c52033c72700cd06462df8d88830f03fc52441798a4a2b4a000c3070a56193417382931c561ddc000417183b2237a0b7c6e10959057e2578b9682b712fc52f8b148003000472e41578c2a05462638384829f1d1c224873e825b009c0d34061825a01820a6c4c702f216647dc41419de23b5c8888ff702822e9a096c041058e08ea08ec0111bb5043e407884b16e6292a086ce8d1c05017e02f8e0c820b195432b819c81cb0ba443640d1806a12e43a640c78a321ca417a86970cce0e7a05ec1eb0b9214640cb80ab1dce03e473b8229017a0b32061c4c7232102c617b804702e102962578bb6812f07347d1408985ea04b2038c1c11f4501be25c8ece80cf0c8c4cc405f8972315a010c4c703b601ba00fc19b07b2025c197401b89da039200ac015099a008415786530a6e45640a8862d0036221c167801f0e321c3c39e86b900be11e478783c707860a3432e81f50685017e2668021055e007c3878653002a14dc8ac862d0e321ae400d8887054e11d40588ef0803f133401082af002a05448e082cf0ca614dc00d888722b21714330801f08f23c3c1a6841320f60cfc322805f0e7e40d47338b2f01f5017e14f85a10b4e017c0c380fb041a07244b6895d02de053c4a8401f8ca6458433084cd00420abc00a815123820b3c13b85370036221c22b91590b8a069415384751de2030c770806704ba0994063821d06021cfc81a8681055201c431d810509621ab414d8ddb067a1f043df876b013e0344642401b84f2133401082af00361c6432980150a6e4564316870f0d720b3c0c8885b0b8a06940a882a72382007c39b80890cba0d0c2e5856100e2191425881f521f641e484b80fb014a0a6a044c27701120a7c07d8987007e11646ed4089854e0224162829501633b84033810d21f6057a044c237054e14dc56d8f39206a031c12782231f26075c4f689e113b6277c4f589e9085e0cd4230401f899a0084157801b0e32194c00a853722b218b438786b9059e216c2e281512382007c32e83430b9615843a280710c2a03ec10483b90bba376a038c095052a019c18e401f899a008400a815123820b3c13b85370ca6006c38781910cd6444407d8991130e264c4c2898d07763c7421a86f32155006e13c80150ca6216c32f84f10cc20b4c29b84cd00420abc8ac85c502a247043a08f211dae14dc04a80fb003609f4142829502ae3fea00dc0fb0a6e40d410c8e67003a007c7164015834a194c805827900e2470400a8089059e133401087071c06194c883873903760abc00d87190c5a1c3c35c80b109f2043c15b81310239043e329801500e2022416791070e7206ec2668021055e006c38c862d0e1e1ae405884f90e0e470431e86450c6612c408e40b189f2043c0d7815b0161047601f80f504ee380c22b8cbf023a45e42b28771033e1f7c63e822d14f6100c4b6814d12e1030e29b80c28053026401440b5996a02d20d4c5230d41053e361814e825b093409640d581aa27fa0d3c01704e903a61ce80e8834700ec43441898dba3a7a0b6c04b08c5057636e8e58829f05ac3eb412d83fe098a085c47b1f8503a61d38188811309e400a865300e2198432f84ed0376008426682af110e456439d84f501d20adc13e8285052a02240ae814f0c7216d2074d1c100e2008426682af002a1984329865f09da13d417186450962042c0b6801505a6194c330865f09da06ec31e8633238203d47909159110e13c401084cd055e067c6b484131e1e04b453d80e90d5a45f40de419f9de205e42cb90d8821706ec32284b10e62456444382e30c5a1ae4085816d8aca04720adc2511ad104767018eb5197d042e36a82890502104c1a4824921b101c600a82f11fda067c0a982c117720bc41c78e910096226c84e914d0c5a008426682af0e1e1cf435c90790aee165c2d8401b8752056a00ac279048a0b3c8e081a301ea0084266862d055e00fc08587190e1e006c13b8015056e056c03887330e6e0a540b6828304fa0a14196814f023a055c13780a482db444c0b6821b112a)))) (q (q (q (ReplayFast.packedGroup 6 0x306365864d0182154c3c040c18f620c145d980d4817f007c05f80c1002214e400a8e1c817f106c00f80bf01820b9c29c801509723bec01a87691c861db43b28d1b22aa052c1ff40bf8132007c1948539017e03ec1948539002a358a05fc7ab017d035606a864b0f0219ec33c86f10c323fca06ac6d90db619f205fc099003e0ca425c8539002a02fc07d8e69041e030406a8fa321761db43b7876b0aca1d943d2880b01c617f40a840e3a3161ee401f91d31b8d030625c82c8817f007c25c80bf0a72005401f811d05d63c2475a8d610aca2d0a05fc0350972148c3469189224a030440640b180862c8c007406f8f56003e037800e80932fcc11c8c2e801f007c62b805f003e010c0078049016230b417b818314d6138460640b1803e315c05880bf007e007c5f5801f00be04ac62d40bf801e007c6168beb003e017c89c876b1016030c02f8539026212c48c885950b321acc0358535095e010c1e286350c5e05c2024c00f0086007c0718049183630ec1e88c2b017e14e40558bfb0422042c00a8c5882171934186844d0eee1e6c3d88eff03310126071801f001e010c02f80b1015602fc60e847b009200fc0bc87bb08f6316c32684eb100e001c5fe877f21c101265f98c2f184635ac29285bf061a19347de804881c7007c007805f18ae02c40718beb22721da462d852303b600fa071cbdd185e308c41d8d6a818705ec73d853c817f02fc61d8c2b036e306a05fc1d106ce308a007c00f00df0e34021402983823072007c043078a003c071885500260bdc29c801508ee43a41ac829d005205f419340298c2a11dc8d187e121f604348da400f803e2fac01f853900be007c0218135078a00a400a8c5b001e14e40958241026100a602f83c5003e010c09a8beb18ae00fc29c801518b6003c01480bf0a7200540bc803900de0b8c05081db0ed101be30a806f0186082a05fc03f007212cc29c80150272307c6278291221901be23b90e90832468c1ac83cb04d9003e085800f003b087c05f84770c2a468c137826d21f606343f0831514c600741ac84f9035e1034888400f8a7200540078bdb00de1e4417880c388ee18541ad8359053a030a007cc57007e14e400a8c5b183a148c00741398a720054008813909ba12bc1c9810c8273148c0a18c16826b007c5f58539002a007c62d805f0086007c01f80d7025708e45fe410b82322faa037cbe917c21afc5ec406981963d02021cc35003f007c11f8043003e017c29c80151ea601bc652401f8086378c02f8043003e01a411584b90a7200547a9918b10161fb48038d3d0afe00fc12c8539002a3d4c8c5880b03a235cc4148539002a3d4c28e847b0b7e434c2f286471ff901a603480431bc501a611b801f0086017c01a84b908f614e400a8f5300d204ac67a8053021634f480387eb0fe6390c09a876702fe45dc8329157052e10f40b4816316ee39b2085c0531ea612e46f38d3d200e15b48b1810b0fd619bc717412b8a72010c09e40698a72005400880cb1ac6376a00fc043194a010c00f805f1bc614e400a84b91ea6440c6cf401f8f56010c6528043007e017c0348011025637640ba81c11ae20c8429a8615030240ac09c8b0909e2140c00f41758022376425c9121217603043b6412b802212e40ec912121761db42b2876502ae376a034c04300be1eac67a803f046e12e465280631bc63c240ec912116ee01a2060c7650aca055a021c0430182086c060804300be0f140ba8539002a20540088cbf00df1c7c25c812b0bfa32c40374175895e3f6a060c0c100860bdc689411d802a3892055c0cd015503ae008800309c23552021c043016314e400a40a588f6462c405807b905216fc4a590d2808702c429c80150085012632685bf038a0f4477f84ea8087030402f83c5034e072425c85390f22010c00188152205010e021853500d60044052819a8087012403d80eb037a010a075c4b90a4611ec89090bb0ed21dac4058377231501ee25c8523220603ac6b540498a4612e4784801101ae06fc024821f023a0bd423581df04ce0d6c1368161055217f479f807a823b035c0ba8d52809300440c8820d05ea11ac10c81b1023a012210cc52308f63afa106c0110322148c23d82a51d7d07266148218837f137429180d7057a0b8c03785fd0419069e06083c5002232fc257806b0a6a066e52584c70c6a18bc8c885990b2a05c6322846723fa3e5c22a81be821b0e541cb861516a1030e0c08aa1064d030602f84b9185204640d3405f80be374c7c2805f021a378a02fc05f188a017c0868f8518ad017e086805f018207240cd40c1878a05c402f810d018603040e48e0d0437146c2c341c99f060862060c0c300be0f1408683611c1a03345338535129a03040668535221a0c4c035899d095e13740fb847121f6183a061c05f021a0f14800851d01863844047905d20b208c4683852302fe1de43b28db1039229ac62541c9960e3f6a061d0011c19017e008805f078a072402f810d078a3e140618219802238620afc1b51f45017e08683c52166017c706801102be3f6a106c47700d61f847fb405fa16604341068e1100be1d2c706405f80be0e34682405f997208641c6805e843300fc1c68daf17422e741878096841b04348598ff5002230a4700416f8dc605ba0fac8fb09761454334863b0dc218bc7eb411d889e) (ReplayFast.packedGroup 6 0xc661413f8006387a09dc003198904e60018dbe826b000c629412b80063102091c0031bfd04860018e06823b000c704410f800636b2086c0031a8d042e0018b9a8207000c6ac40f58006356a075c0031aad038e0018b1281c3000c69640dd800634e2068c0031c15030e0018e228183000c62a40bd80063882058c0031bbd02a60018d9a814b000c6de409f800635fa049c0031a4501ee0018d8c80df000c6c540698006361a033c0031add017e0018e1680bb000c70a40578006353a024c0031c25010e0018bac805b000c650402780062aea00fc0031a29006615f80e0800709e400140118002374a007c35d146100361089068800b47d471580051fcd000e00c813f0836003c00880190a720054001801f20023812001c01f001e004400c800320023802001c01f20be39c40238539002a003c02f801100320ca40018123027a03e40ee819d00a6085c2588e371bd200346be400385fa1a3429180111362000c8f4880f0f8a40041a091a91bd1007e0d28019001e017c0088539196600c400a8e050d1a148c43c82b505260c142db84b10f8243b200cc05d003207d40078c448033007c25d851500ba092c47d80130032160c2ba816f0c42090a00fc043003e011c007805f065214e400a8e7120be048c07c81f703ba38347088d07007e00346c1401f801e14e400a8e110086003c02f8523004e043c326800f00be0c1429182fd136201ac023809303ae292c263862523222c0442387b11c1a080400f802d04e615e416d4043801e017c0218539002a012419480f50d1a019a024c3290e4e342465d8053206245da021c05d0a720054007805f0652038c29c80151496185405240278a7200543468e10803f10545988158802f18240f98e790b0206040258ea1027609a483a8027088e08d2007c00f0022007c626400f801e14e400a80c0801f012400b8201009214e40078329008609ec29a84af0086003c194801700921474049805d0a72015c2e480bd065e196c32a86571d3a2ca202bc00f0d1a0c1402b8069163600fa034c01f1839015e04f80438092037400bc01f18ae0124021857f002e0ca400f853900ae1eac0bd80f9148246fc40581b103d220a43dd825b1819015e02480430afe005c28e801f0d8a05ec520880b105230b460681cb04b627243dd4043802e1a3400f804302f600fc520880f0f8a0d04616404380d2005c024801f00de0db4346852308f6010c547803f1526015c60e406f865214e409e4069802e1a341948523003e01a40bd8a41101e212c03784b1032901be00f8523002e0ca4346806900de05ec520880f0f8a01ec270839a80df005c00f852306521a34034817b1482202c3d8804908f601bc3dd903e80df0114035818302060b8c84a406980d614d4024801f0a7200544bb8069095612c429f880b0fda401c606404397ea2fbc0c38bf0802f012400f8043001e01bc62b809f0afe0bcc291851d003e14e400a817b015204840f48017181a072c35485b9035a113c23687210e8102a600f817b0a4614743dd8c0d03961aa204fc01f185901ee00f8539002a30ac60091430185012629c8015003e316c00f8beb01a202c4194853900f603ec00f801500921ca405484b120da02fa027c98b17e50126058853900f6007c00a804f007e012434681cd08b2027c1838bfc809f02c4194853900f603ec00a804f01ab12c483640d1803e2fac058868d0a4601ec00f803918ae0bbc61640a5898e02948c840c1803e316a03dc539002a007c03d8c5a815300e465881a880f71eac00f8beb00f602c400f892722f21dac40580a9017f262c5fe40a98d1a148c2a084b10d6646442fe805d0a720054052c599095e18d40a0407b8162007c5f5804f8072249c0d4401f803e02a40278539002a00445db805d1fb5007e08680a9003e02fc027807b0a461a3406884b9006a44941009189101e212c365880b0006004423d905f03fa02945bf80d51a81029634684b906c6462203dc0dd002200d425c8539002a3304291868d224a159453b84b90a7200540088cc12312203c42585230d1a03444058035224a0ca423d82770181013e054801f021a013c00884b90a72005403d857f014a03ac70d40a580f615fc17f851d002200d425c847b0a461a348c480d1224a202c40786cb109627240528d51175e035618280d4814b000c00884b906a2138469081b9014901ee0088539002a3874001851d002212e4291868d2312202c40787c520be0bf40d8811d09c201ec08581830682350208ec3411be101ee23d835100f5042e1a08d76809f0434054801f002200d425c89b10216148c34689ad009e4494686857f0ada3352085c10d0152007c0088329097214e400a8d111c361a4c803813d1aa9013e00f810d136200d425c847b0a461a348c4804f0215043600880a9017e32fa054c10d05c646a408e404f817e007c01a84b90a72148c34689ad224a013c2b682e519f5013e1718329009e02a41728cd0823b04342bc801e81ab15a406a410d823a0434095801f0a720ca407c801509720c8c09a8303098e265a09ac539002a346a095c539002a05e400f8539002a346c34991b90aca12e40ab877510e9047608684af017e017429c8015199a147426391910b2a0bf437d410d803e00d425c847b0a461a348c4810b81a24494405880f10960302071c0fb1ac5)) (q (ReplayFast.packedGroup 6 0x30b42ce8c5722721da47218e411892307402c80af0472021401f402581021ddc3b58091004a45e43d58926804b020404887770ed601640128099015e02b40789121009e06c4057858103ce18142fa822d00521ca40f98c22809f005c057804f22720702056c08101221ddc3b58059015e0464258850f01b613e427d91211c9a0fd4900834a812300946224081a15a005a02cc00718190096003804d1819005e0df80251c4a06fc0618231037e02042c080af03ce364c02c8de7002e371c2ce81de80b300c417383031e863fc408a876900b200fc6e78dc6802f03bc00b4025837e001c6b081bf004a030a03ac4f92011009603a81bf1b26041c01281cf03b2371c084803e804b08c40df80251c222f4c5e7809102e63872048d1210ed612d480282d080eb009411881bf179e00c40e189630b7e2f4c5e88e110ede1ed426c80911c3a14b403a8565033e179c2fe870723f6053c16282b7045d01d611881bf00622f4c4b1876f0f4a1da47208e430386026403a80ad1552371a056c1930ba22f3c029823703ea3f4c27280b301fa040421b829702da0584198824680eb00c402989630eda1d9408d8074812300c44b1876d0eca1da472180070a522364056826b21a900960df80248103001c6b04025800e358402680c2800f001c0b98024806f131483f4025837e03040408dc7010202440038037004a030405780b91b6e10ec4928dae817306a40124091818202bc04c802500e603c48338006806f14ac0128007012224940ed803681231a640034037800e143401280730102030404c80af167e2cf46cc80f11b2e136430284b50a8e0862012c081012203046138007004a030453a8a73006e044c05c8c2b0c0a031c66c81170eee1dac62880a0822f03040df90ad185d02e606081bf185e215c8944025818206fc61780071842009478a8c250eee08843b59129185502460408007018206fc05c8dbb039a030400384d1037e024205cc00709a20204060811702b6001c26880c10356365c0cb80b8835703040128d9e82b736ac4c58d98822f073400340b9800e030401b8113013236bc6cb86051e2a0b9c3bb876b01420dcc0e98df5045100961738024812336844388db28103020449280068103020404881bf1c21024611d81bf012202040038e05039a08d461f409182b602e404880370356045c6f141ab90ae43fa0adc0b90002376a05cc1bf1c3a06fc0e381fc812306fc04080b90122045c00382211c05045e1838116812302440408e108123001c0608099015e024205cc081000e030404c80af1ba6024675986008103020405c8ddb010202e477187691c8606fc8568de6810302bc535811880ff419c8fd80f10c760aec03f80810c6e1ad404840098012419a05cc30313163b8c3b48e43037e392c70e4009a3fe47ea003c233000e262c1154007837e030c00380c10271001e11581d104563b8c3b48e430ee21d443b9847b038e14ac10680b105ea0c3405c80b7041e0844004800700f619341708807079a16e40d581ed026a056c09f423b861a045a115c1a50239083611580b100a608343b48e43037e3974061420d8456030477d8ee3041908d6186852b15223e6a115c0af0182026403980f302260e1a0adc2bf045503060d280c0818b37d40e840c182b603047f780c5046a1ddc3b58a510f5605fa11ac0c50239056e11980c5846a056c0628613037e136406090090a3e08ec7cd87770ed644a4712423b860608d630b8235037e379a11ac0c11fde184c26c80c10eee1dac77d82e30257143c7f59008818b0884062411b82c20242062c0c50c2e06fc6e9815b1c21031630984c30c2e06fc06080c51bb614a425a811b0255031601b815b018a06fc70e415b81820b9c02987e51cb904ae01b8f9b104e1ddc3b587ed17564482060c12b0d160694060812b0c2e06fc0ad8c468257018406081a5025508ce0df80c2846306fc62d40c1815e030408c84b1206603060308c3513160302115d1210eda1e1c01b856d06d503060df822b00c20302115c68b18b508a60bf8da30d1630da0aac15502e9088e09c80c30a2e017210fc2eb1e25024e0e58092843b01f43d890b50249024e0dc809283af073c4ae8e8712d905de83a8177046504be04c812f03ae0c2a10dc61120ce03c40c28e56834f03c48d74085820e012c0f2837b162a2c9409680850b52069a0dfc015043613640df421b8c22005210ccf9505a107760ee813883c70ba40f1421780c204d2106c2e70151082e19c832e83fb40146f341f78f0e250a0fac2111b2507ce1c18c1c8147254c05189be83bf364c70e8c5b006241aa027cc21009e30920eec21100f5076e18382e706bd075e04c81cf025d074611c817e839b0afc18841c983d205fa0e2ce3f017107064c58c32817f02fc61a415b800230c2096c1e502b503960e080e481d30e540744023804604b20dfc31b002906be030828e834715b40d141a989ce3fba0d3c4f10a890676186835e833714bc00a419981da09c208fc4cf0a15000e001811e8193000c064419580060e02045c0030115064600188b0831b000c60c418780062a020bfc0031bed05f60018cc682f7000c5df417980062eea0bac0031b8105c60018b4a82df000c5a741698006324a0b1c003190d05660018bc682af000c5e04151800637820a5c0031bb9050e0018b6a8283) (ReplayFast.packedGroup 6 0x184014817f018600f401f82e7023a00e402687710eda1d443c38e5b0272002c1398041164a0bec0e780450205013617380a1164a00ca022c56d025100fe01b813a807b00dc09d80c3092e00dc014817f00e6049c03082e702721e843b887690eda1dbc3a88e410f0e1ed472d827300f604740d18709020500a60618073024e0c141728061027204ec22c87a10ee21f1401440379726007a019c1d5011500a619e82a9165d00962bf80aa803f000400f4023812601bc0d980ea802f1c7c27d80e68023000467a400f8002345a002d019004616c2000c001001e001411f813e800300840028001124a001c65b81bf19961a64651802517d2014c01a879d0ef21d940b991fb197a0aa400840078c0a1c7c00b4005800e0014010c2fd059500661cb83a300da0082008c4b500f1001e0df8007000a02bc01484d9034e001c0008ca5003200140088cbf1e2a1de43fc805b0052136429585d1015e03dc31284a50b1e086c03f4029800a13640038001194a00640308beb0f3a1de43fc80050c2614ac2618cbf005232e401a84b508723de42fb4029924a001200dc4d9025500660008ccc802f136400d9008800f00040df8ccd000a00040038617192d001e0008011197e2b042958005002e2fac85687770ef21d943fc8007124a32e200bc66b0331001e3f6847d006a12d400384390afa23641bf848b0c3205940ae401182e60016002800f800204ea002c00f221e0044081800503ba005c7e4807a802f08cc186852b0389001609c8017003208cc295830d000a047409a8053016e1de43b28261189500660088102802f037c007400584661934186847b0a56072c2b6813500a602dc3bb8f6700090046022800f0afe0bdc06f86a702fe060c0d8813500a60044119852b1ad60f440ee82548023014c119852b061a02dc3bb879b13c601ea007c00f04b20042007c017015e06fc191823301620c1c008807b03ba08b409c857f037205fc172800e802f004403080af027900460588017027208cc008817f0206116405781bf002e0c8c73880f920be06c417e8423060e135c0ab811d05ca15b40dd8a3d1ad204dc0078a37042a006423c8443089228e452283d30e5a220443190af148500661c9818f0586023405185a7047a28fa00bc01700a6085a00bc233002205fc0588e5d0eee1ec446b836d00f5004600885d7027100460578237002207a401e80f9237d004611b82330162077430587770f36040c11b81dd032a2d4c03d400d8f5e0b72002c03302ce0012003c4b5091900163d8807d0222049410e80fd00160b841e683ed039206b2000c001037e005c06180111eca003400c8017000e0014075806f030a2c540bf8239006d00160028011057e005c003921902050016014800d0a56005c003805700d20a7c0c2830d0c9a2c540c680048053005c0038029039e00fc856877709ae1dac890810c807f06140e7800d00220afc2958017061a193485680050eee0b8c174876b02fe44841bd8b1521c60d3c04f402980b6003400c852b002e001c0708d6b030a0c3458a817f030e0ba480180b6801b004415f80170c9a00a490c8061001a16fc028829f0996442a006c011002e14ac00c802900c20afc90c8049014a016c0da800d006f135c09040298c9a004400c8017000e03ac0288f6501c1006600b802916ba074400b8011057e486400c87b31d66048c04f810f138e08443bb879b0f62013a014c017000e040a00bc1cd0021003601c800c8023005c032912b002e00dc00881bf000e00a200bc011037e001c00b8025005303d44c580dc804b0b1c18840178022005c4c581bf10e2387200bc5df037e379c01f82390023135c00881bf018606fc70881bf000e01346b0400180522494000802900e20164040808703ce01dc6f1801703b207c401f401780022ddc01480770c2608dc043805900c6009400b852b224223fc3b5820f010a3ed42588074810f00040038d3c810b00c402980070ec61ddc54b408180e202040de8058810301c4040801680b3005c02c8081847200fa02cc00100b235cc0148059004a00c400b80071672349c044881f1b1e404c0a2407180b2360c01280170a5606740008029000e02bc4938071037a34da038c1f1025a13e404240018002005a02cc025002e01648098071007d01660128017202600a402c86170102001c698815f004902062ab8059004a00c44b180290102021c8c9881f1b85021e0148081009a016401280310326185c097809a810300940188963000e357202cc0250062258c0148017000e01640408d3b124a262c6a440818f7a0164012803112c6064c0148099015e03c41168081009a021c8c981b513ba0b9c6e840879b5e3d246ce40818326001c04c8d2f040a0e0a02cc05900ef02bc04c80f120ce00a202cc0290c0a13640fc87290f6e4022027c581009e03940bf404f8a3207fc04387290af500a60278017000e040c03d8059027e01dc3bb876b15f204748c98239005204e203bc0251fde005a02cc04f00f6009401880172026258a027c007020601640bf81e5009e04fc04c80af03e20dec07981d702710166027813f004a00c400b81d92026026a027c007020602bc0278581009605da027c017000e24343048077018a0432012c025026900a6527817e804b005c0578091017e005c2958025189a14b42608091233e))) (q (q (ReplayFast.packedGroup 6 0x5fc0c8836f08b20bac40a84070fba449c8d986ef0c320622010c00300120474011802d096a0014018803f0042478c31286270c521084014876d0eca1fbc86a88d91f7e0a840b583dc805300ec0169193012e00a405a817e8043000c011802d0fee1fec3b587672326025c46c802923f205fa004c589000b2be408e8063005a12d400a8005006211f40898009017a05e4293904305ce3d0c1498eb5013a1f8c3b887f70aa60aa4365875123c615c4109911b0c4e20640bf83d30d4900260018023005a12d40188055039e43fc85d87710ed21db43b785650fbe1fd43b287ef0f4a435446c802105520ab4155816102ca1b74109918502fe0dbc22c82eb080e1f742ec82a31e4d00160018023005a00c401e803f039e43fc29387690eda1fd43b28af9023a12d483190bb21aa23643278438800700bc0308025096a00d402780050f7a07bc02581811f56000c0bf849b002a2054030802500aa43642c78009093e1fdc3b580a10282058c129817c809f126c00a881500c2009425a803500aa159424587eb0fea10e43128061004a00d424587f30ece01843ad8024800b012c24d85810c1206040024023804600be57c811c804700bc011800d02d1008e0278025096a00540ba852702de00bc0b882e70fc63bec04e8eb50d961dc43b4876d05520ab415587510fea1d941098405087223640bf84bd079e15440a486272339006600788588003008c000400980120062029c0091e820002027c25f000101364168000809346440004047801241b400040459eea0002021ce690001010600480fa807f00240a8403d8012052a01dc009028500e600480b0805f002405440298012019a00fc0d9000100461128000801f14c4000400980021e4434c813900121a6411940098cd600bc00f8001001212ec008818b0b2a14d434c800f06520f1428a81eb0a26082c32f401f8002007c34c8011005e047401c807b0ede1ed43b687870ed239043b8875100d614d40698025006200a40bf874b027e068c81481028073000400f80d3004a00c404c80112202464c04d917900de064401bc2e3170500be00086990cd6088a00fc0011e46006a00ec0090e6a1bfc204401b801604ea007c00f00010046000869900360074263801114960ca41e2862f232216540a3838e803b000434c80150446006e0008329078a035c00e40118002008c05d839102b1003e01180bb02b1002604a8001803e0024287800f0002078400f4009803e136c8d7801f0d1600ec0768008801f004400740098012007a008c007003d000601d804d008a0094017801f0a4e000401f86130936006c17180428003007c26c8011006e00c487f87690eda1fd43b28001007243547bc8438802317f40089008805f01040b9801e804b04d426c80db0a6200f2000c1cf0002240c08f8105005e159416a83c921fd008601a84b5080a128c7af848b091a0a6414540018c2211a40004011804a008430b80210a6200ec02680250a5a004402182e305d60e642a7404380760134020868b007a13644928039013a0aa43224025804214b429884fb0bfa00ec0268041004a073401e843b1e6200e41d08fd0804b00ec0044021804202c40238061026a007c29a84ed004a04ec018819b0a3e3d0c3b687730fde012402e83d50ba6010a024c0311e861db43f787690fea0b9c02f81a501a212d43f1809d087207ec7df4047804202c4023800d0275011e01080b1003e14d402e847d0336147c0618139005a1e8401890430eda174c3f78043834a3efc08e402581960092015c4b51e11009623980128043007c0cd8025018614d402e811d001604ec05d84fb09da0fd40bf8043026a12d427c81d91076078c03d856d0041009600f819b0bfa095c01181590a92468a010d02b0205002e00680130076002c0278e6e8017003401d801312ee002c01280b0801b00ec00989770272002c03d802105fa005406183d1036e1164172864d060a3f540064013804200ec4d8800b07c6417c11f82068017096417e900100763aa408e808f005604d401a851d0466002c01080470026014c05280eb029603240b38459060a193419e87c10f861ec43b28f5905b5004e15480150265002e047803b1d520054800851d05ee033442a81830026002c29a84af1cd22674074822706520f142338ec2804340040108049040205fa024c021019e00ea005c23302aa02ec0058048804300840bf803b0afe1b1428e813f00a7002c09c404381a6007a01dc2fd0596007a016c2790269008e257804280330ba4172802c8017007c00582330046040c5c985871392108c058811d0ba219ac09a8e711f2212c417e817f008e059c2b6813302620adc29a9191003216548d082e50cc2220c4e04023846619ac08e8023020604ec13c813501f63dcc7c880d500b9008e081811d01a604d40b3856d0276020c1b78152801708cc03d81030ba2014c09a811d004619ac005856500ae00ec2df91211d6245243b6823d03ed015e2e88053026a007c053813a80a704740818b570f06390407f8f2900a30b3c0bf404f819a02c2000c00115dd01360008c68808b000468d40418002343a01fc00119dd00f60008bfc80730004683403780022bca014c115210e0392005c00b1e76002c3ff84170016140c366801f01a600dc03081af0405002e00f80d3016201cc0938037092e) (ReplayFast.packedGroup 3 0x53c39f80170039008e039804080430184012401f8ba200ca007c0030205003600180e28017083c0214009803e419a002c00f0341000e001805d000a002c1e28003000211740048b42801700b4039801500160104029845c800b003400284c7002a00b40398041008d0016001800108ba131c31a862f009216542cc800500960132004c14d0aee18d431780059de2051c76b4003801604ec00a80050006008c0168009023a0084014821f22f200dc0bf40298042000c004811d00c6008c01684b5000a174402580310132126c08987710ed21db43ef87f50eca1fbc86a88d91f7e0a8415481610aca1b2c1099075230a)) (q (ReplayFast.packedGroup 2 0x4740038003003e44843b787a5002600b4011802b027201740b3800b048d00160048005007211640284009802a002400640158036003400384570023005401086151fee46340088045034a005a003c007027d0036002813880030034000810b0056009a00bc00f023a00ac02e40078c0e1c7c00380150a32) (ReplayFast.packedGroup 1 0x6006400040038a1e00060d28003002604ec08e800f000a001c0018013005a0004015817b00ba004422e8635041100160018103000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27493 : (runProg 6 (evenMask 217) (s27493,get4 s27493 0) p27493).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1049 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1376 := (m.upC 26 0 [10, 58] (by decide))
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
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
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
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5891 := (m.poolC false [12] [24, 58] 1 0 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5934 := (m.poolC false [46] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6033 := (m.poolC false [5, 9] [24] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [58] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [58] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6149 := (m.poolC false [6, 46] [24] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6151 := (m.poolC false [6, 46] [58] 0 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [58] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 29] [58] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6211 := (m.poolC false [9, 45] [58] 0 0 (by decide))
  have Z6213 := (m.poolC false [9, 46] [24] 0 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 29] [58] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 45] [58] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 46] [58] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6683 := (m.poolC false [46, 54] [58] 0 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  intro h8 h21 h38 h47 h52 h54 h82 h85 h108 h111 h116 h118 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := (R u82 Z883 82)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u114 := (R u118 (R u116 (R u82 Z2580 82) 116) 118)
  have u120 := (R u128 (R u118 (R u116 Z2896 116) 118) 128)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s27493 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3665,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z717,(R Z5135 u124 124),Z717,Z717⟩,⟨Z1521,Z6749,Z1521,Z1521⟩,⟨(R (R (R Z2458 u44 44) u47 47) u64 64),Z7735,(R (R (R Z2458 u44 44) u47 47) u64 64),(R (R (R Z2458 u44 44) u47 47) u64 64)⟩⟩,⟨⟨Z184,Z3883,Z184,Z184⟩,⟨(R u82 Z914 82),Z5993,(R u82 Z914 82),(R u82 Z914 82)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6921,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2850⟩,⟨⟨(R u1 Z417 1),Z4384,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1148,Z6189,Z1148,Z1148⟩,⟨(R u101 Z1899 101),Z7128,(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u108 Z604 108),(R Z4799 u8 8),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u27 Z1362 27),Z6498,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u108 Z2156 108),Z7356,(R u108 Z2156 108),(R u108 Z2156 108)⟩,Z3401⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3721,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z753,(R Z5184 u124 124),Z753,Z753⟩,⟨Z1547,Z6781,Z1547,Z1547⟩,⟨(R Z2537 u114 114),Z7806,(R Z2537 u114 114),(R Z2537 u114 114)⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),(R Z4004 u8 8),(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R u91 Z977 91),Z6038,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1788,Z6974,Z1788,Z1788⟩,(R u57 Z2927 57)⟩,⟨⟨Z478,Z4520,Z478,Z478⟩,⟨(R Z1196 u85 85),Z6226,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u37 Z1959 37),Z7179,(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u128 (R u118 Z3199 118) 128)⟩,⟨⟨(R Z644 u5 5),(R Z4838 u8 8),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u91 Z1387 91),Z6547,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2254 108),Z7432,(R u108 Z2254 108),(R u108 Z2254 108)⟩,Z3449⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3786,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z790,(R Z5427 u120 120),Z790,Z790⟩,⟨(R u27 Z1572 27),Z6840,(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R (R u116 (R Z2697 u114 114) 116) u124 124)⟩,⟨⟨Z348,Z4052,Z348,Z348⟩,⟨(R u116 (R u82 Z1028 82) 116),(R (R Z6081 u47 47) u111 111),(R u116 (R u82 Z1028 82) 116),(R u116 (R u82 Z1028 82) 116)⟩,⟨(R u108 Z1849 108),Z7007,(R u108 Z1849 108),(R u108 Z1849 108)⟩,(R u57 Z2949 57)⟩,⟨⟨Z510,(R Z4608 u120 120),Z510,Z510⟩,⟨(R Z1225 u8 8),Z6305,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R (R Z2035 u8 8) u38 38),Z7239,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,(R u128 (R (R Z3312 u120 120) u124 124) 128)⟩,⟨⟨Z679,Z4957,Z679,Z679⟩,⟨(R u27 Z1404 27),(R (R Z6612 u47 47) u111 111),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u37 Z2294 37),Z7466,(R u37 Z2294 37),(R u37 Z2294 37)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3859,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z820,Z5954,Z820,Z820⟩,⟨(R Z1631 u64 64),Z6889,(R Z1631 u64 64),(R Z1631 u64 64)⟩,(R (R u118 (R Z2801 u114 114) 118) u120 120)⟩,⟨⟨Z392,Z4172,Z392,Z392⟩,⟨(R u21 (R Z1068 u5 5) 21),Z6130,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u37 Z1879 37),Z7059,(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z565,(R Z4757 u8 8),Z565,Z565⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6450,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u121 Z2109 121),(R (R Z7285 u47 47) u111 111),(R u121 Z2109 121),(R u121 Z2109 121)⟩,Z3351⟩,⟨⟨Z701,Z5091,Z701,Z701⟩,⟨(R Z1499 u85 85),Z6720,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R Z2350 u38 38),Z7665,(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3689,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z721,(R Z5159 u114 114),Z721,Z721⟩,⟨Z1530,Z6756,Z1530,Z1530⟩,⟨(R u108 Z2474 108),(R (R Z7743 u47 47) u111 111),(R u108 Z2474 108),(R u108 Z2474 108)⟩⟩,⟨⟨Z189,(R Z3976 u8 8),Z189,Z189⟩,⟨(R u82 Z926 82),Z6005,(R u82 Z926 82),(R u82 Z926 82)⟩,⟨Z1726,Z6926,Z1726,Z1726⟩,(R Z2856 u120 120)⟩,⟨⟨(R u65 Z441 65),Z4432,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u21 Z1160 21),Z6197,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u101 Z1904 101),Z7135,(R u101 Z1904 101),(R u101 Z1904 101)⟩,(R (R Z3179 u54 54) u64 64)⟩,⟨⟨Z608,(R Z4803 u8 8),Z608,Z608⟩,⟨(R u27 Z1369 27),Z6512,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨Z2161,(R (R Z7365 u47 47) u111 111),Z2161,Z2161⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3743,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z764,(R Z5190 u124 124),Z764,Z764⟩,⟨Z1551,Z6785,Z1551,Z1551⟩,Z2613⟩,⟨⟨Z296,(R Z4016 u8 8),Z296,Z296⟩,⟨Z989,Z6054,Z989,Z989⟩,⟨Z1813,Z6982,Z1813,Z1813⟩,(R u121 Z2931 121)⟩,⟨⟨Z484,(R Z4540 u120 120),Z484,Z484⟩,⟨Z1201,Z6250,Z1201,Z1201⟩,⟨(R u37 Z1971 37),Z7191,(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u118 Z3204 118)⟩,⟨⟨Z666,(R (R Z4846 u8 8) u124 124),Z666,Z666⟩,⟨(R u91 Z1391 91),Z6570,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2262 108),Z7442,(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z3509⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3823,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z799 u8 8),Z5432,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u91 Z1586 91),Z6848,(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u37 Z2712 37)⟩,⟨⟨Z380,(R Z4098 u114 114),Z380,Z380⟩,⟨(R u116 Z1033 116),Z6093,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u108 Z1853 108),(R (R Z7022 u47 47) u111 111),(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u27 Z522 27),(R (R Z4680 u114 114) u120 120),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1233,Z6313,Z1233,Z1233⟩,⟨(R Z2060 u120 120),Z7251,(R Z2060 u120 120),(R Z2060 u120 120)⟩,Z3317⟩,⟨⟨Z683,Z5061,Z683,Z683⟩,⟨(R u91 Z1426 91),(R (R Z6653 u47 47) u111 111),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u101 Z2311 101),Z7634,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3863,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z825,Z5962,Z825,Z825⟩,⟨(R u128 Z1642 128),(R (R Z6896 u47 47) u111 111),(R u128 Z1642 128),(R u128 Z1642 128)⟩,(R (R u118 (R Z2805 u114 114) 118) u120 120)⟩,⟨⟨Z396,Z4188,Z396,Z396⟩,⟨(R u21 Z1103 21),Z6145,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u37 Z1885 37),Z7071,(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R (R (R Z3077 u44 44) u52 52) u64 64)⟩,⟨⟨Z579,(R Z4761 u8 8),Z579,Z579⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6461,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2126,Z7301,Z2126,Z2126⟩,Z3372⟩,⟨⟨Z705,(R Z5096 u114 114),Z705,Z705⟩,⟨Z1503,Z6725,Z1503,Z1503⟩,⟨(R Z2355 u38 38),Z7688,(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3696,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z726,(R Z5169 u124 124),Z726,Z726⟩,⟨Z1536,Z6767,Z1536,Z1536⟩,⟨(R u128 (R u108 Z2478 108) 128),(R (R Z7761 u47 47) u111 111),(R u128 (R u108 Z2478 108) 128),(R u128 (R u108 Z2478 108) 128)⟩⟩,⟨⟨Z193,(R Z3986 u8 8),Z193,Z193⟩,⟨(R (R u82 Z933 82) u114 114),(R (R Z6010 u47 47) u111 111),(R (R u82 Z933 82) u114 114),(R (R u82 Z933 82) u114 114)⟩,⟨(R Z1759 u114 114),Z6936,(R Z1759 u114 114),(R Z1759 u114 114)⟩,(R (R (R Z2881 u52 52) u54 54) u64 64)⟩,⟨⟨Z455,(R Z4456 u120 120),Z455,Z455⟩,⟨Z1173,Z6203,Z1173,Z1173⟩,⟨(R u101 Z1935 101),Z7143,(R u101 Z1935 101),(R u101 Z1935 101)⟩,(R u128 Z3187 128)⟩,⟨⟨Z612,(R (R Z4810 u8 8) u124 124),Z612,Z612⟩,⟨(R u91 Z1378 91),(R (R Z6516 u47 47) u111 111),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R (R Z2193 u44 44) u47 47),Z7386,(R (R Z2193 u44 44) u47 47),(R (R Z2193 u44 44) u47 47)⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3760,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z774 u111 111),Z5208,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨(R u27 Z1558 27),Z6819,(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R u116 Z2626 116)⟩,⟨⟨Z317,(R (R Z4026 u8 8) u114 114),Z317,Z317⟩,⟨(R (R Z1012 u18 18) u52 52),Z6059,(R (R Z1012 u18 18) u52 52),(R (R Z1012 u18 18) u52 52)⟩,⟨Z1818,Z6990,Z1818,Z1818⟩,(R u121 Z2935 121)⟩,⟨⟨Z498,(R Z4568 u114 114),Z498,Z498⟩,⟨Z1206,Z6269,Z1206,Z1206⟩,⟨(R u101 Z1988 101),(R (R Z7197 u47 47) u111 111),(R u101 Z1988 101),(R u101 Z1988 101)⟩,(R u128 Z3239 128)⟩,⟨⟨Z671,(R Z4857 u8 8),Z671,Z671⟩,⟨(R u27 Z1396 27),Z6578,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R (R u108 Z2272 108) u124 124),(R (R Z7448 u47 47) u111 111),(R (R u108 Z2272 108) u124 124),(R (R u108 Z2272 108) u124 124)⟩,Z3519⟩⟩,⟨⟨⟨Z88,Z3830,Z88,Z88⟩,⟨Z806,Z5462,Z806,Z806⟩,⟨(R u91 Z1596 91),Z6857,(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z384,Z4136,Z384,Z384⟩,⟨(R u21 Z1046 21),Z6102,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨Z1857,Z7042,Z1857,Z1857⟩,(R u121 Z2979 121)⟩,⟨⟨(R u91 Z544 91),(R Z4733 u8 8),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1241,Z6320,Z1241,Z1241⟩,⟨(R u57 Z2067 57),Z7259,(R u57 Z2067 57),(R u57 Z2067 57)⟩,Z3326⟩,⟨⟨Z687,Z5074,Z687,Z687⟩,⟨(R u21 Z1455 21),(R (R Z6682 u47 47) u111 111),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2329,Z7646,Z2329,Z2329⟩,Z3579⟩⟩,⟨⟨⟨Z139,Z3873,Z139,Z139⟩,⟨Z829,Z5969,Z829,Z829⟩,⟨Z1649,Z6906,Z1649,Z1649⟩,Z2811⟩,⟨⟨Z400,(R Z4290 u114 114),Z400,Z400⟩,⟨(R u118 (R u82 Z1134 82) 118),(R (R Z6151 u47 47) u111 111),(R u118 (R u82 Z1134 82) 118),(R u118 (R u82 Z1134 82) 118)⟩,⟨(R u101 Z1891 101),Z7108,(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u57 Z3117 57)⟩,⟨⟨(R Z590 u44 44),(R Z4767 u8 8),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1329 u18 18),Z6471,(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨(R Z2140 u44 44),Z7337,(R Z2140 u44 44),(R Z2140 u44 44)⟩,Z3378⟩,⟨⟨Z709,Z5106,Z709,Z709⟩,⟨Z1507,Z6732,Z1507,Z1507⟩,⟨Z2376,Z7699,Z2376,Z2376⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3713,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z747 u47 47),(R (R Z5179 u114 114) u120 120),(R Z747 u47 47),(R Z747 u47 47)⟩,⟨Z1540,Z6771,Z1540,Z1540⟩,⟨(R u57 Z2490 57),(R (R Z7782 u47 47) u111 111),(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨Z247,(R Z3996 u8 8),Z247,Z247⟩,⟨(R u27 Z945 27),Z6032,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1763 u114 114),Z6944,(R Z1763 u114 114),(R Z1763 u114 114)⟩,(R u57 Z2921 57)⟩,⟨⟨Z466,(R Z4490 u114 114),Z466,Z466⟩,⟨Z1184,Z6211,Z1184,Z1184⟩,⟨(R u118 (R u101 Z1939 101) 118),Z7161,(R u118 (R u101 Z1939 101) 118),(R u118 (R u101 Z1939 101) 118)⟩,(R u128 (R u118 Z3195 118) 128)⟩,⟨⟨(R Z639 u5 5),(R (R Z4822 u8 8) u120 120),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u91 Z1382 91),Z6538,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2205 108),Z7425,(R u108 Z2205 108),(R u108 Z2205 108)⟩,Z3441⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3780,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z778,Z5419,Z778,Z778⟩,⟨(R u27 Z1565 27),Z6830,(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u116 Z2683 116)⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R (R Z4036 u8 8) u120 120),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u116 Z1022 116),Z6070,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1831,(R (R Z6996 u47 47) u111 111),Z1831,Z1831⟩,(R u121 Z2945 121)⟩,⟨⟨Z506,Z4584,Z506,Z506⟩,⟨Z1216,(R (R Z6276 u47 47) u111 111),Z1216,Z1216⟩,⟨Z2011,Z7230,Z2011,Z2011⟩,(R u128 Z3294 128)⟩,⟨⟨Z675,(R (R Z4894 u8 8) u120 120),Z675,Z675⟩,⟨(R u27 Z1400 27),Z6605,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2276,(R (R Z7456 u47 47) u111 111),Z2276,Z2276⟩,Z3538⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3839,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z814,Z5891,Z814,Z814⟩,⟨Z1620,Z6872,Z1620,Z1620⟩,(R u101 Z2738 101)⟩,⟨⟨Z388,Z4152,Z388,Z388⟩,⟨(R u21 (R Z1063 u5 5) 21),Z6122,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u116 (R u108 Z1861 108) 116),(R (R Z7048 u47 47) u111 111),(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u91 Z554 91),(R Z4753 u8 8),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1251 u120 120),(R (R Z6330 u47 47) u111 111),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u121 Z2093 121),(R (R Z7267 u47 47) u111 111),(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z3340⟩,⟨⟨Z691,Z5087,Z691,Z691⟩,⟨(R Z1494 u85 85),Z6714,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2341,Z7654,Z2341,Z2341⟩,Z3598⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3879,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u82 (R u65 Z859 65) 82),Z5982,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1653,(R (R Z6912 u47 47) u111 111),Z1653,Z1653⟩,Z2829⟩,⟨⟨Z404,Z4332,Z404,Z404⟩,⟨(R u82 Z1138 82),Z6173,(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨(R u101 Z1895 101),Z7119,(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u121 Z3136 121)⟩,⟨⟨(R u108 Z598 108),(R Z4772 u8 8),(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u82 Z1348 82),Z6486,(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨Z2150,Z7347,Z2150,Z2150⟩,Z3385⟩,⟨⟨Z713,Z5114,Z713,Z713⟩,⟨Z1512,Z6740,Z1512,Z1512⟩,⟨Z2380,(R (R Z7718 u47 47) u111 111),Z2380,Z2380⟩,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3666,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z718,Z5136,Z718,Z718⟩,⟨Z1524,Z6752,Z1524,Z1524⟩,⟨(R (R (R Z2460 u44 44) u47 47) u64 64),(R (R Z7736 u47 47) u111 111),(R (R (R Z2460 u44 44) u47 47) u64 64),(R (R (R Z2460 u44 44) u47 47) u64 64)⟩⟩,⟨⟨Z185,Z3884,Z185,Z185⟩,⟨(R u82 Z920 82),Z5994,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6922,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R Z2853 u120 120)⟩,⟨⟨Z429,(R Z4398 u114 114),Z429,Z429⟩,⟨(R u21 Z1151 21),Z6190,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u101 Z1901 101),Z7129,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 Z3149 121)⟩,⟨⟨Z605,(R Z4800 u8 8),Z605,Z605⟩,⟨(R u27 Z1363 27),Z6501,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2157 108),(R (R Z7357 u47 47) u111 111),(R u108 Z2157 108),(R u108 Z2157 108)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3722,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z755,(R (R Z5187 u120 120) u124 124),Z755,Z755⟩,⟨Z1548,Z6782,Z1548,Z1548⟩,⟨(R (R (R Z2563 u18 18) u52 52) u54 54),(R (R Z7810 u47 47) u111 111),(R (R (R Z2563 u18 18) u52 52) u54 54),(R (R (R Z2563 u18 18) u52 52) u54 54)⟩⟩,⟨⟨Z287,(R Z4006 u8 8),Z287,Z287⟩,⟨(R u91 Z980 91),Z6040,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1789,Z6976,Z1789,Z1789⟩,(R u57 Z2928 57)⟩,⟨⟨Z480,Z4528,Z480,Z480⟩,⟨(R Z1197 u85 85),Z6233,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u37 Z1961 37),Z7180,(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u128 Z3200 128)⟩,⟨⟨Z647,(R Z4840 u8 8),Z647,Z647⟩,⟨(R u91 Z1388 91),(R (R Z6550 u47 47) u111 111),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2256 108),Z7434,(R u108 Z2256 108),(R u108 Z2256 108)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3787,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z793,(R Z5428 u124 124),Z793,Z793⟩,⟨(R u91 Z1580 91),Z6842,(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R (R (R u116 Z2698 116) u120 120) u124 124)⟩,⟨⟨Z349,Z4072,Z349,Z349⟩,⟨(R u82 Z1029 82),(R (R Z6082 u47 47) u111 111),(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R u116 Z1850 116),Z7010,(R u116 Z1850 116),(R u116 Z1850 116)⟩,(R u57 Z2950 57)⟩,⟨⟨Z511,(R Z4650 u114 114),Z511,Z511⟩,⟨Z1229,Z6306,Z1229,Z1229⟩,⟨Z2050,Z7242,Z2050,Z2050⟩,(R u128 (R Z3314 u120 120) 128)⟩,⟨⟨Z680,Z5058,Z680,Z680⟩,⟨(R u91 Z1421 91),Z6621,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u37 Z2296 37),(R (R Z7474 u47 47) u111 111),(R u37 Z2296 37),(R u37 Z2296 37)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3860,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z822,Z5957,Z822,Z822⟩,⟨(R Z1632 u64 64),Z6890,(R Z1632 u64 64),(R Z1632 u64 64)⟩,(R (R u118 (R Z2802 u114 114) 118) u120 120)⟩,⟨⟨Z393,(R Z4176 u120 120),Z393,Z393⟩,⟨Z1095,Z6133,Z1095,Z1095⟩,⟨(R u37 Z1880 37),Z7062,(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z567,(R Z4758 u8 8),Z567,Z567⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6451,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2112,Z7296,Z2112,Z2112⟩,Z3352⟩,⟨⟨Z702,Z5092,Z702,Z702⟩,⟨Z1500,Z6721,Z1500,Z1500⟩,⟨(R Z2351 u38 38),(R (R Z7673 u47 47) u111 111),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3690,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z722,(R Z5162 u124 124),Z722,Z722⟩,⟨Z1533,Z6758,Z1533,Z1533⟩,⟨(R u128 Z2475 128),Z7746,(R u128 Z2475 128),(R u128 Z2475 128)⟩⟩,⟨⟨Z190,(R Z3980 u8 8),Z190,Z190⟩,⟨(R u82 Z930 82),Z6006,(R u82 Z930 82),(R u82 Z930 82)⟩,⟨(R Z1734 u38 38),(R (R Z6927 u47 47) u111 111),(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R Z2857 u120 120)⟩,⟨⟨(R u65 Z443 65),Z4436,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u21 Z1162 21),Z6198,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u101 Z1932 101),Z7137,(R u101 Z1932 101),(R u101 Z1932 101)⟩,(R (R Z3180 u54 54) u64 64)⟩,⟨⟨(R u108 Z609 108),(R Z4806 u8 8),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u27 Z1371 27),(R (R Z6513 u47 47) u111 111),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2162,Z7371,Z2162,Z2162⟩,Z3420⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3746,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z771,(R Z5191 u124 124),Z771,Z771⟩,⟨Z1552,Z6787,Z1552,Z1552⟩,(R Z2616 u52 52)⟩,⟨⟨Z297,(R Z4020 u8 8),Z297,Z297⟩,⟨Z995,Z6055,Z995,Z995⟩,⟨Z1814,Z6983,Z1814,Z1814⟩,(R u121 Z2932 121)⟩,⟨⟨Z485,(R Z4544 u124 124),Z485,Z485⟩,⟨Z1202,Z6254,Z1202,Z1202⟩,⟨(R u37 Z1974 37),Z7192,(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R Z3233 u64 64)⟩,⟨⟨Z668,(R Z4847 u8 8),Z668,Z668⟩,⟨(R u91 Z1392 91),Z6571,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2264 108),Z7444,(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3510⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3824,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R Z801 u8 8),Z5441,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u91 Z1590 91),Z6850,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u37 Z2714 37)⟩,⟨⟨Z381,Z4126,Z381,Z381⟩,⟨(R u116 Z1034 116),Z6094,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u116 Z1854 116),Z7025,(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R u57 Z2954 57)⟩,⟨⟨(R u27 Z528 27),(R (R Z4682 u114 114) u124 124),(R u27 Z528 27),(R u27 Z528 27)⟩,⟨Z1235,Z6317,Z1235,Z1235⟩,⟨(R Z2061 u120 120),(R (R Z7252 u47 47) u111 111),(R Z2061 u120 120),(R Z2061 u120 120)⟩,Z3319⟩,⟨⟨Z684,(R Z5070 u124 124),Z684,Z684⟩,⟨(R u91 Z1428 91),(R (R Z6654 u47 47) u111 111),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u101 Z2320 101),Z7637,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3864,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z826,Z5964,Z826,Z826⟩,⟨Z1646,Z6899,Z1646,Z1646⟩,Z2806⟩,⟨⟨Z397,Z4216,Z397,Z397⟩,⟨Z1109,Z6146,Z1109,Z1109⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z7073,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,Z3105⟩,⟨⟨Z582,(R (R Z4764 u8 8) u120 120),Z582,Z582⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6464,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2134,(R (R Z7302 u47 47) u111 111),Z2134,Z2134⟩,Z3373⟩,⟨⟨Z706,(R Z5098 u120 120),Z706,Z706⟩,⟨Z1504,(R (R Z6726 u47 47) u111 111),Z1504,Z1504⟩,⟨Z2367,Z7691,Z2367,Z2367⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3708,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z729,Z5171,Z729,Z729⟩,⟨Z1537,Z6768,Z1537,Z1537⟩,⟨(R u108 Z2479 108),Z7770,(R u108 Z2479 108),(R u108 Z2479 108)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),(R Z3988 u8 8),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R (R u82 Z934 82) u114 114),(R (R Z6011 u47 47) u111 111),(R (R u82 Z934 82) u114 114),(R (R u82 Z934 82) u114 114)⟩,⟨Z1760,Z6938,Z1760,Z1760⟩,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z459,Z4472,Z459,Z459⟩,⟨Z1180,Z6204,Z1180,Z1180⟩,⟨(R u101 Z1936 101),Z7146,(R u101 Z1936 101),(R u101 Z1936 101)⟩,(R u128 Z3188 128)⟩,⟨⟨Z618,(R Z4812 u8 8),Z618,Z618⟩,⟨(R u91 Z1379 91),Z6525,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2194 u44 44),(R (R Z7390 u47 47) u111 111),(R Z2194 u44 44),(R Z2194 u44 44)⟩,Z3436⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3763,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z775 u111 111),(R Z5282 u124 124),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨(R u27 Z1559 27),Z6823,(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u116 Z2627 116)⟩,⟨⟨(R (R Z321 u5 5) u8 8),(R (R Z4028 u8 8) u114 114),(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R Z1014 u52 52),Z6060,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1819,Z6992,Z1819,Z1819⟩,(R u121 Z2938 121)⟩,⟨⟨Z499,Z4572,Z499,Z499⟩,⟨Z1208,Z6270,Z1208,Z1208⟩,⟨(R u101 Z1996 101),Z7200,(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u128 Z3246 128)⟩,⟨⟨Z672,(R Z4869 u8 8),Z672,Z672⟩,⟨(R u27 Z1397 27),(R (R Z6581 u47 47) u111 111),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R (R u108 Z2273 108) u124 124),Z7451,(R (R u108 Z2273 108) u124 124),(R (R u108 Z2273 108) u124 124)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3833,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z809,Z5587,Z809,Z809⟩,⟨(R u91 Z1597 91),(R (R Z6858 u47 47) u111 111),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u118 (R u101 Z2729 101) 118)⟩,⟨⟨Z385,Z4140,Z385,Z385⟩,⟨(R u21 Z1049 21),Z6105,(R u21 Z1049 21),(R u21 Z1049 21)⟩,⟨(R u116 (R u108 Z1858 108) 116),Z7043,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u91 Z546 91),(R Z4737 u8 8),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1244,Z6325,Z1244,Z1244⟩,⟨(R u57 Z2070 57),(R (R Z7260 u47 47) u111 111),(R u57 Z2070 57),(R u57 Z2070 57)⟩,Z3327⟩,⟨⟨Z688,Z5079,Z688,Z688⟩,⟨(R u21 Z1456 21),(R (R Z6683 u47 47) u111 111),(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨Z2330,(R (R Z7647 u47 47) u111 111),Z2330,Z2330⟩,Z3589⟩⟩,⟨⟨⟨Z141,Z3874,Z141,Z141⟩,⟨Z830,Z5970,Z830,Z830⟩,⟨(R u128 Z1650 128),Z6907,(R u128 Z1650 128),(R u128 Z1650 128)⟩,Z2813⟩,⟨⟨Z401,Z4320,Z401,Z401⟩,⟨Z1135,(R (R Z6152 u47 47) u111 111),Z1135,Z1135⟩,⟨(R u101 Z1892 101),Z7112,(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u57 Z3118 57)⟩,⟨⟨Z592,(R Z4768 u8 8),Z592,Z592⟩,⟨Z1330,(R (R Z6473 u47 47) u111 111),Z1330,Z1330⟩,⟨(R u108 Z2144 108),(R (R Z7338 u47 47) u111 111),(R u108 Z2144 108),(R u108 Z2144 108)⟩,Z3380⟩,⟨⟨Z710,(R Z5109 u114 114),Z710,Z710⟩,⟨Z1508,Z6733,Z1508,Z1508⟩,⟨Z2377,(R (R Z7700 u47 47) u111 111),Z2377,Z2377⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3716,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z750 u47 47),(R (R Z5180 u114 114) u124 124),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨Z1542,Z6773,Z1542,Z1542⟩,⟨(R u57 Z2493 57),Z7785,(R u57 Z2493 57),(R u57 Z2493 57)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R Z3998 u8 8),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u27 Z954 27),Z6033,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1765,Z6971,Z1765,Z1765⟩,(R u57 Z2923 57)⟩,⟨⟨Z471,(R Z4492 u114 114),Z471,Z471⟩,⟨Z1193,(R (R Z6213 u47 47) u111 111),Z1193,Z1193⟩,⟨(R u101 Z1940 101),(R (R Z7165 u47 47) u111 111),(R u101 Z1940 101),(R u101 Z1940 101)⟩,(R u128 Z3196 128)⟩,⟨⟨(R Z640 u5 5),(R Z4826 u8 8),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u91 Z1383 91),Z6540,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2222 u111 111),Z7426,(R Z2222 u111 111),(R Z2222 u111 111)⟩,Z3443⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3782,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z781,Z5420,Z781,Z781⟩,⟨(R u27 Z1566 27),Z6833,(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R (R (R u116 (R Z2694 u114 114) 116) u120 120) u124 124)⟩,⟨⟨Z334,(R (R Z4038 u8 8) u124 124),Z334,Z334⟩,⟨(R u116 Z1025 116),Z6072,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u108 Z1846 108),Z6999,(R u108 Z1846 108),(R u108 Z1846 108)⟩,Z2946⟩,⟨⟨Z507,Z4588,Z507,Z507⟩,⟨Z1219,Z6285,Z1219,Z1219⟩,⟨Z2028,Z7232,Z2028,Z2028⟩,(R u128 Z3300 128)⟩,⟨⟨Z676,(R (R Z4901 u8 8) u124 124),Z676,Z676⟩,⟨(R u27 Z1401 27),Z6607,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u37 Z2281 37),Z7459,(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3539⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3840,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z815,Z5894,Z815,Z815⟩,⟨(R Z1628 u64 64),(R (R Z6876 u47 47) u111 111),(R Z1628 u64 64),(R Z1628 u64 64)⟩,(R u118 Z2788 118)⟩,⟨⟨Z389,Z4154,Z389,Z389⟩,⟨(R u21 (R Z1065 u5 5) 21),Z6125,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u108 Z1862 108),Z7051,(R u108 Z1862 108),(R u108 Z1862 108)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u91 Z555 91),(R Z4754 u8 8),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1253 u120 120),(R (R Z6332 u47 47) u111 111),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u121 Z2096 121),Z7270,(R u121 Z2096 121),(R u121 Z2096 121)⟩,Z3341⟩,⟨⟨Z698,Z5088,Z698,Z698⟩,⟨(R Z1495 u85 85),Z6715,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2342,(R (R Z7655 u47 47) u111 111),Z2342,Z2342⟩,Z3599⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3880,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u82 (R u65 Z866 65) 82),Z5985,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6915,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z2830⟩,⟨⟨Z405,(R Z4346 u114 114),Z405,Z405⟩,⟨(R u118 (R u82 Z1139 82) 118),Z6175,(R u118 (R u82 Z1139 82) 118),(R u118 (R u82 Z1139 82) 118)⟩,⟨(R u101 Z1896 101),Z7122,(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u121 Z3137 121)⟩,⟨⟨(R u108 Z600 108),(R (R Z4781 u8 8) u124 124),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u82 Z1350 82),Z6488,(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨Z2152,(R (R Z7348 u47 47) u111 111),Z2152,Z2152⟩,Z3386⟩,⟨⟨Z714,Z5131,Z714,Z714⟩,⟨Z1513,Z6742,Z1513,Z1513⟩,⟨Z2381,Z7721,Z2381,Z2381⟩,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3668,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z719,Z5137,Z719,Z719⟩,⟨Z1525,Z6753,Z1525,Z1525⟩,⟨(R u108 Z2472 108),Z7739,(R u108 Z2472 108),(R u108 Z2472 108)⟩⟩,⟨⟨Z186,Z3885,Z186,Z186⟩,⟨(R u82 Z921 82),Z5997,(R u82 Z921 82),(R u82 Z921 82)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6923,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R Z2854 u120 120)⟩,⟨⟨(R u65 Z434 65),Z4424,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u21 Z1152 21),Z6191,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u101 Z1902 101),Z7131,(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u121 Z3150 121)⟩,⟨⟨(R u108 Z606 108),(R Z4801 u8 8),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u27 Z1367 27),Z6509,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u108 Z2158 108),Z7360,(R u108 Z2158 108),(R u108 Z2158 108)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3724,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z758,(R Z5188 u120 120),Z758,Z758⟩,⟨Z1549,Z6783,Z1549,Z1549⟩,⟨Z2594,(R (R Z7835 u47 47) u111 111),Z2594,Z2594⟩⟩,⟨⟨Z293,(R Z4008 u8 8),Z293,Z293⟩,⟨(R u91 Z982 91),Z6044,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1791,(R (R Z6977 u47 47) u111 111),Z1791,Z1791⟩,(R u57 Z2929 57)⟩,⟨⟨Z481,(R Z4530 u114 114),Z481,Z481⟩,⟨(R Z1198 u85 85),Z6245,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u37 Z1962 37),Z7182,(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u118 Z3201 118)⟩,⟨⟨Z648,(R Z4842 u8 8),Z648,Z648⟩,⟨(R u91 Z1389 91),(R (R Z6552 u47 47) u111 111),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2258 108),Z7438,(R u108 Z2258 108),(R u108 Z2258 108)⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3791,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z796,Z5430,Z796,Z796⟩,⟨(R u91 Z1584 91),(R (R Z6843 u47 47) u111 111),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R (R (R u116 (R Z2699 u114 114) 116) u120 120) u124 124)⟩,⟨⟨Z350,Z4084,Z350,Z350⟩,⟨(R u116 (R u82 Z1030 82) 116),(R (R Z6083 u47 47) u111 111),(R u116 (R u82 Z1030 82) 116),(R u116 (R u82 Z1030 82) 116)⟩,⟨Z1851,(R (R Z7011 u47 47) u111 111),Z1851,Z1851⟩,(R u57 Z2951 57)⟩,⟨⟨(R u27 Z515 27),(R Z4652 u114 114),(R u27 Z515 27),(R u27 Z515 27)⟩,⟨Z1230,Z6307,Z1230,Z1230⟩,⟨(R Z2058 u120 120),(R (R Z7243 u47 47) u111 111),(R Z2058 u120 120),(R Z2058 u120 120)⟩,(R u128 (R (R Z3315 u120 120) u124 124) 128)⟩,⟨⟨Z681,Z5059,Z681,Z681⟩,⟨(R u91 Z1423 91),Z6623,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u101 Z2307 101),Z7477,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3861,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z823,Z5958,Z823,Z823⟩,⟨Z1640,Z6891,Z1640,Z1640⟩,(R (R u118 Z2803 118) u120 120)⟩,⟨⟨Z394,(R Z4178 u124 124),Z394,Z394⟩,⟨(R u21 Z1097 21),Z6134,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u37 Z1882 37),(R (R Z7063 u47 47) u111 111),(R u37 Z1882 37),(R u37 Z1882 37)⟩,(R (R (R Z3073 u44 44) u52 52) u64 64)⟩,⟨⟨Z570,(R Z4759 u8 8),Z570,Z570⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6457,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2117,Z7297,Z2117,Z2117⟩,Z3353⟩,⟨⟨Z703,Z5093,Z703,Z703⟩,⟨Z1501,Z6722,Z1501,Z1501⟩,⟨(R Z2353 u38 38),Z7676,(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3691,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z723,Z5163,Z723,Z723⟩,⟨Z1534,(R (R Z6759 u47 47) u111 111),Z1534,Z1534⟩,⟨Z2476,(R (R Z7754 u47 47) u111 111),Z2476,Z2476⟩⟩,⟨⟨Z191,(R Z3983 u8 8),Z191,Z191⟩,⟨(R (R u82 Z931 82) u114 114),Z6007,(R (R u82 Z931 82) u114 114),(R (R u82 Z931 82) u114 114)⟩,⟨(R Z1735 u38 38),Z6934,(R Z1735 u38 38),(R Z1735 u38 38)⟩,Z2869⟩,⟨⟨(R u65 Z447 65),(R Z4446 u114 114),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u21 Z1164 21),Z6201,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u101 Z1933 101),Z7139,(R u101 Z1933 101),(R u101 Z1933 101)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u108 Z610 108),(R (R Z4807 u8 8) u114 114),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u27 Z1376 27),(R (R Z6514 u47 47) u111 111),(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨Z2168,(R (R Z7372 u47 47) u111 111),Z2168,Z2168⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3749,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z772 u111 111),Z5192,(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1553,(R (R Z6788 u47 47) u111 111),Z1553,Z1553⟩,(R u116 Z2621 116)⟩,⟨⟨Z298,(R Z4022 u8 8),Z298,Z298⟩,⟨Z1006,Z6057,Z1006,Z1006⟩,⟨Z1815,Z6986,Z1815,Z1815⟩,(R u121 Z2933 121)⟩,⟨⟨Z488,Z4556,Z488,Z488⟩,⟨Z1203,Z6257,Z1203,Z1203⟩,⟨(R u101 Z1985 101),Z7194,(R u101 Z1985 101),(R u101 Z1985 101)⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨Z669,(R (R Z4853 u8 8) u114 114),Z669,Z669⟩,⟨(R u91 Z1393 91),Z6572,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2267 108),Z7445,(R u108 Z2267 108),(R u108 Z2267 108)⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3828,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z803 u8 8),Z5443,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u91 Z1591 91),(R (R Z6851 u47 47) u111 111),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z382,Z4128,Z382,Z382⟩,⟨(R u21 Z1043 21),Z6095,(R u21 Z1043 21),(R u21 Z1043 21)⟩,⟨(R u108 Z1855 108),(R (R Z7029 u47 47) u111 111),(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u27 Z531 27),(R Z4686 u114 114),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1238,Z6318,Z1238,Z1238⟩,⟨(R Z2062 u120 120),Z7255,(R Z2062 u120 120),(R Z2062 u120 120)⟩,Z3321⟩,⟨⟨Z685,Z5072,Z685,Z685⟩,⟨Z1447,Z6665,Z1447,Z1447⟩,⟨(R u101 Z2322 101),(R (R Z7638 u47 47) u111 111),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3866,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z827,Z5965,Z827,Z827⟩,⟨(R u128 Z1647 128),Z6901,(R u128 Z1647 128),(R u128 Z1647 128)⟩,Z2807⟩,⟨⟨Z398,(R Z4230 u114 114),Z398,Z398⟩,⟨(R u82 Z1132 82),(R (R Z6149 u47 47) u111 111),(R u82 Z1132 82),(R u82 Z1132 82)⟩,⟨(R u101 Z1889 101),Z7074,(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u57 Z3106 57)⟩,⟨⟨(R Z588 u44 44),(R (R Z4765 u8 8) u124 124),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6469,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2135,Z7333,Z2135,Z2135⟩,Z3375⟩,⟨⟨Z707,(R Z5099 u124 124),Z707,Z707⟩,⟨Z1505,Z6729,Z1505,Z1505⟩,⟨Z2371,(R (R Z7692 u47 47) u111 111),Z2371,Z2371⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3710,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z732,(R Z5175 u124 124),Z732,Z732⟩,⟨Z1538,Z6769,Z1538,Z1538⟩,⟨(R u128 (R u108 Z2480 108) 128),(R (R Z7771 u47 47) u111 111),(R u128 (R u108 Z2480 108) 128),(R u128 (R u108 Z2480 108) 128)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),(R Z3990 u8 8),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R (R u82 Z935 82) u114 114),Z6022,(R (R u82 Z935 82) u114 114),(R (R u82 Z935 82) u114 114)⟩,⟨(R Z1761 u114 114),Z6940,(R Z1761 u114 114),(R Z1761 u114 114)⟩,(R u57 Z2917 57)⟩,⟨⟨Z460,Z4476,Z460,Z460⟩,⟨Z1182,Z6209,Z1182,Z1182⟩,⟨(R u118 (R u101 Z1937 101) 118),(R (R Z7147 u47 47) u111 111),(R u118 (R u101 Z1937 101) 118),(R u118 (R u101 Z1937 101) 118)⟩,(R u118 Z3192 118)⟩,⟨⟨Z619,(R Z4815 u8 8),Z619,Z619⟩,⟨(R u91 Z1380 91),Z6534,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2198 108),Z7423,(R u108 Z2198 108),(R u108 Z2198 108)⟩,Z3437⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3775,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z776 u111 111),Z5354,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u27 Z1560 27),(R (R Z6824 u47 47) u111 111),(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u116 Z2630 116)⟩,⟨⟨(R (R Z322 u5 5) u8 8),(R Z4032 u8 8),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u82 Z1018 82),Z6062,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨Z1822,Z6993,Z1822,Z1822⟩,(R u121 Z2942 121)⟩,⟨⟨Z501,(R Z4576 u120 120),Z501,Z501⟩,⟨Z1210,(R (R Z6273 u47 47) u111 111),Z1210,Z1210⟩,⟨(R u101 Z1997 101),Z7227,(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R Z3263 u111 111)⟩,⟨⟨Z673,(R Z4874 u8 8),Z673,Z673⟩,⟨(R u27 Z1398 27),(R (R Z6582 u47 47) u111 111),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R (R u108 Z2274 108) u124 124),Z7453,(R (R u108 Z2274 108) u124 124),(R (R u108 Z2274 108) u124 124)⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3835,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z811,(R Z5677 u124 124),Z811,Z811⟩,⟨(R u91 Z1598 91),Z6861,(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u118 (R u101 Z2732 101) 118)⟩,⟨⟨Z386,Z4148,Z386,Z386⟩,⟨(R u21 Z1051 21),Z6106,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u108 Z1859 108),Z7044,(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R (R Z2998 u114 114) u124 124)⟩,⟨⟨(R u91 Z548 91),(R Z4751 u8 8),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1249 u120 120),Z6328,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u57 Z2074 57),Z7263,(R u57 Z2074 57),(R u57 Z2074 57)⟩,Z3337⟩,⟨⟨Z689,(R Z5084 u120 120),Z689,Z689⟩,⟨Z1470,(R (R Z6684 u47 47) u111 111),Z1470,Z1470⟩,⟨Z2333,Z7650,Z2333,Z2333⟩,Z3591⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3875,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u21 (R u1 Z842 1) 21),Z5972,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u128 Z1651 128),Z6909,(R u128 Z1651 128),(R u128 Z1651 128)⟩,Z2815⟩,⟨⟨Z402,Z4324,Z402,Z402⟩,⟨(R u118 Z1136 118),Z6162,(R u118 Z1136 118),(R u118 Z1136 118)⟩,⟨(R u101 Z1893 101),(R (R Z7113 u47 47) u111 111),(R u101 Z1893 101),(R u101 Z1893 101)⟩,(R u57 Z3123 57)⟩,⟨⟨Z593,(R Z4769 u8 8),Z593,Z593⟩,⟨(R Z1331 u18 18),(R (R Z6474 u47 47) u111 111),(R Z1331 u18 18),(R Z1331 u18 18)⟩,⟨(R u108 Z2145 108),Z7343,(R u108 Z2145 108),(R u108 Z2145 108)⟩,Z3382⟩,⟨⟨Z711,(R Z5112 u124 124),Z711,Z711⟩,⟨Z1510,Z6737,Z1510,Z1510⟩,⟨Z2378,Z7703,Z2378,Z2378⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3718,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z751,(R Z5181 u114 114),Z751,Z751⟩,⟨Z1545,(R (R Z6774 u47 47) u111 111),Z1545,Z1545⟩,⟨(R u57 Z2497 57),(R (R Z7789 u47 47) u111 111),(R u57 Z2497 57),(R u57 Z2497 57)⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R Z4000 u8 8),(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z967 91),Z6034,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1786,Z6972,Z1786,Z1786⟩,(R u57 Z2925 57)⟩,⟨⟨Z472,Z4512,Z472,Z472⟩,⟨Z1194,(R (R Z6214 u47 47) u111 111),Z1194,Z1194⟩,⟨(R u118 (R u101 Z1941 101) 118),Z7177,(R u118 (R u101 Z1941 101) 118),(R u118 (R u101 Z1941 101) 118)⟩,(R u128 Z3197 128)⟩,⟨⟨(R Z642 u5 5),(R Z4827 u8 8),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u91 Z1384 91),Z6545,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2250 108),Z7428,(R u108 Z2250 108),(R u108 Z2250 108)⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3783,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z784,Z5422,Z784,Z784⟩,⟨(R u27 Z1570 27),(R (R Z6834 u47 47) u111 111),(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R (R (R u116 (R Z2695 u114 114) 116) u120 120) u124 124)⟩,⟨⟨Z335,(R (R Z4040 u8 8) u124 124),Z335,Z335⟩,⟨(R u82 Z1026 82),Z6078,(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨(R u116 Z1847 116),Z7003,(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R u57 Z2947 57)⟩,⟨⟨Z508,Z4596,Z508,Z508⟩,⟨(R Z1222 u8 8),Z6301,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R (R Z2033 u8 8) u38 38),(R (R Z7233 u47 47) u111 111),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,(R u128 Z3306 128)⟩,⟨⟨Z677,Z4906,Z677,Z677⟩,⟨(R u27 Z1402 27),(R (R Z6609 u47 47) u111 111),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u37 Z2284 37),Z7462,(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3540⟩⟩,⟨⟨⟨Z113,Z3854,Z113,Z113⟩,⟨Z817,Z5910,Z817,Z817⟩,⟨(R Z1629 u64 64),Z6884,(R Z1629 u64 64),(R Z1629 u64 64)⟩,(R u118 Z2799 118)⟩,⟨⟨Z390,Z4156,Z390,Z390⟩,⟨(R u21 (R Z1066 u5 5) 21),Z6126,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u116 Z1863 116),Z7056,(R u116 Z1863 116),(R u116 Z1863 116)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u91 Z558 91),(R Z4755 u8 8),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1254,Z6341,Z1254,Z1254⟩,⟨(R u121 Z2102 121),(R (R Z7278 u47 47) u111 111),(R u121 Z2102 121),(R u121 Z2102 121)⟩,Z3343⟩,⟨⟨Z699,Z5089,Z699,Z699⟩,⟨Z1496,Z6716,Z1496,Z1496⟩,⟨Z2345,Z7661,Z2345,Z2345⟩,Z3602⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3881,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u82 Z910 82),Z5986,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6917,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2831⟩,⟨⟨Z406,Z4372,Z406,Z406⟩,⟨(R u118 (R u82 Z1140 82) 118),Z6185,(R u118 (R u82 Z1140 82) 118),(R u118 (R u82 Z1140 82) 118)⟩,⟨(R u101 Z1897 101),(R (R Z7123 u47 47) u111 111),(R u101 Z1897 101),(R u101 Z1897 101)⟩,(R u121 Z3138 121)⟩,⟨⟨Z602,(R Z4784 u8 8),Z602,Z602⟩,⟨(R u82 Z1353 82),Z6494,(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨(R u108 Z2154 108),Z7353,(R u108 Z2154 108),(R u108 Z2154 108)⟩,Z3388⟩,⟨⟨Z715,(R Z5132 u114 114),Z715,Z715⟩,⟨Z1514,(R (R Z6743 u47 47) u111 111),Z1514,Z1514⟩,⟨Z2435,(R (R Z7725 u47 47) u111 111),Z2435,Z2435⟩,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3670,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z720,Z5158,Z720,Z720⟩,⟨Z1526,Z6754,Z1526,Z1526⟩,⟨(R u128 (R u108 Z2473 108) 128),Z7742,(R u128 (R u108 Z2473 108) 128),(R u128 (R u108 Z2473 108) 128)⟩⟩,⟨⟨Z188,Z3886,Z188,Z188⟩,⟨(R u82 Z923 82),Z5998,(R u82 Z923 82),(R u82 Z923 82)⟩,⟨Z1712,Z6924,Z1712,Z1712⟩,(R Z2855 u120 120)⟩,⟨⟨(R u65 Z437 65),Z4428,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1158,Z6196,Z1158,Z1158⟩,⟨(R u101 Z1903 101),(R (R Z7132 u47 47) u111 111),(R u101 Z1903 101),(R u101 Z1903 101)⟩,Z3158⟩,⟨⟨(R u108 Z607 108),(R Z4802 u8 8),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u27 Z1368 27),Z6511,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u108 Z2159 108),Z7362,(R u108 Z2159 108),(R u108 Z2159 108)⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3742,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z761,(R Z5189 u120 120),Z761,Z761⟩,⟨Z1550,Z6784,Z1550,Z1550⟩,Z2606⟩,⟨⟨Z295,(R Z4012 u8 8),Z295,Z295⟩,⟨Z985,Z6053,Z985,Z985⟩,⟨Z1812,Z6980,Z1812,Z1812⟩,(R u121 Z2930 121)⟩,⟨⟨Z482,(R Z4532 u114 114),Z482,Z482⟩,⟨(R Z1200 u85 85),Z6249,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u37 Z1970 37),(R (R Z7183 u47 47) u111 111),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u118 Z3202 118)⟩,⟨⟨Z665,(R (R Z4843 u8 8) u114 114),Z665,Z665⟩,⟨(R u91 Z1390 91),Z6569,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2260 108),(R (R Z7439 u47 47) u111 111),(R u108 Z2260 108),(R u108 Z2260 108)⟩,Z3508⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3820,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R Z798 u8 8),Z5431,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u91 Z1585 91),Z6846,(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2700⟩,⟨⟨Z352,Z4088,Z352,Z352⟩,⟨(R u116 (R u82 Z1031 82) 116),(R (R Z6084 u47 47) u111 111),(R u116 (R u82 Z1031 82) 116),(R u116 (R u82 Z1031 82) 116)⟩,⟨(R u116 (R u108 Z1852 108) 116),Z7014,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,(R u57 Z2952 57)⟩,⟨⟨(R u27 Z518 27),(R (R Z4678 u114 114) u120 120),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1232,Z6308,Z1232,Z1232⟩,⟨Z2059,Z7249,Z2059,Z2059⟩,(R u128 (R (R Z3316 u120 120) u124 124) 128)⟩,⟨⟨Z682,Z5060,Z682,Z682⟩,⟨(R u91 Z1425 91),Z6624,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u101 Z2310 101),(R (R Z7481 u47 47) u111 111),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3862,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z824,Z5961,Z824,Z824⟩,⟨(R u128 Z1641 128),Z6895,(R u128 Z1641 128),(R u128 Z1641 128)⟩,(R u118 (R Z2804 u114 114) 118)⟩,⟨⟨Z395,(R Z4180 u124 124),Z395,Z395⟩,⟨(R u21 Z1098 21),Z6137,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u37 Z1883 37),Z7066,(R u37 Z1883 37),(R u37 Z1883 37)⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨Z576,(R Z4760 u8 8),Z576,Z576⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6458,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2122,Z7299,Z2122,Z2122⟩,Z3359⟩,⟨⟨Z704,Z5095,Z704,Z704⟩,⟨Z1502,Z6723,Z1502,Z1502⟩,⟨(R Z2354 u38 38),(R (R Z7680 u47 47) u111 111),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3694,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z724,Z5164,Z724,Z724⟩,⟨Z1535,Z6762,Z1535,Z1535⟩,⟨(R u128 Z2477 128),Z7757,(R u128 Z2477 128),(R u128 Z2477 128)⟩⟩,⟨⟨Z192,(R Z3984 u8 8),Z192,Z192⟩,⟨(R (R u82 Z932 82) u114 114),(R (R Z6009 u47 47) u111 111),(R (R u82 Z932 82) u114 114),(R (R u82 Z932 82) u114 114)⟩,⟨(R Z1737 u38 38),Z6935,(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R (R (R Z2880 u52 52) u54 54) u64 64)⟩,⟨⟨(R u65 Z450 65),(R Z4448 u114 114),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1167,Z6202,Z1167,Z1167⟩,⟨(R u118 (R u101 Z1934 101) 118),(R (R Z7140 u47 47) u111 111),(R u118 (R u101 Z1934 101) 118),(R u118 (R u101 Z1934 101) 118)⟩,(R u128 (R u118 Z3186 118) 128)⟩,⟨⟨(R u108 Z611 108),(R (R Z4809 u8 8) u120 120),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u27 Z1377 27),(R (R Z6515 u47 47) u111 111),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2170,(R (R Z7383 u47 47) u111 111),Z2170,Z2170⟩,Z3433⟩⟩,⟨⟨⟨Z35,Z3756,Z35,Z35⟩,⟨(R Z773 u111 111),Z5199,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨(R u27 Z1554 27),Z6791,(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u116 Z2623 116)⟩,⟨⟨Z300,(R Z4024 u8 8),Z300,Z300⟩,⟨(R (R Z1011 u18 18) u52 52),Z6058,(R (R Z1011 u18 18) u52 52),(R (R Z1011 u18 18) u52 52)⟩,⟨Z1817,(R (R Z6987 u47 47) u111 111),Z1817,Z1817⟩,(R u121 Z2934 121)⟩,⟨⟨Z497,Z4560,Z497,Z497⟩,⟨Z1205,Z6261,Z1205,Z1205⟩,⟨(R u101 Z1987 101),Z7196,(R u101 Z1987 101),(R u101 Z1987 101)⟩,(R (R Z3236 u47 47) u64 64)⟩,⟨⟨Z670,(R (R Z4855 u8 8) u120 120),Z670,Z670⟩,⟨(R u27 Z1395 27),Z6577,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R (R u108 Z2270 108) u124 124),Z7447,(R (R u108 Z2270 108) u124 124),(R (R u108 Z2270 108) u124 124)⟩,Z3517⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3829,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z805,Z5452,Z805,Z805⟩,⟨(R u91 Z1592 91),Z6854,(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z383,Z4134,Z383,Z383⟩,⟨(R u21 Z1044 21),Z6101,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u116 Z1856 116),Z7041,(R u116 Z1856 116),(R u116 Z1856 116)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u91 Z541 91),(R Z4690 u114 114),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1239,Z6319,Z1239,Z1239⟩,⟨(R Z2063 u120 120),Z7257,(R Z2063 u120 120),(R Z2063 u120 120)⟩,Z3322⟩,⟨⟨Z686,Z5073,Z686,Z686⟩,⟨(R u21 Z1449 21),(R (R Z6681 u47 47) u111 111),(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R Z2325 u111 111),Z7641,(R Z2325 u111 111),(R Z2325 u111 111)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3868,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z828,Z5966,Z828,Z828⟩,⟨(R u128 Z1648 128),Z6902,(R u128 Z1648 128),(R u128 Z1648 128)⟩,Z2810⟩,⟨⟨Z399,Z4276,Z399,Z399⟩,⟨(R u82 Z1133 82),(R (R Z6150 u47 47) u111 111),(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨(R u101 Z1890 101),(R (R Z7077 u47 47) u111 111),(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u57 Z3112 57)⟩,⟨⟨(R Z589 u44 44),(R Z4766 u8 8),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1307,Z6470,Z1307,Z1307⟩,⟨Z2137,Z7335,Z2137,Z2137⟩,Z3376⟩,⟨⟨Z708,Z5104,Z708,Z708⟩,⟨Z1506,Z6731,Z1506,Z1506⟩,⟨Z2374,Z7695,Z2374,Z2374⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3712,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z738,Z5177,Z738,Z738⟩,⟨Z1539,Z6770,Z1539,Z1539⟩,⟨(R u128 Z2481 128),Z7774,(R u128 Z2481 128),(R u128 Z2481 128)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R Z3992 u8 8),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u27 Z941 27),Z6030,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R Z1762 u114 114),(R (R Z6941 u47 47) u111 111),(R Z1762 u114 114),(R Z1762 u114 114)⟩,(R u57 Z2918 57)⟩,⟨⟨Z463,Z4480,Z463,Z463⟩,⟨Z1183,Z6210,Z1183,Z1183⟩,⟨(R u101 Z1938 101),(R (R Z7158 u47 47) u111 111),(R u101 Z1938 101),(R u101 Z1938 101)⟩,(R u118 Z3193 118)⟩,⟨⟨Z621,(R Z4816 u8 8),Z621,Z621⟩,⟨(R u91 Z1381 91),Z6536,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2200 108),Z7424,(R u108 Z2200 108),(R u108 Z2200 108)⟩,Z3439⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3776,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z777,Z5418,Z777,Z777⟩,⟨(R u27 Z1564 27),Z6829,(R u27 Z1564 27),(R u27 Z1564 27)⟩,Z2646⟩,⟨⟨(R (R Z323 u5 5) u8 8),(R (R Z4034 u8 8) u120 120),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u116 (R u82 Z1019 82) 116),Z6066,(R u116 (R u82 Z1019 82) 116),(R u116 (R u82 Z1019 82) 116)⟩,⟨Z1825,Z6995,Z1825,Z1825⟩,(R u121 Z2944 121)⟩,⟨⟨Z504,(R Z4580 u124 124),Z504,Z504⟩,⟨Z1214,(R (R Z6274 u47 47) u111 111),Z1214,Z1214⟩,⟨(R u101 Z2000 101),Z7228,(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u128 Z3293 128)⟩,⟨⟨Z674,(R Z4887 u8 8),Z674,Z674⟩,⟨(R u27 Z1399 27),Z6596,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R (R u108 Z2275 108) u124 124),Z7455,(R (R u108 Z2275 108) u124 124),(R (R u108 Z2275 108) u124 124)⟩,Z3525⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3837,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z812,Z5890,Z812,Z812⟩,⟨Z1606,(R (R Z6869 u47 47) u111 111),Z1606,Z1606⟩,(R u118 (R u101 Z2734 101) 118)⟩,⟨⟨Z387,Z4150,Z387,Z387⟩,⟨(R u21 Z1060 21),Z6109,(R u21 Z1060 21),(R u21 Z1060 21)⟩,⟨(R u116 Z1860 116),Z7047,(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u91 Z550 91),(R Z4752 u8 8),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1250 u120 120),(R (R Z6329 u47 47) u111 111),(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R u57 Z2076 57),Z7266,(R u57 Z2076 57),(R u57 Z2076 57)⟩,Z3339⟩,⟨⟨Z690,(R Z5085 u124 124),Z690,Z690⟩,⟨Z1483,Z6713,Z1483,Z1483⟩,⟨Z2336,Z7652,Z2336,Z2336⟩,Z3596⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3876,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u21 (R u1 Z849 1) 21),Z5981,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u128 Z1652 128),Z6911,(R u128 Z1652 128),(R u128 Z1652 128)⟩,Z2824⟩,⟨⟨Z403,Z4328,Z403,Z403⟩,⟨(R u118 Z1137 118),Z6170,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u101 Z1894 101),Z7118,(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u108 Z595 108),(R Z4770 u8 8),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u82 Z1347 82),(R (R Z6475 u47 47) u111 111),(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨(R u108 Z2147 108),Z7344,(R u108 Z2147 108),(R u108 Z2147 108)⟩,Z3384⟩,⟨⟨Z712,Z5113,Z712,Z712⟩,⟨Z1511,Z6738,Z1511,Z1511⟩,⟨Z2379,(R (R Z7707 u47 47) u111 111),Z2379,Z2379⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3719,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z752,(R Z5182 u114 114),Z752,Z752⟩,⟨Z1546,Z6777,Z1546,Z1546⟩,⟨(R u121 Z2529 121),(R (R Z7803 u47 47) u111 111),(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R Z4002 u8 8),(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z971 91),Z6035,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1787,Z6973,Z1787,Z1787⟩,(R u57 Z2926 57)⟩,⟨⟨Z475,Z4516,Z475,Z475⟩,⟨(R Z1195 u85 85),Z6225,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1958,Z7178,Z1958,Z1958⟩,(R u128 (R u118 Z3198 118) 128)⟩,⟨⟨(R Z643 u5 5),(R Z4836 u8 8),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u91 Z1385 91),Z6546,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2251 108),(R (R Z7429 u47 47) u111 111),(R u108 Z2251 108),(R u108 Z2251 108)⟩,Z3447⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3784,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z787,Z5424,Z787,Z787⟩,⟨(R u27 Z1571 27),Z6839,(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R (R u116 (R Z2696 u114 114) 116) u120 120)⟩,⟨⟨Z347,(R Z4048 u8 8),Z347,Z347⟩,⟨(R u82 Z1027 82),Z6080,(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨Z1848,(R (R Z7004 u47 47) u111 111),Z1848,Z1848⟩,(R u57 Z2948 57)⟩,⟨⟨Z509,(R Z4598 u114 114),Z509,Z509⟩,⟨(R Z1224 u8 8),Z6303,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R (R Z2034 u8 8) u38 38),Z7238,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,(R u128 (R (R Z3311 u120 120) u124 124) 128)⟩,⟨⟨Z678,Z4952,Z678,Z678⟩,⟨(R u27 Z1403 27),(R (R Z6610 u47 47) u111 111),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u37 Z2285 37),(R (R Z7463 u47 47) u111 111),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3858,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z818,(R (R Z5934 u47 47) u111 111),Z818,Z818⟩,⟨(R Z1630 u64 64),Z6886,(R Z1630 u64 64),(R Z1630 u64 64)⟩,(R (R u118 (R Z2800 u114 114) 118) u120 120)⟩,⟨⟨Z391,(R Z4166 u114 114),Z391,Z391⟩,⟨(R u21 (R Z1067 u5 5) 21),Z6128,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u116 (R u108 Z1864 108) 116),Z7058,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z560,(R Z4756 u8 8),Z560,Z560⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6449,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u121 Z2106 121),Z7281,(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z3347⟩,⟨⟨Z700,Z5090,Z700,Z700⟩,⟨(R Z1498 u85 85),Z6719,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2348,(R (R Z7662 u47 47) u111 111),Z2348,Z2348⟩,Z3603⟩⟩,⟨⟨⟨Z179,Z3882,Z179,Z179⟩,⟨(R u82 Z911 82),Z5990,(R u82 Z911 82),(R u82 Z911 82)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6920,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,Z2849⟩,⟨⟨(R u1 Z411 1),Z4374,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u118 Z1141 118),Z6186,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R u101 Z1898 101),Z7126,(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u121 Z3142 121)⟩,⟨⟨Z603,(R Z4787 u8 8),Z603,Z603⟩,⟨Z1356,Z6497,Z1356,Z1356⟩,⟨(R u108 Z2155 108),Z7354,(R u108 Z2155 108),(R u108 Z2155 108)⟩,Z3390⟩,⟨⟨Z716,(R Z5134 u120 120),Z716,Z716⟩,⟨Z1517,Z6748,Z1517,Z1517⟩,⟨Z2450,Z7733,Z2450,Z2450⟩,Z3663⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27493 ok27493)
