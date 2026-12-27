import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s32451 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391845) (lf 15838740588) (lf 57349)) (node (lf 88255274414891845003001860) (lf 1135009370343440442) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1597507) (lf 135800423866400) (lf 1597507) (lf 1597507)) (node (lf 9298240007368016167084) (lf 8781713105571002810380) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 95118293082253) (lf 138551552508028) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318390243469) (lf 6862945485923151052828) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465167) (lf 738678303241830432) (lf 5436465167) (lf 5436465167)) (node (lf 16443547829) (lf 7231844337501482516506) (lf 16443547829) (lf 16443547829))) (node (node (lf 1253401) (lf 1135014320024813612) (lf 1253401) (lf 1253401)) (node (lf 8855301943827363070096) (lf 6346436652957855711262) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 14832853203) (lf 1112519962998456388) (lf 14832853203) (lf 14832853203)) (node (lf 70926889590881) (lf 8117459193125526880288) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 7010483411371519295630) (lf 1144031966183538774) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1532059) (lf 1117024660526923820) (lf 1532059) (lf 1532059)) (node (lf 134706081079461) (lf 8117206980551277395980) (lf 134706081079461) (lf 134706081079461)) (node (lf 3506485) (lf 8781541988576371720240) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1335443) (lf 3285391) (lf 1335443) (lf 1335443)) (node (lf 6912598055) (lf 1035951069262037088) (lf 6912598055) (lf 6912598055)) (node (lf 1026937276964839618) (lf 990868890009886732) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 140203773452463) (lf 87970459942926) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 927828394321764486) (lf 1144021517937393688) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 11142112670088899641358) (lf 9371720694350722990108) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 14698586323) (lf 1071955128343183392) (lf 14698586323) (lf 14698586323)) (node (lf 2039993) (lf 882790194729222170) (lf 2039993) (lf 2039993))) (node (node (lf 85232590831888008332066826) (lf 1008913530995081268) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1098979476296319140) (lf 1144001175227007006) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 12839492374438441861148) (lf 1062958370958917683) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 3195149) (lf 10738466848) (lf 3195149) (lf 3195149))) (node (node (lf 10625756950164884652056) (lf 1135033563021803622) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 12953493661) (lf 8412553066105004310580) (lf 12953493661) (lf 12953493661)) (node (lf 16175128805) (lf 6051252709085342334988) (lf 16175128805) (lf 16175128805)) (node (lf 3408193) (lf 8707755023276515573828) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1105927) (lf 3506553) (lf 1105927) (lf 1105927)) (node (lf 11342766245) (lf 9297861658262689251352) (lf 11342766245) (lf 11342766245)) (node (lf 8486466157489704943750) (lf 882783600276701198) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 111830139851395718072385586) (lf 8117360104038119899150) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 221203) (lf 954870333990141982) (lf 221203) (lf 221203)) (node (lf 1450033) (lf 8264979100320919928860) (lf 1450033) (lf 1450033)) (node (lf 14832804037) (lf 12013830180) (lf 14832804037) (lf 14832804037)) (node (lf 17114816699) (lf 84670985928730) (lf 17114816699) (lf 17114816699))) (node (node (lf 1946378253) (lf 107215269199936) (lf 1946378253) (lf 1946378253)) (node (lf 1564823) (lf 9298113868637915480104) (lf 1564823) (lf 1564823)) (node (lf 70925010313249) (lf 974928) (lf 70925010313249) (lf 70925010313249)) (node (lf 3408153) (lf 8781532974780047196196) (lf 3408153) (lf 3408153))) (node (node (lf 123705863938193) (lf 1008892088102420508) (lf 123705863938193) (lf 123705863938193)) (node (lf 4362592315) (lf 131954280824896) (lf 4362592315) (lf 4362592315)) (node (lf 1925227) (lf 738667313292935180) (lf 1925227) (lf 1925227)) (node (lf 3162443) (lf 990900775847329862) (lf 3162443) (lf 3162443)))) (node (node (node (lf 11342585989) (lf 107212585435160) (lf 11342585989) (lf 11342585989)) (node (lf 1417261) (lf 8486340027006813945880) (lf 1417261) (lf 1417261)) (node (lf 1794255) (lf 882803943590625306) (lf 1794255) (lf 1794255)) (node (lf 8121131093) (lf 990869989521752078) (lf 8121131093) (lf 8121131093))) (node (node (lf 10182981059645553180690) (lf 1026927928699289640) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 106114751783057) (lf 9298113862040845713436) (lf 106114751783057) (lf 106114751783057)) (node (lf 15101255833) (lf 16577331248) (lf 15101255833) (lf 15101255833)) (node (lf 16980484317) (lf 738678308409212960) (lf 16980484317) (lf 16980484317))) (node (node (lf 14832345229) (lf 136352529055816) (lf 14832345229) (lf 14832345229)) (node (lf 12953526453) (lf 131952938647596) (lf 12953526453) (lf 12953526453)) (node (lf 59930162274341) (lf 1071977669606621276) (lf 59930162274341) (lf 59930162274341)) (node (lf 3326241) (lf 129753378816036) (lf 3326241) (lf 3326241))) (node (node (lf 1859747) (lf 1134999474738790440) (lf 1859747) (lf 1859747)) (node (lf 12819226783) (lf 9150611997831264501844) (lf 12819226783) (lf 12819226783)) (node (lf 1941613) (lf 8117459182130410602508) (lf 1941613) (lf 1941613)) (node (lf 3408215) (lf 1062970465587003472) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 155655) (lf 3408231) (lf 155655) (lf 155655)) (node (lf 125905692598437) (lf 16107307080) (lf 125905692598437) (lf 125905692598437)) (node (lf 811075) (lf 693631311851765772) (lf 811075) (lf 811075)) (node (lf 9298240007367613317292) (lf 6051225688587089690638) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 918828891648401540) (lf 878296495538143256) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 130304007577741) (lf 8486258964412544385052) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040714439) (lf 1112496870838009888) (lf 16040714439) (lf 16040714439)) (node (lf 1040503) (lf 8707583863400931000346) (lf 1040503) (lf 1040503))) (node (node (lf 10805780631) (lf 954870335063883822) (lf 10805780631) (lf 10805780631)) (node (lf 417827) (lf 8264916051025648255006) (lf 417827) (lf 417827)) (node (lf 16846119067) (lf 108857020432435) (lf 16846119067) (lf 16846119067)) (node (lf 14167680482238421467232) (lf 891800695740088352) (lf 14167680482238421467232) (lf 14167680482238421467232))) (node (node (lf 855771900802154638) (lf 131956428505155) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 16845856923) (lf 9372080991117006307372) (lf 16845856923) (lf 16845856923)) (node (lf 1892455) (lf 639588121490604044) (lf 1892455) (lf 1892455)) (node (lf 3424567) (lf 1071953475720052784) (lf 3424567) (lf 3424567)))) (node (node (node (lf 106501) (lf 3359091) (lf 106501) (lf 106501)) (node (lf 11745419399) (lf 1135032460087623780) (lf 11745419399) (lf 11745419399)) (node (lf 1630279) (lf 9395658764) (lf 1630279) (lf 1630279)) (node (lf 9372026984762365821102) (lf 6493992582353198022670) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 9731956877) (lf 878307490923020316) (lf 9731956877) (lf 9731956877)) (node (lf 12819243183) (lf 8412499009715336232988) (lf 12819243183) (lf 12819243183)) (node (lf 1744981) (lf 882803944261713956) (lf 1744981) (lf 1744981)) (node (lf 8389615707) (lf 8781532969282489057306) (lf 8389615707) (lf 8389615707))) (node (node (lf 120407194837147) (lf 1116999922052169780) (lf 120407194837147) (lf 120407194837147)) (node (lf 417831) (lf 7822194198753371848744) (lf 417831) (lf 417831)) (node (lf 123709890928797) (lf 1071965574978715718) (lf 123709890928797) (lf 123709890928797)) (node (lf 3326221) (lf 7231916400593078714404) (lf 3326221) (lf 3326221))) (node (node (lf 88521357631641) (lf 139654084452478) (lf 88521357631641) (lf 88521357631641)) (node (lf 16980123805) (lf 131953475518516) (lf 16980123805) (lf 16980123805)) (node (lf 16175128745) (lf 8117288045344570212364) (lf 16175128745) (lf 16175128745)) (node (lf 3178821) (lf 1062957271447371844) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4765048839) (lf 3375485) (lf 4765048839) (lf 4765048839)) (node (lf 11879653541) (lf 1080950782188306456) (lf 11879653541) (lf 11879653541)) (node (lf 180325276262470) (lf 78073312182286) (lf 180325276262470) (lf 180325276262470)) (node (lf 2007219) (lf 7305793436785970806798) (lf 2007219) (lf 2007219))) (node (node (lf 14161207443) (lf 1116999920575774750) (lf 14161207443) (lf 14161207443)) (node (lf 35737416605737) (lf 9150422815860589019164) (lf 35737416605737) (lf 35737416605737)) (node (lf 1098999269653364932) (lf 1112519960850972708) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 68727732019293) (lf 990876589007536154) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 6241394717) (lf 1026927930309902400) (lf 6241394717) (lf 6241394717)) (node (lf 9076653869361316282518) (lf 9298185926231953539112) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 6913040483) (lf 130853897093200) (lf 6913040483) (lf 6913040483)) (node (lf 3162395) (lf 108862657576996) (lf 3162395) (lf 3162395))) (node (node (lf 123708011454617) (lf 1134992877669023772) (lf 123708011454617) (lf 123708011454617)) (node (lf 4228341807) (lf 1144046259633373248) (lf 4228341807) (lf 4228341807)) (node (lf 7449960547) (lf 8117360102938608271372) (lf 7449960547) (lf 7449960547)) (node (lf 3342667) (lf 108860241739846) (lf 3342667) (lf 3342667)))) (node (node (node (lf 92368641507460) (lf 107213659177000) (lf 92368641507460) (lf 92368641507460)) (node (lf 59926403915789) (lf 1143997876692123672) (lf 59926403915789) (lf 59926403915789)) (node (lf 1925339) (lf 84667764465690) (lf 1925339) (lf 1925339)) (node (lf 8389566517) (lf 78073916162062) (lf 8389566517) (lf 8389566517))) (node (node (lf 2080579607) (lf 1135014319756378152) (lf 2080579607) (lf 2080579607)) (node (lf 106114751766673) (lf 9298167905236374257692) (lf 106114751766673) (lf 106114751766673)) (node (lf 16711852185) (lf 135802840023108) (lf 16711852185) (lf 16711852185)) (node (lf 14093889002893577470014) (lf 8117360113933724549152) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 34636831121435) (lf 1008922877850550356) (lf 34636831121435) (lf 34636831121435)) (node (lf 12953526441) (lf 7896161321232462676012) (lf 12953526441) (lf 12953526441)) (node (lf 13134604253569890156580) (lf 15973376110) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3375401) (lf 1062939680603734052) (lf 3375401) (lf 3375401))) (node (node (lf 29140078338083) (lf 963864887921655852) (lf 29140078338083) (lf 29140078338083)) (node (lf 70922862583857) (lf 9150621006130030886998) (lf 70922862583857) (lf 70922862583857)) (node (lf 1639378441399517284) (lf 891789700623810572) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3359067) (lf 15972810832) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441003) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8412526040113757855906) (lf 1008922874427998292) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1859779) (lf 882803942651101196) (lf 1859779) (lf 1859779)) (node (lf 13503516619794991923246) (lf 8707556835206096961550) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 25840603750407) (lf 878307490654584856) (lf 25840603750407) (lf 25840603750407)) (node (lf 15906218125) (lf 9371702679952213475356) (lf 15906218125) (lf 15906218125)) (node (lf 53331750412361) (lf 98417028759584) (lf 53331750412361) (lf 53331750412361)) (node (lf 2089207) (lf 738675006653104154) (lf 2089207) (lf 2089207))) (node (node (lf 12416458905) (lf 131954482987054) (lf 12416458905) (lf 12416458905)) (node (lf 1466531) (lf 9297933719155262193694) (lf 1466531) (lf 1466531)) (node (lf 51133398294557) (lf 990900775847247923) (lf 51133398294557) (lf 51133398294557)) (node (lf 3227907) (lf 1071944679627030560) (lf 3227907) (lf 3227907))) (node (node (lf 53328528793629) (lf 1144037463741677664) (lf 53328528793629) (lf 53328528793629)) (node (lf 16980123835) (lf 1135002771931070510) (lf 16980123835) (lf 16980123835)) (node (lf 13208400238163494748198) (lf 7231817308207136849932) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3359035) (lf 129754184122416) (lf 3359035) (lf 3359035)))) (node (node (node (lf 565253) (lf 3506547) (lf 565253) (lf 565253)) (node (lf 26940786663461) (lf 5829873772398985314328) (lf 26940786663461) (lf 26940786663461)) (node (lf 98531217821735768226848834) (lf 1062947927746248716) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 132507192107185) (lf 8117306060842591354894) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 11879456911) (lf 1026927927893983260) (lf 11879456911) (lf 11879456911)) (node (lf 11745419407) (lf 9297942725255005323292) (lf 11745419407) (lf 11745419407)) (node (lf 64327672045637) (lf 1112497970618089508) (lf 64327672045637) (lf 64327672045637)) (node (lf 8523833403) (lf 108861986488346) (lf 8523833403) (lf 8523833403))) (node (node (lf 981871590655615122) (lf 107214866546746) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1564857) (lf 9371720700947792756776) (lf 1564857) (lf 1564857)) (node (lf 8265136760400524181660) (lf 108860242059334) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3260687) (lf 96768029491236) (lf 3260687) (lf 3260687))) (node (node (lf 123705863954585) (lf 83572547977240) (lf 123705863954585) (lf 123705863954585)) (node (lf 16979959965) (lf 9298185932829023305780) (lf 16979959965) (lf 16979959965)) (node (lf 16711983273) (lf 720652914783420428) (lf 16711983273) (lf 16711983273)) (node (lf 3293509) (lf 8707854102468317904964) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1368199) (lf 3473789) (lf 1368199) (lf 1368199)) (node (lf 1450153) (lf 1080958478769815576) (lf 1450153) (lf 1450153)) (node (lf 647179) (lf 12013649934) (lf 647179) (lf 647179)) (node (lf 2056403) (lf 8707745986390446866446) (lf 2056403) (lf 2056403))) (node (node (lf 5704491027) (lf 878297596123529256) (lf 5704491027) (lf 5704491027)) (node (lf 1369129474381430828) (lf 1080969474154692636) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1540295949585793046) (lf 1112497971423395888) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 14020102025499227619420) (lf 6493992592248802672672) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 10805813403) (lf 1135014321366990912) (lf 10805813403) (lf 10805813403)) (node (lf 3825639449) (lf 1080962878158569516) (lf 3825639449) (lf 3825639449)) (node (lf 15369789603) (lf 8590909520) (lf 15369789603) (lf 15369789603)) (node (lf 3326235) (lf 11006509092) (lf 3326235) (lf 3326235))) (node (node (lf 8265006124671624773784) (lf 810734804009386014) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 8523341855) (lf 1144037459110920264) (lf 8523341855) (lf 8523341855)) (node (lf 15906726115) (lf 7305793435686459179020) (lf 15906726115) (lf 15906726115)) (node (lf 3260753) (lf 990900778263347270) (lf 3260753) (lf 3260753)))) (node (node (node (lf 106507) (lf 107214867136570) (lf 106507) (lf 106507)) (node (lf 15906250925) (lf 6641539521041959993372) (lf 15906250925) (lf 15906250925)) (node (lf 13758931085) (lf 990876586591281178) (lf 13758931085) (lf 13758931085)) (node (lf 16980582645) (lf 990869991937769486) (lf 16980582645) (lf 16980582645))) (node (node (lf 10671562903) (lf 107213927022636) (lf 10671562903) (lf 10671562903)) (node (lf 132504104607913) (lf 9298185919634883772444) (lf 132504104607913) (lf 132504104607913)) (node (lf 136353804877976) (lf 1112510067393658948) (lf 136353804877976) (lf 136353804877976)) (node (lf 140204511772862) (lf 7305793446681575456800) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 10551816850933027094542) (lf 1117009268907638868) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 9150449853405299277976) (lf 9298113870836938735660) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 130307497681061) (lf 1071986465699643500) (lf 130307497681061) (lf 130307497681061)) (node (lf 3408175) (lf 8117450194722365145136) (lf 3408175) (lf 3408175))) (node (node (lf 55528357437477) (lf 1116987275252531244) (lf 55528357437477) (lf 55528357437477)) (node (lf 11806492703664705568800) (lf 9298276029010826690656) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1639378441399468076) (lf 76974404534284) (lf 1639378441399468076) (lf 1639378441399468076)) (node (lf 3195229) (lf 130850474541136) (lf 3195229) (lf 3195229))))) (node (node (node (node (lf 1597573) (lf 3309933) (lf 1597573) (lf 1597573)) (node (lf 8412526040113757855876) (lf 1135023663994601556) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 11953868501719538221060) (lf 891789700019830796) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 140203907735783) (lf 7231844330904412749838) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 96217938927759) (lf 1026927927625547800) (lf 96217938927759) (lf 96217938927759)) (node (lf 34637904994319) (lf 8264916049926136627228) (lf 34637904994319) (lf 34637904994319)) (node (lf 184724396580942) (lf 10737836064) (lf 184724396580942) (lf 184724396580942)) (node (lf 13872528070710259515448) (lf 7305703371390492999706) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 50029859676187) (lf 878307492533633076) (lf 50029859676187) (lf 50029859676187)) (node (lf 64325255864357) (lf 9150395795362336374814) (lf 64325255864357) (lf 64325255864357)) (node (lf 68725987057693) (lf 13288128563) (lf 68725987057693) (lf 68725987057693)) (node (lf 3547567) (lf 8781641058972081029152) (lf 3547567) (lf 3547567))) (node (node (lf 35736342732825) (lf 1135032463510175844) (lf 35736342732825) (lf 35736342732825)) (node (lf 12550774941) (lf 9298167915131978907694) (lf 12550774941) (lf 12550774941)) (node (lf 16040911047) (lf 84671790792716) (lf 16040911047) (lf 16040911047)) (node (lf 3506491) (lf 1062946277673500720) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1613957) (lf 3408249) (lf 1613957) (lf 1613957)) (node (lf 1333096278779019300) (lf 8264843990133075312664) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 1035945575865442498) (lf 1112477078420455438) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1007733) (lf 738668412804562958) (lf 1007733) (lf 1007733))) (node (node (lf 97317584773261) (lf 1144021518205829148) (lf 97317584773261) (lf 97317584773261)) (node (lf 16040452239) (lf 8412526031313100505116) (lf 16040452239) (lf 16040452239)) (node (lf 12544308438262509879364) (lf 990882084149420068) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16980599003) (lf 990876586591518746) (lf 16980599003) (lf 16980599003))) (node (node (lf 1286173) (lf 131954483085370) (lf 1286173) (lf 1286173)) (node (lf 1564851) (lf 8412553059507934543912) (lf 1564851) (lf 1564851)) (node (lf 9298167940976408625308) (lf 120954265763920) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 3195157) (lf 882795692287361060) (lf 3195157) (lf 3195157))) (node (node (lf 88521223381137) (lf 774704907478728732) (lf 88521223381137) (lf 88521223381137)) (node (lf 1135012671697289372) (lf 1144016568389795898) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 131956832239784) (lf 738667310071709708) (lf 131956832239784) (lf 131956832239784)) (node (lf 3375433) (lf 130855037943876) (lf 3375433) (lf 3375433)))) (node (node (node (lf 13355835527) (lf 3408255) (lf 13355835527) (lf 13355835527)) (node (lf 128654538801314) (lf 7822257240352062128152) (lf 128654538801314) (lf 128654538801314)) (node (lf 1679555) (lf 720660606197432346) (lf 1679555) (lf 1679555)) (node (lf 9224480056518695862450) (lf 108861181181966) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5704687641) (lf 107213658587176) (lf 5704687641) (lf 5704687641)) (node (lf 132503030849709) (lf 8265096193911231774748) (lf 132503030849709) (lf 132503030849709)) (node (lf 15101255893) (lf 990888681219186736) (lf 15101255893) (lf 15101255893)) (node (lf 16980599005) (lf 8117306070738196004896) (lf 16980599005) (lf 16980599005))) (node (node (lf 14832345243) (lf 123158389325896) (lf 14832345243) (lf 14832345243)) (node (lf 8120705081) (lf 9150422824656682041388) (lf 8120705081) (lf 8120705081)) (node (lf 59930162520101) (lf 14764925020) (lf 59930162520101) (lf 59930162520101)) (node (lf 3490079) (lf 120957285662756) (lf 3490079) (lf 3490079))) (node (node (lf 11208532131) (lf 1116979578671136798) (lf 11208532131) (lf 11208532131)) (node (lf 17114341567) (lf 139654083887176) (lf 17114341567) (lf 17114341567)) (node (lf 16846282987) (lf 8707745985290935238668) (lf 16846282987) (lf 16846282987)) (node (lf 3391829) (lf 8781713137456840015942) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1206980094170578948) (lf 123158389719136) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1417357) (lf 1080950782456741916) (lf 1417357) (lf 1417357)) (node (lf 1062970472097415308) (lf 16577151002) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16980549861) (lf 8781713106670514438158) (lf 16980549861) (lf 16980549861))) (node (node (lf 10671546503) (lf 1035935128222482476) (lf 10671546503) (lf 10671546503)) (node (lf 8855301943827497320616) (lf 1144046257217454108) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 6241869907) (lf 16577495108) (lf 6241869907) (lf 6241869907)) (node (lf 70927023841345) (lf 8707745996286051516448) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 88521357582479) (lf 1026938375871692886) (lf 88521357582479) (lf 88521357582479)) (node (lf 11585104751532957909018) (lf 9298167914032467279916) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15906676901) (lf 6493893502061884063756) (lf 15906676901) (lf 15906676901)) (node (lf 3309873) (lf 891809488611885104) (lf 3309873) (lf 3309873))) (node (node (lf 55528894275589) (lf 131953476108340) (lf 55528894275589) (lf 55528894275589)) (node (lf 12953526449) (lf 1135043461646352504) (lf 12953526449) (lf 12953526449)) (node (lf 139104396091565) (lf 990868892426141708) (lf 139104396091565) (lf 139104396091565)) (node (lf 3342685) (lf 8781713149551467921500) (lf 3342685) (lf 3342685)))))) (node (node (node (node (node (lf 155653) (lf 3457381) (lf 15972958318) (lf 155653)) (node (lf 88255274414894044026257412) (lf 131954281414720) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 565315) (lf 135801497608240) (lf 565315) (lf 565315)) (node (lf 8855504637150434525356) (lf 1062926486464200716) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 112711552868493) (lf 139651064135806) (lf 112711552868493) (lf 112711552868493)) (node (lf 130304007577765) (lf 7822176177757792567324) (lf 130304007577765) (lf 130304007577765)) (node (lf 7449731143) (lf 738678307805233184) (lf 7449731143) (lf 7449731143)) (node (lf 16443416757) (lf 720660608143589402) (lf 16443416757) (lf 16443416757))) (node (node (lf 2214797335) (lf 1144021519279570988) (lf 2214797335) (lf 2214797335)) (node (lf 1466419) (lf 8264898036627138740254) (lf 1466419) (lf 1466419)) (node (lf 16846135515) (lf 107764153057348) (lf 16846135515) (lf 16846135515)) (node (lf 70926889590849) (lf 108862389141536) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 720663361889681550) (lf 1026943873429831776) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 2056379) (lf 1135039059036438572) (lf 2056379) (lf 2056379)) (node (lf 130307497435301) (lf 78074720927756) (lf 130307497435301) (lf 130307497435301)) (node (lf 3522869) (lf 990888681219424304) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1597587) (lf 3309935) (lf 1597587) (lf 1597587)) (node (lf 11745435815) (lf 131956428898400) (lf 11745435815) (lf 11745435815)) (node (lf 954875284410613892) (lf 990890333708189708) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 9372026984762366017742) (lf 8707583856803861233678) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 927837190414786694) (lf 878294296783290396) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 11142328850567662002214) (lf 6641611578635998052380) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 14295916691) (lf 135800424497184) (lf 14295916691) (lf 14295916691)) (node (lf 2056315) (lf 8117450182627737239578) (lf 2056315) (lf 2056315))) (node (node (lf 85232590957989897477251082) (lf 1026927929504596020) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 466995) (lf 1080987066475216926) (lf 466995) (lf 466995)) (node (lf 12839492372788973043740) (lf 1062958375723958342) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 3244301) (lf 8781713116566119088160) (lf 3244301) (lf 3244301))) (node (node (lf 10625756967207516225564) (lf 1144040762276560998) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 16980123829) (lf 8486340042399976734772) (lf 16980123829) (lf 16980123829)) (node (lf 16711999717) (lf 7231844329804901122060) (lf 16711999717) (lf 16711999717)) (node (lf 3440961) (lf 891820486949388356) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1543626759) (lf 3539321) (lf 1543626759) (lf 1543626759)) (node (lf 11879653543) (lf 6641539518842936737816) (lf 11879653543) (lf 11879653543)) (node (lf 44535120453701) (lf 1112496869630050318) (lf 44535120453701) (lf 44535120453701)) (node (lf 2023669) (lf 96766553096206) (lf 2023669) (lf 2023669))) (node (node (lf 679955) (lf 1008913529518686238) (lf 679955) (lf 679955)) (node (lf 26941189365801) (lf 8412553052910864777244) (lf 26941189365801) (lf 26941189365801)) (node (lf 16443482325) (lf 16577232932) (lf 16443482325) (lf 16443482325)) (node (lf 9372081034554964132026) (lf 120956614574106) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 6241361947) (lf 954870336271843392) (lf 6241361947) (lf 6241361947)) (node (lf 2023615) (lf 8412724196293774934056) (lf 2023615) (lf 2023615)) (node (lf 70925010214945) (lf 2023504) (lf 70925010214945) (lf 70925010214945)) (node (lf 3424537) (lf 882795695508586532) (lf 3424537) (lf 3424537))) (node (node (lf 123708011454621) (lf 1026906486611935260) (lf 123708011454621) (lf 123708011454621)) (node (lf 4362592303) (lf 1080987068756918336) (lf 4362592303) (lf 4362592303)) (node (lf 7449976939) (lf 7231916387398939181068) (lf 7449976939) (lf 7449976939)) (node (lf 3195211) (lf 13288210502) (lf 3195211) (lf 3195211)))) (node (node (node (lf 11342651537) (lf 85771571191836) (lf 11342651537) (lf 11342651537)) (node (lf 26941055082509) (lf 9150422813661565763608) (lf 26941055082509) (lf 26941055082509)) (node (lf 1925327) (lf 1112496870435356698) (lf 1925327) (lf 1925327)) (node (lf 8121131061) (lf 9530114062) (lf 8121131061) (lf 8121131061))) (node (node (lf 10182981059645553131524) (lf 1035935127954047016) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 132504104607919) (lf 8486511165991677591580) (lf 132504104607919) (lf 132504104607919)) (node (lf 16711868569) (lf 891820490371940420) (lf 16711868569) (lf 16711868569)) (node (lf 1139548161054703836) (lf 7231916398394055458848) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 990879889489084556) (lf 138551552344136) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12416622761) (lf 1116987273641525292) (lf 12416622761) (lf 12416622761)) (node (lf 64328208785445) (lf 135804451029084) (lf 64328208785445) (lf 64328208785445)) (node (lf 3195173) (lf 130852890460196) (lf 3195173) (lf 3195173))) (node (node (lf 1351717) (lf 837764098355052588) (lf 1351717) (lf 1351717)) (node (lf 17114325167) (lf 9298185950421209350228) (lf 17114325167) (lf 17114325167)) (node (lf 68726792478821) (lf 108861046964236) (lf 68726792478821) (lf 68726792478821)) (node (lf 3424599) (lf 1071977664975962192) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 286727) (lf 3457383) (lf 286727) (lf 286727)) (node (lf 125906229469349) (lf 136349106503752) (lf 125906229469349) (lf 125906229469349)) (node (lf 1614019) (lf 1112477078286237708) (lf 1614019) (lf 1614019)) (node (lf 1957999) (lf 6493947546356924235790) (lf 1957999) (lf 1957999))) (node (node (lf 918828892453732493) (lf 878297595049787416) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 11611185293) (lf 1080956280014962716) (lf 11611185293) (lf 11611185293)) (node (lf 13893165199) (lf 891800691847618592) (lf 13893165199) (lf 13893165199)) (node (lf 974951) (lf 6493992588950267789338) (lf 974951) (lf 974951))) (node (node (lf 1253527) (lf 1008913530592428078) (lf 1253527) (lf 1253527)) (node (lf 417811) (lf 8412490003615593103390) (lf 417811) (lf 417811)) (node (lf 1810525) (lf 108863664291910) (lf 1810525) (lf 1810525)) (node (lf 14167680482238421270592) (lf 990879885126402080) (lf 14167680482238421270592) (lf 14167680482238421270592))) (node (node (lf 1318945) (lf 131956429316192) (lf 1318945) (lf 1318945)) (node (lf 12953542837) (lf 9150395804158429397038) (lf 12953542837) (lf 12953542837)) (node (lf 61029808365639) (lf 5903651734897633214476) (lf 61029808365639) (lf 61029808365639)) (node (lf 3473719) (lf 120958090969136) (lf 3473719) (lf 3473719)))) (node (node (node (lf 2483134469) (lf 3391859) (lf 2483134469) (lf 2483134469)) (node (lf 15503581351) (lf 131956831551590) (lf 15503581351) (lf 15503581351)) (node (lf 56630151028807) (lf 12013633548) (lf 56630151028807) (lf 56630151028807)) (node (lf 9372026984762097385646) (lf 7231862345302922264590) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 88520417992845) (lf 107212853280796) (lf 88520417992845) (lf 88520417992845)) (node (lf 11879702671) (lf 8486285986010308657180) (lf 11879702671) (lf 11879702671)) (node (lf 51132995625029) (lf 1112496871106445348) (lf 51132995625029) (lf 51132995625029)) (node (lf 8389615675) (lf 882790197950447642) (lf 8389615675) (lf 8389615675))) (node (node (lf 102815008776339) (lf 1135014320561684532) (lf 102815008776339) (lf 102815008776339)) (node (lf 417815) (lf 8412490009113151242280) (lf 417815) (lf 417815)) (node (lf 139103322218653) (lf 1112519963132674118) (lf 139103322218653) (lf 139103322218653)) (node (lf 3162383) (lf 7305703376888051138596) (lf 3162383) (lf 3162383))) (node (node (lf 88521357631633) (lf 1135043458626453624) (lf 88521357631633) (lf 88521357631633)) (node (lf 12148121757) (lf 1144013269854912564) (lf 12148121757) (lf 12148121757)) (node (lf 16711999657) (lf 87970325725196) (lf 16711999657) (lf 16711999657)) (node (lf 3195205) (lf 1071964470836330564) (lf 3195205) (lf 3195205)))) (node (node (node (lf 9666409167489918418951) (lf 3391869) (lf 9666409167489918418951) (lf 9666409167489918418951)) (node (lf 12416524453) (lf 9150296712871999160344) (lf 12416524453) (lf 12416524453)) (node (lf 180325276262468) (lf 135799216144398) (lf 180325276262468) (lf 180325276262468)) (node (lf 2023651) (lf 882783597659455502) (lf 2023651) (lf 2023651))) (node (node (lf 14161240211) (lf 1135014319085289502) (lf 14161240211) (lf 14161240211)) (node (lf 11215908654132681343016) (lf 9297996768450533867548) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1761367) (lf 90168544387108) (lf 1761367) (lf 1761367)) (node (lf 70926889492573) (lf 129752707727386) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 51129505521677) (lf 1035935129564659776) (lf 51129505521677) (lf 51129505521677)) (node (lf 1515577) (lf 9298275998224501112872) (lf 1515577) (lf 1515577)) (node (lf 7181475939) (lf 135805658841168) (lf 7181475939) (lf 7181475939)) (node (lf 3195163) (lf 8707755005684329529380) (lf 3195163) (lf 3195163))) (node (node (lf 123708011454609) (lf 1144000076923781148) (lf 123708011454609) (lf 123708011454609)) (node (lf 4228341791) (lf 1026937269984591944) (lf 4228341791) (lf 4228341791)) (node (lf 8255299691) (lf 96766418878476) (lf 8255299691) (lf 8255299691)) (node (lf 3178833) (lf 120959567364166) (lf 3178833) (lf 3178833)))) (node (node (node (lf 92369178378372) (lf 107213927612460) (lf 92369178378372) (lf 92369178378372)) (node (lf 11879686309) (lf 9298167903037351002136) (lf 11879686309) (lf 11879686309)) (node (lf 1053962173398220994) (lf 98416626106394) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 7852564565) (lf 120955809267726) (lf 7852564565) (lf 7852564565))) (node (node (lf 1677910023) (lf 1144021519011135528) (lf 1677910023) (lf 1677910023)) (node (lf 132504104607917) (lf 9371954881531346681884) (lf 132504104607917) (lf 132504104607917)) (node (lf 16711950489) (lf 990899676335603763) (lf 16711950489) (lf 16711950489)) (node (lf 140204578824383) (lf 96767761055776) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 18144022421519) (lf 1026937276360065108) (lf 18144022421519) (lf 18144022421519)) (node (lf 12953526425) (lf 8265096202707324796972) (lf 12953526425) (lf 12953526425)) (node (lf 15906676963) (lf 1048627) (lf 15906676963) (lf 15906676963)) (node (lf 3408169) (lf 1071946879858491428) (lf 3408169) (lf 3408169))) (node (node (lf 55528357404707) (lf 1008900884195442732) (lf 55528357404707) (lf 55528357404707)) (node (lf 70922862534705) (lf 9150612004428334268512) (lf 70922862534705) (lf 70922862534705)) (node (lf 1639370194860933164) (lf 990868890010124300) (lf 1639370194860933164) (lf 1639370194860933164)) (node (lf 3391835) (lf 1048656) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1106053) (lf 3178861) (lf 1106053) (lf 1106053)) (node (lf 8412490009117514285188) (lf 1026937272937513044) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1613893) (lf 1112496869495832588) (lf 1613893) (lf 1613893)) (node (lf 13503584176538449985582) (lf 693632416530776078) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 9961593097067773902854) (lf 107212584845336) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1433647) (lf 6420241642551826022428) (lf 1433647) (lf 1433647)) (node (lf 1513262256791076936) (lf 87968916832288) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 2023655) (lf 8117306067439661121562) (lf 2023655) (lf 2023655))) (node (node (lf 1515673) (lf 1116999921649516590) (lf 1515673) (lf 1515673)) (node (lf 1466515) (lf 9371720695450234617886) (lf 1466515) (lf 1466515)) (node (lf 68725718605853) (lf 990900781685899334) (lf 68725718605853) (lf 68725718605853)) (node (lf 3252619) (lf 87969520812064) (lf 3252619) (lf 3252619))) (node (node (lf 35736342749209) (lf 1035953271707844708) (lf 35736342749209) (lf 35736342749209)) (node (lf 12550840493) (lf 1144009971320029230) (lf 12550840493) (lf 12550840493)) (node (lf 13208400242012120989734) (lf 7305604284502109274124) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3391803) (lf 130853695766576) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630814725) (lf 3539315) (lf 4630814725) (lf 4630814725)) (node (lf 31339370061861) (lf 6420169582758764707864) (lf 31339370061861) (lf 31339370061861)) (node (lf 98530627489893313900199942) (lf 1071955127001006092) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16175194289) (lf 90169483231246) (lf 16175194289) (lf 16175194289))) (node (node (lf 97317584773263) (lf 131954482839580) (lf 97317584773263) (lf 97317584773263)) (node (lf 16040452263) (lf 9371729701549977747484) (lf 16040452263) (lf 16040452263)) (node (lf 6241820741) (lf 90165322604580) (lf 6241820741) (lf 6241820741)) (node (lf 8255135803) (lf 8707755000186771390490) (lf 8255135803) (lf 8255135803))) (node (node (lf 981886983952629915) (lf 954870335869190202) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1515687) (lf 6862999535715749363752) (lf 1515687) (lf 1515687)) (node (lf 9298167940976811344028) (lf 135802974634054) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 3293455) (lf 8707655926492527198244) (lf 3293455) (lf 3293455))) (node (node (lf 106113677910161) (lf 131951597060120) (lf 106113677910161) (lf 106113677910161)) (node (lf 864793395117523100) (lf 9150620987438333214772) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 16712081577) (lf 6493992581253686394892) (lf 16712081577) (lf 16712081577)) (node (lf 3342661) (lf 8781641078763290329156) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1630343) (lf 3539325) (lf 1630343) (lf 1630343)) (node (lf 1515689) (lf 6862999526919656341528) (lf 1515689) (lf 1515689)) (node (lf 876635) (lf 16577052686) (lf 876635) (lf 876635)) (node (lf 2056371) (lf 8781532962685419290638) (lf 2056371) (lf 2056371))) (node (node (lf 5704687635) (lf 878300894658461736) (lf 5704687635) (lf 5704687635)) (node (lf 1369129474381430824) (lf 131951864905756) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 14430134471) (lf 96762392371248) (lf 14430134471) (lf 14430134471)) (node (lf 14020088513050675347548) (lf 7231862355198526914592) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 121506840682651) (lf 1144021520621748288) (lf 121506840682651) (lf 121506840682651)) (node (lf 8120639541) (lf 7822257251347178405932) (lf 8120639541) (lf 8120639541)) (node (lf 8634112179769926238370) (lf 16576938064) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3490077) (lf 1062939679261327396) (lf 3490077) (lf 3490077))) (node (node (lf 8265006124671624741008) (lf 1008893187614048286) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 12953575611) (lf 1144039658134208584) (lf 12953575611) (lf 12953575611)) (node (lf 16846266603) (lf 882782498147827724) (lf 16846266603) (lf 16846266603)) (node (lf 3293521) (lf 129755660517446) (lf 3293521) (lf 3293521)))) (node (node (node (lf 122891) (lf 107215269789760) (lf 122891) (lf 122891)) (node (lf 1417381) (lf 6862900449926877265948) (lf 1417381) (lf 1417381)) (node (lf 15906611405) (lf 990890334647713818) (lf 15906611405) (lf 15906611405)) (node (lf 16712114405) (lf 129751902421006) (lf 16712114405) (lf 16712114405))) (node (node (lf 10268893319) (lf 954870334929666092) (lf 10268893319) (lf 10268893319)) (node (lf 132503030800529) (lf 9150620974244193681436) (lf 132503030800529) (lf 132503030800529)) (node (lf 136354475983000) (lf 13153894451) (lf 136354475983000) (lf 136354475983000)) (node (lf 140204243271870) (lf 882793493264105504) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 88521357615255) (lf 1135023667417153620) (lf 88521357615255) (lf 88521357615255)) (node (lf 1531963) (lf 9371900847131911159852) (lf 1531963) (lf 1531963)) (node (lf 125909316706469) (lf 5682236762817187397644) (lf 125909316706469) (lf 125909316706469)) (node (lf 3440943) (lf 107763951239216) (lf 3440943) (lf 3440943))) (node (node (lf 55528894308389) (lf 1135001673762045996) (lf 55528894308389) (lf 55528894308389)) (node (lf 12953575601) (lf 9298276031209849946212) (lf 12953575601) (lf 12953575601)) (node (lf 139104396091627) (lf 120955675049996) (lf 139104396091627) (lf 139104396091627)) (node (lf 3244381) (lf 129757136912476) (lf 3244381) (lf 3244381))))) (node (node (node (node (lf 1204359) (lf 3342701) (lf 1204359) (lf 1204359)) (node (lf 1368103) (lf 1008923973939626070) (lf 1368103) (lf 1368103)) (node (lf 11953940559313576148996) (lf 1112497969007476748) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 132507192058031) (lf 7305631307199385174030) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 113811198713999) (lf 131954482806808) (lf 113811198713999) (lf 113811198713999)) (node (lf 61027123601455) (lf 1080958479038251036) (lf 61027123601455) (lf 61027123601455)) (node (lf 184724396580936) (lf 12013797408) (lf 184724396580936) (lf 184724396580936)) (node (lf 1693419988264583224) (lf 792718202181648410) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 32437673615379) (lf 107214463893556) (lf 32437673615379) (lf 32437673615379)) (node (lf 11363716797751741530148) (lf 9297969747952281223198) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 68725718556701) (lf 13289021510) (lf 68725718556701) (lf 68725718556701)) (node (lf 3358983) (lf 990879887542419488) (lf 3358983) (lf 3358983))) (node (node (lf 53330676293661) (lf 1144039662764933220) (lf 53330676293661) (lf 53330676293661)) (node (lf 16980074669) (lf 9298185929530488422446) (lf 16980074669) (lf 16980074669)) (node (lf 16040911015) (lf 8707556834106585333772) (lf 16040911015) (lf 16040911015)) (node (lf 3522875) (lf 891820483728162884) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11074117765) (lf 3424633) (lf 11074117765) (lf 11074117765)) (node (lf 1333096279248805926) (lf 8486204919017992585240) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 963883583311200390) (lf 1112485874513608718) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 958563) (lf 7231916388498450808846) (lf 958563) (lf 958563))) (node (node (lf 11879587985) (lf 878294296917508126) (lf 11879587985) (lf 11879587985)) (node (lf 131403384938639) (lf 8486313007608072929308) (lf 131403384938639) (lf 131403384938639)) (node (lf 14832804051) (lf 990890335318802468) (lf 14832804051) (lf 14832804051)) (node (lf 16980598971) (lf 10335420442) (lf 16980598971) (lf 16980598971))) (node (node (lf 2214830107) (lf 1116999922454822970) (lf 2214830107) (lf 2214830107)) (node (lf 1466535) (lf 9297996775047603634216) (lf 1466535) (lf 1466535)) (node (lf 1843297) (lf 135804450734160) (lf 1843297) (lf 1843297)) (node (lf 3227925) (lf 8117450188125295378468) (lf 3227925) (lf 3227925))) (node (node (lf 106113677893785) (lf 837755302262030364) (lf 106113677893785) (lf 106113677893785)) (node (lf 1135009372759752860) (lf 9150611983537613340730) (lf 1135009372759752860) (lf 1135009372759752860)) (node (lf 136354878750888) (lf 8117306059743079727116) (lf 136354878750888) (lf 136354878750888)) (node (lf 3408201) (lf 13154385988) (lf 3408201) (lf 3408201)))) (node (node (node (lf 13356032135) (lf 3441023) (lf 13356032135) (lf 13356032135)) (node (lf 128655344124076) (lf 7896044216647034552344) (lf 128655344124076) (lf 128655344124076)) (node (lf 1794253) (lf 738675004706947098) (lf 1794253) (lf 1794253)) (node (lf 2007157) (lf 8707754993589701623822) (lf 2007157) (lf 2007157))) (node (node (lf 5704687645) (lf 954870334661230632) (lf 5704687645) (lf 5704687645)) (node (lf 106114751783081) (lf 8412670146501176623132) (lf 106114751783081) (lf 106114751783081)) (node (lf 16711868629) (lf 1112510066051481648) (lf 16711868629) (lf 16711868629)) (node (lf 139104664527069) (lf 90170691190816) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10805813389) (lf 125357412614216) (lf 10805813389) (lf 10805813389)) (node (lf 3825541145) (lf 9297996777246626889772) (lf 3825541145) (lf 3825541145)) (node (lf 55531981545509) (lf 16577691740) (lf 55531981545509) (lf 55531981545509)) (node (lf 3211553) (lf 8707854084876131860516) (lf 3211553) (lf 3211553))) (node (node (lf 1351843) (lf 1134993977180651550) (lf 1351843) (lf 1351843)) (node (lf 12819325103) (lf 1135043453861691464) (lf 12819325103) (lf 12819325103)) (node (lf 1958123) (lf 8781532961585907662860) (lf 1958123) (lf 1958123)) (node (lf 3490133) (lf 1062958372301406278) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1206988890263601156) (lf 125357412974692) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1941677) (lf 6346436651858344083484) (lf 1941677) (lf 1941677)) (node (lf 1695823) (lf 1062947928685772826) (lf 1695823) (lf 1695823)) (node (lf 16980549845) (lf 1062927585975828494) (lf 16980549845) (lf 16980549845))) (node (node (lf 14429708439) (lf 131952938606636) (lf 14429708439) (lf 14429708439)) (node (lf 8855234388183685070992) (lf 9298275991627431346204) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 8255152219) (lf 1062957276212330564) (lf 8255152219) (lf 8255152219)) (node (lf 70927023808609) (lf 8781532972581023940640) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 105014166282383) (lf 131955758227542) (lf 105014166282383) (lf 105014166282383)) (node (lf 1414197357163462682) (lf 9150611975841031946284) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 16443547845) (lf 7231763265011608305676) (lf 16443547845) (lf 16443547845)) (node (lf 3326257) (lf 8117459201921619902512) (lf 3326257) (lf 3326257))) (node (node (lf 88253503491431971867082756) (lf 1008908580776837178) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12953526433) (lf 1144050660901109880) (lf 12953526433) (lf 12953526433)) (node (lf 132507057627309) (lf 129751768203276) (lf 132507057627309) (lf 132507057627309)) (node (lf 3318163) (lf 1062970466929311836) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 286725) (lf 3539301) (lf 286725) (lf 286725)) (node (lf 88255274414894044227608580) (lf 116557896908872) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 581699) (lf 806222408020246540) (lf 581699) (lf 581699)) (node (lf 9298240007368015970476) (lf 1071933685718958092) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 774704907479523460) (lf 878287699444989976) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11879686285) (lf 8264898035527627112476) (lf 11879686285) (lf 11879686285)) (node (lf 5302181903) (lf 1112485875721568288) (lf 5302181903) (lf 5302181903)) (node (lf 9298276040562678857908) (lf 8117288053041151606810) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 3825475609) (lf 878307492130979886) (lf 3825475609) (lf 3825475609)) (node (lf 434227) (lf 6641602572536254922782) (lf 434227) (lf 434227)) (node (lf 14832853147) (lf 107760730431556) (lf 14832853147) (lf 14832853147)) (node (lf 70926889394241) (lf 8707755003485306273824) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 855771900802187414) (lf 1035951072684589152) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 16845856923) (lf 1144046258291195948) (lf 16845856923) (lf 16845856923)) (node (lf 134705543946405) (lf 8707502790911056789516) (lf 134705543946405) (lf 134705543946405)) (node (lf 3359031) (lf 11811815472) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1597603) (lf 3342703) (lf 1597603) (lf 1597603)) (node (lf 15503532199) (lf 1135030261064368224) (lf 15503532199) (lf 15503532199)) (node (lf 1026932878448541828) (lf 990868891822161932) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9372026984762366017710) (lf 8781370833098833657870) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 927837191354318991) (lf 878296495806578716) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 91277957943850287122137102) (lf 6862972507520915324956) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14430134419) (lf 806241101328810020) (lf 14430134419) (lf 14430134419)) (node (lf 8523849851) (lf 107762474844186) (lf 8523849851) (lf 8523849851))) (node (node (lf 85232590957988797898440714) (lf 1035935128759353396) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 516153) (lf 1135039058096914462) (lf 516153) (lf 516153)) (node (lf 12839492374438441811996) (lf 1062958371697426502) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 3260685) (lf 1062937481580478496) (lf 3260685) (lf 3260685))) (node (node (lf 10625756967207516225560) (lf 136355549569144) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 12953428125) (lf 9150422829054728552500) (lf 12953428125) (lf 12953428125)) (node (lf 15504023721) (lf 7305631306099873546252) (lf 15504023721) (lf 15504023721)) (node (lf 3522881) (lf 990899676335702084) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2617368583) (lf 3187075) (lf 2617368583) (lf 2617368583)) (node (lf 1384615) (lf 6862900447727854010392) (lf 1384615) (lf 1384615)) (node (lf 1477224663142154308) (lf 891811142040076302) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 2056437) (lf 8707655914397899292686) (lf 2056437) (lf 2056437))) (node (node (lf 1812127763) (lf 1026927928028200990) (lf 1812127763) (lf 1812127763)) (node (lf 35737416622125) (lf 8486340029205837201436) (lf 35737416622125) (lf 35737416622125)) (node (lf 16443416773) (lf 1062947929356861476) (lf 16443416773) (lf 16443416773)) (node (lf 2072701) (lf 8707854079378573721626) (lf 2072701) (lf 2072701))) (node (node (lf 51129237069837) (lf 963877535526600768) (lf 51129237069837) (lf 51129237069837)) (node (lf 2023591) (lf 1080987067146305576) (lf 2023591) (lf 2023591)) (node (lf 15101304993) (lf 129754385449040) (lf 15101304993) (lf 15101304993)) (node (lf 3490073) (lf 891802891542118436) (lf 3490073) (lf 3490073))) (node (node (lf 106113677861009) (lf 131951865495580) (lf 106113677861009) (lf 106113677861009)) (node (lf 4362592287) (lf 1117024661869101120) (lf 4362592287) (lf 4362592287)) (node (lf 7315742819) (lf 7305703363693911605260) (lf 7315742819) (lf 7315742819)) (node (lf 3244363) (lf 1062958370958999622) (lf 3244363) (lf 3244363)))) (node (node (node (lf 756688309946728580) (lf 107212853870620) (lf 756688309946728580) (lf 756688309946728580)) (node (lf 59926672416805) (lf 9297996766251510611992) (lf 59926672416805) (lf 59926672416805)) (node (lf 1794243) (lf 891811142845382682) (lf 1794243) (lf 1794243)) (node (lf 8389566565) (lf 1062927584633421838) (lf 8389566565) (lf 8389566565))) (node (node (lf 10182981059645553180676) (lf 131954482937896) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 132503030849681) (lf 1080987066340999196) (lf 132503030849681) (lf 132503030849681)) (node (lf 16711950549) (lf 1112497972765573188) (lf 16711950549) (lf 16711950549)) (node (lf 2089087) (lf 7305703374689027883040) (lf 2089087) (lf 2089087))) (node (node (lf 1302559) (lf 139651063988296) (lf 1302559) (lf 1302559)) (node (lf 12416622745) (lf 1135001672419442732) (lf 12416622745) (lf 12416622745)) (node (lf 13134604257418382426180) (lf 15839158380) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3309861) (lf 11006902308) (lf 3309861) (lf 3309861))) (node (node (lf 29139809902627) (lf 94567664255020) (lf 29139809902627) (lf 29139809902627)) (node (lf 17114325151) (lf 1135039061720793172) (lf 17114325151) (lf 17114325151)) (node (lf 59930565189677) (lf 8707754992490189996044) (lf 59930565189677) (lf 59930565189677)) (node (lf 3473751) (lf 120954869743696) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 548871) (lf 3539303) (lf 548871) (lf 548871)) (node (lf 125906229436549) (lf 138548129792072) (lf 125906229436549) (lf 125906229436549)) (node (lf 1630403) (lf 1112479277309526028) (lf 1630403) (lf 1630403)) (node (lf 69826438291503) (lf 7231817309306648477710) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 918828892453707908) (lf 878300893584719896) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 15906218149) (lf 9150341751067296202780) (lf 15906218149) (lf 15906218149)) (node (lf 16040714383) (lf 1112497970349654048) (lf 16040714383) (lf 16040714383)) (node (lf 974935) (lf 7231862351899992031258) (lf 974935) (lf 974935))) (node (node (lf 12416458905) (lf 1026927929101942830) (lf 12416458905) (lf 12416458905)) (node (lf 1482931) (lf 1080958479172468766) (lf 1482931) (lf 1482931)) (node (lf 68725987057755) (lf 108859637760070) (lf 68725987057755) (lf 68725987057755)) (node (lf 3162371) (lf 10738073632) (lf 3162371) (lf 3162371))) (node (node (lf 18144022470681) (lf 1117015865977405536) (lf 18144022470681) (lf 18144022470681)) (node (lf 12953542829) (lf 8412553062806469427246) (lf 12953542829) (lf 12953542829)) (node (lf 61029808136231) (lf 6051225687487578062860) (lf 61029808136231) (lf 61029808136231)) (node (lf 3506487) (lf 8707854091473201627184) (lf 3506487) (lf 3506487)))) (node (node (node (lf 4630618117) (lf 3424627) (lf 4630618117) (lf 4630618117)) (node (lf 8486285992611741450374) (lf 138554572406908) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 56630687899719) (lf 9396215820) (lf 56630687899719) (lf 56630687899719)) (node (lf 9372022478413690945710) (lf 7305649321597894688782) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 97316511015053) (lf 954870333855924252) (lf 97316511015053) (lf 97316511015053)) (node (lf 16040468655) (lf 1080959578549895196) (lf 16040468655) (lf 16040468655)) (node (lf 6241820755) (lf 891802890870874148) (lf 6241820755) (lf 6241820755)) (node (lf 8523833451) (lf 891797393983979546) (lf 8523833451) (lf 8523833451))) (node (node (lf 120409073901723) (lf 1144021519816441908) (lf 120409073901723) (lf 120409073901723)) (node (lf 93696104730989123072213014) (lf 1080958479843557416) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 139103053717661) (lf 108860241657907) (lf 139103053717661) (lf 139103053717661)) (node (lf 3211535) (lf 792723699739787300) (lf 3211535) (lf 3211535))) (node (node (lf 123705863954589) (lf 1144050657881211000) (lf 123705863954589) (lf 123705863954589)) (node (lf 16980025517) (lf 9298167918430513791028) (lf 16980025517) (lf 16980025517)) (node (lf 16712081637) (lf 8707583855704349605900) (lf 16712081637) (lf 16712081637)) (node (lf 3227973) (lf 107760730112068) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1171591) (lf 3416479) (lf 1171591) (lf 1171591)) (node (lf 1384613) (lf 9297870665461944008728) (lf 1384613) (lf 1384613)) (node (lf 745551) (lf 990869989521514510) (lf 745551) (lf 745551)) (node (lf 2023635) (lf 8117450176030667472910) (lf 2023635) (lf 2023635))) (node (node (lf 945853788618670227) (lf 1144021518340046878) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 11215908654132681343016) (lf 9371783744745506291740) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1540295949585891350) (lf 882803945067020336) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 68727329366109) (lf 130852219371546) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 6241361933) (lf 131954483134528) (lf 6241361933) (lf 6241361933)) (node (lf 4362543157) (lf 9372080988917983051816) (lf 4362543157) (lf 4362543157)) (node (lf 7181492323) (lf 8590590003) (lf 7181492323) (lf 7181492323)) (node (lf 3244315) (lf 891802894763343908) (lf 3244315) (lf 3244315))) (node (node (lf 7084274890716363292816) (lf 756691608480841758) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 8523341883) (lf 1144030862041055304) (lf 8523341883) (lf 8523341883)) (node (lf 13355992209000642732130) (lf 8707655913298387664908) (lf 13355992209000642732130) (lf 13355992209000642732130)) (node (lf 3211601) (lf 8707854103567829532742) (lf 3211601) (lf 3211601)))) (node (node (node (lf 92369178460294) (lf 107214061830190) (lf 92369178460294) (lf 92369178460294)) (node (lf 1450157) (lf 1135039057694261272) (lf 1450157) (lf 1450157)) (node (lf 14832738501) (lf 84670381948954) (lf 14832738501) (lf 14832738501)) (node (lf 7852564533) (lf 8707854072781503954958) (lf 7852564533) (lf 7852564533))) (node (node (lf 5838675991) (lf 878300894926897196) (lf 5838675991) (lf 5838675991)) (node (lf 132503030833297) (lf 8486529180390187106332) (lf 132503030833297) (lf 132503030833297)) (node (lf 123159665344664) (lf 990899682174271556) (lf 123159665344664) (lf 123159665344664)) (node (lf 140204511772910) (lf 8707655924293503942688) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 17044242358287) (lf 1035944475614822484) (lf 17044242358287) (lf 17044242358287)) (node (lf 16711688377) (lf 8412670155297269645356) (lf 16711688377) (lf 16711688377)) (node (lf 15369789637) (lf 1048695) (lf 15369789637) (lf 15369789637)) (node (lf 3457321) (lf 7305793455477668479024) (lf 3457321) (lf 3457321))) (node (node (lf 55528894275619) (lf 1026915282704957484) (lf 55528894275619) (lf 55528894275619)) (node (lf 70922862469153) (lf 9298185957018279116896) (lf 70922862469153) (lf 70922862469153)) (node (lf 1639378441399517228) (lf 9395896332) (lf 1639378441399517228) (lf 1639378441399517228)) (node (lf 3490139) (lf 1071986461069115472) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1204357) (lf 3195245) (lf 1204357) (lf 1204357)) (node (lf 8412526037914533249156) (lf 131955623592020) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 55531042054213) (lf 891789696731340812) (lf 55531042054213) (lf 55531042054213)) (node (lf 13503584176538181550126) (lf 6051252710184853962766) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 9961593105863866925062) (lf 954870333587488792) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 26941189316623) (lf 6862963500321660567580) (lf 26941189316623) (lf 26941189316623)) (node (lf 1513262256791076936) (lf 135800424103968) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 2023639) (lf 90170288537626) (lf 2023639) (lf 2023639))) (node (node (lf 1269787) (lf 1135014320159031342) (lf 1269787) (lf 1269787)) (node (lf 1482805) (lf 6862999530218191224862) (lf 1482805) (lf 1482805)) (node (lf 68725987057749) (lf 990900777659367494) (lf 68725987057749) (lf 68725987057749)) (node (lf 3326211) (lf 120957017227296) (lf 3326211) (lf 3326211))) (node (node (lf 53328528793625) (lf 131956697751652) (lf 53328528793625) (lf 53328528793625)) (node (lf 12550840477) (lf 9298113871936450363438) (lf 12550840477) (lf 12550840477)) (node (lf 16040911075) (lf 693631313797922828) (lf 16040911075) (lf 16040911075)) (node (lf 3440955) (lf 11812208688) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1155205) (lf 3252619) (lf 1155205) (lf 1155205)) (node (lf 10920724719606218145828) (lf 6641530511643681980440) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 98531217785703672605851654) (lf 98415686975500) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16175177905) (lf 8707601871202370748430) (lf 16175177905) (lf 16175177905))) (node (node (lf 10805715085) (lf 1116999920441557020) (lf 10805715085) (lf 10805715085)) (node (lf 12819226767) (lf 6862999529118679597084) (lf 12819226767) (lf 12819226767)) (node (lf 7852499029) (lf 98417297195044) (lf 7852499029) (lf 7852499029)) (node (lf 17114833147) (lf 8781541976481743814682) (lf 17114833147) (lf 17114833147))) (node (node (lf 981886983818403986) (lf 1008913531397734458) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1515671) (lf 810740296735686696) (lf 1515671) (lf 1515671)) (node (lf 9298167940976811278492) (lf 120952453726259) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 3326223) (lf 8781442902787499622436) (lf 3326223) (lf 3326223))) (node (node (lf 123705863954577) (lf 711654512695427100) (lf 123705863954577) (lf 123705863954577)) (node (lf 1135012671697354924) (lf 1135039059573309492) (lf 1135012671697354924) (lf 1135012671697354924)) (node (lf 136355549855972) (lf 7231862344203410636812) (lf 136355549855972) (lf 136355549855972)) (node (lf 3162439) (lf 990899678751719492) (lf 3162439) (lf 3162439)))) (node (node (node (lf 10134610055) (lf 3359103) (lf 10134610055) (lf 10134610055)) (node (lf 12550791341) (lf 9297969744653746339864) (lf 12550791341) (lf 12550791341)) (node (lf 12175328519692063621130) (lf 1071955127135223822) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 1859795) (lf 882783600880680974) (lf 1859795) (lf 1859795))) (node (node (lf 3557007385) (lf 878304193193394216) (lf 3557007385) (lf 3557007385)) (node (lf 1369129474381414440) (lf 1116978477548503068) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 14430036119) (lf 98418102501424) (lf 14430036119) (lf 14430036119)) (node (lf 139105067180253) (lf 7305649331493499338784) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10537361549) (lf 116561319460936) (lf 10537361549) (lf 10537361549)) (node (lf 4362543145) (lf 8412553061706957799468) (lf 4362543145) (lf 4362543145)) (node (lf 1876069) (lf 14764703795) (lf 1876069) (lf 1876069)) (node (lf 3408159) (lf 1071946878650286116) (lf 3408159) (lf 3408159))) (node (node (lf 8265006124671490523280) (lf 1026907586123563038) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 12953575599) (lf 1144040757645852744) (lf 12953575599) (lf 12953575599)) (node (lf 1941739) (lf 8117450174931155845132) (lf 1941739) (lf 1941739)) (node (lf 3342673) (lf 130855172161606) (lf 3342673) (lf 3342673)))) (node (node (node (lf 221195) (lf 13087408200) (lf 221195) (lf 221195)) (node (lf 11611185293) (lf 8264852999531353325596) (lf 11611185293) (lf 11611185293)) (node (lf 14832738445) (lf 10335182874) (lf 14832738445) (lf 14832738445)) (node (lf 16712114389) (lf 130851414065166) (lf 16712114389) (lf 16712114389))) (node (node (lf 10671546515) (lf 1008913530458210348) (lf 10671546515) (lf 10671546515)) (node (lf 132504104607889) (lf 1117024659453181980) (lf 132504104607889) (lf 132504104607889)) (node (lf 136354475966616) (lf 13154803780) (lf 136354475966616) (lf 136354475966616)) (node (lf 70927023841401) (lf 8117450185926272122912) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 88521357615247) (lf 1144030866671910996) (lf 88521357615247) (lf 88521357615247)) (node (lf 1414164371814629402) (lf 9150548925446248644652) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 16443613413) (lf 5903597691702104670220) (lf 16443613413) (lf 16443613413)) (node (lf 3457327) (lf 8707746005082144538672) (lf 3457327) (lf 3457327))) (node (node (lf 55528088969221) (lf 1144008873016803372) (lf 55528088969221) (lf 55528088969221)) (node (lf 12953575585) (lf 9372063007504822370404) (lf 12953575585) (lf 12953575585)) (node (lf 139104396091621) (lf 8707854071681992327180) (lf 139104396091621) (lf 139104396091621)) (node (lf 3277149) (lf 130856648556636) (lf 3277149) (lf 3277149))))) (node (node (node (node (lf 1335431) (lf 3162479) (lf 1335431) (lf 1335431)) (node (lf 3154452519) (lf 131955757809750) (lf 3154452519) (lf 3154452519)) (node (lf 11953940565910645915652) (lf 98415686582284) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 140203907735759) (lf 720654011073822734) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 113811198828687) (lf 1116999920173121560) (lf 113811198828687) (lf 113811198828687)) (node (lf 61026184060943) (lf 9150359765465805717532) (lf 61026184060943) (lf 61026184060943)) (node (lf 5839167571) (lf 16577200160) (lf 5839167571) (lf 5839167571)) (node (lf 1693423836756623416) (lf 8117360110635189665818) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 50031738740763) (lf 954870335466537012) (lf 50031738740763) (lf 50031738740763)) (node (lf 12416622757) (lf 8265006123018195828766) (lf 12416622757) (lf 12416622757)) (node (lf 12839492374438441861204) (lf 13288529990) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 3383707) (lf 129753110380576) (lf 3383707) (lf 3383707))) (node (node (lf 53330676293657) (lf 131956831969382) (lf 53330676293657) (lf 53330676293657)) (node (lf 16980074653) (lf 9298276001523035996206) (lf 16980074653) (lf 16980074653)) (node (lf 15503777959) (lf 8781343810401557757964) (lf 15503777959) (lf 15503777959)) (node (lf 3350935) (lf 8117459212916736180292) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221601413) (lf 3449251) (lf 13221601413) (lf 13221601413)) (node (lf 1333096279248805924) (lf 1080949682676662296) (lf 1333096279248805924) (lf 1333096279248805924)) (node (lf 1035941177349128326) (lf 882783596854009870) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1007699) (lf 7305703364793423233038) (lf 1007699) (lf 1007699))) (node (node (lf 792721505079378060) (lf 878296495940796446) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 131404458745999) (lf 9150395794262824747036) (lf 131404458745999) (lf 131404458745999)) (node (lf 14295916741) (lf 1112510065246175268) (lf 14295916741) (lf 14295916741)) (node (lf 17114816747) (lf 1062934181703188506) (lf 17114816747) (lf 17114816747))) (node (node (lf 18143888236557) (lf 1135014320964337722) (lf 18143888236557) (lf 18143888236557)) (node (lf 1466519) (lf 1144006672785145896) (lf 1466519) (lf 1466519)) (node (lf 70925010313297) (lf 655411) (lf 70925010313297) (lf 70925010313297)) (node (lf 3277077) (lf 107763145932836) (lf 3277077) (lf 3277077))) (node (node (lf 123705863938201) (lf 85771571232796) (lf 123705863938201) (lf 123705863938201)) (node (lf 1135012671294636188) (lf 9298185936127558189114) (lf 1135012671294636188) (lf 1135012671294636188)) (node (lf 136355549855912) (lf 90169349013516) (lf 136355549855912) (lf 136355549855912)) (node (lf 3457353) (lf 8781713136357328388164) (lf 3457353) (lf 3457353)))) (node (node (node (lf 10268844167) (lf 3309953) (lf 10268844167) (lf 10268844167)) (node (lf 128655344107682) (lf 8264979098121896673304) (lf 128655344107682) (lf 128655344107682)) (node (lf 1925325) (lf 806234503587856410) (lf 1925325) (lf 1925325)) (node (lf 8389599349) (lf 8781541969884674048014) (lf 8389599349) (lf 8389599349))) (node (node (lf 10182836931263069306884) (lf 963877533915988008) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 97318524493969) (lf 1080980469271134236) (lf 97318524493969) (lf 97318524493969)) (node (lf 14430150809) (lf 11811577904) (lf 14430150809) (lf 14430150809)) (node (lf 16980549869) (lf 8707601881097975398432) (lf 16980549869) (lf 16980549869))) (node (node (lf 121506840682637) (lf 126456924258376) (lf 121506840682637) (lf 121506840682637)) (node (lf 8120639529) (lf 9371783753541599313964) (lf 8120639529) (lf 8120639529)) (node (lf 64328745918533) (lf 1062970470351863900) (lf 64328745918533) (lf 64328745918533)) (node (lf 3244321) (lf 8781641061171104284708) (lf 3244321) (lf 3244321))) (node (node (lf 15235063971) (lf 774711504548495400) (lf 15235063971) (lf 15235063971)) (node (lf 12819325087) (lf 1144052852273938504) (lf 12819325087) (lf 12819325087)) (node (lf 1925347) (lf 882782501369053196) (lf 1925347) (lf 1925347)) (node (lf 3539285) (lf 1071965571556163654) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1206988891270258698) (lf 16107724944) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 15906218125) (lf 6420223628153316507676) (lf 15906218125) (lf 15906218125)) (node (lf 5436465223) (lf 1071955127940530202) (lf 5436465223) (lf 5436465223)) (node (lf 16980549813) (lf 1071934785230585870) (lf 16980549813) (lf 16980549813))) (node (node (lf 14429642887) (lf 131954482970668) (lf 14429642887) (lf 14429642887)) (node (lf 8855301943827497320592) (lf 9372062967922403770396) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 6241869851) (lf 1112518863486812228) (lf 6241869851) (lf 6241869851)) (node (lf 70927023808577) (lf 882793496485330976) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 87421577519247) (lf 1117010368419266646) (lf 87421577519247) (lf 87421577519247)) (node (lf 1564859) (lf 9298185928430976794668) (lf 1564859) (lf 1564859)) (node (lf 16443547813) (lf 7305550241306580729868) (lf 16443547813) (lf 16443547813)) (node (lf 3391797) (lf 108863462883376) (lf 3391797) (lf 3391797))) (node (node (lf 88255274414894044227608610) (lf 1026922979286351930) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12953460897) (lf 1144052859924365436) (lf 12953460897) (lf 12953460897)) (node (lf 139104127590573) (lf 130851279847436) (lf 139104127590573) (lf 139104127590573)) (node (lf 3514795) (lf 1071977666184069212) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 90119) (lf 3359079) (lf 90119) (lf 90119)) (node (lf 125906229436579) (lf 123154966773832) (lf 125906229436579) (lf 125906229436579)) (node (lf 680003) (lf 1112467182681440268) (lf 680003) (lf 680003)) (node (lf 9298226494919463764140) (lf 5903651735997144842254) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 918820095555379332) (lf 878294296514854936) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 15906250925) (lf 8412471988117571960860) (lf 15906250925) (lf 15906250925)) (node (lf 7449731087) (lf 882803943993278496) (lf 7449731087) (lf 7449731087)) (node (lf 991351) (lf 87971265249306) (lf 991351) (lf 991351))) (node (node (lf 1261038684137005078) (lf 107214061240366) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 483379) (lf 7822194193255813709854) (lf 483379) (lf 483379)) (node (lf 14698569883) (lf 135802840416324) (lf 14698569883) (lf 14698569883)) (node (lf 70926620958785) (lf 8781541979780278698016) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 855771900802187406) (lf 131956428505099) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 12819325083) (lf 9298276000423524368428) (lf 12819325083) (lf 12819325083)) (node (lf 9003074083391570215076) (lf 8781289767206029213708) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3408183) (lf 1062946276331094064) (lf 3408183) (lf 3408183)))) (node (node (node (lf 873787397950718084) (lf 3482023) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11745419427) (lf 1117018061578109028) (lf 11745419427) (lf 11745419427)) (node (lf 1026937276495052932) (lf 1112510063635562508) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 8855513644349823500462) (lf 720654014295048206) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 927837191354310790) (lf 878300893853155356) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 11879702695) (lf 8264925057125391384604) (lf 11879702695) (lf 11879702695)) (node (lf 8043744303020015894674) (lf 1112485875990003748) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8389615723) (lf 8707745992987516633114) (lf 8389615723) (lf 8389615723))) (node (node (lf 87421711769747) (lf 131954483036212) (lf 87421711769747) (lf 87421711769747)) (node (lf 466983) (lf 6862963506918730334248) (lf 466983) (lf 466983)) (node (lf 139103322218709) (lf 1112518863621029958) (lf 139103322218709) (lf 139103322218709)) (node (lf 3293453) (lf 1071944680835235872) (lf 3293453) (lf 3293453))) (node (node (lf 10625756967207516209176) (lf 138554572824700) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 16980123821) (lf 9297996781644673400884) (lf 16980123821) (lf 16980123821)) (node (lf 16712081639) (lf 720652911562194956) (lf 16712081639) (lf 16712081639)) (node (lf 3547567) (lf 13153992772) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4764852231) (lf 3219847) (lf 4764852231) (lf 4764852231)) (node (lf 11879653541) (lf 8264852997332330070040) (lf 11879653541) (lf 11879653541)) (node (lf 180324806475844) (lf 98415820800014) (lf 180324806475844) (lf 180324806475844)) (node (lf 2007267) (lf 8781442890692871716878) (lf 2007267) (lf 2007267))) (node (node (lf 10403111059) (lf 131954482855966) (lf 10403111059) (lf 10403111059)) (node (lf 35737416622121) (lf 1080966175619760156) (lf 35737416622121) (lf 35737416622121)) (node (lf 134705007206597) (lf 1071955128611618852) (lf 134705007206597) (lf 134705007206597)) (node (lf 70926889607277) (lf 8781641055673546145818) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 2214830093) (lf 1008913531800387648) (lf 2214830093) (lf 2214830093)) (node (lf 2023575) (lf 9298167911833444024360) (lf 2023575) (lf 2023575)) (node (lf 15101296800) (lf 135805524607056) (lf 15101296800) (lf 15101296800)) (node (lf 3522841) (lf 8117459195324550135844) (lf 3522841) (lf 3522841))) (node (node (lf 123705863905425) (lf 1116978479159509020) (lf 123705863905425) (lf 123705863905425)) (node (lf 8523358271) (lf 1135039060378615872) (lf 8523358271) (lf 8523358271)) (node (lf 8255283307) (lf 792710505600253964) (lf 8255283307) (lf 8255283307)) (node (lf 3293515) (lf 1071965570347958342) (lf 3293515) (lf 3293515)))) (node (node (node (lf 83572548485252) (lf 107212988088350) (lf 83572548485252) (lf 83572548485252)) (node (lf 59926672416781) (lf 131951596470296) (lf 59926672416781) (lf 59926672416781)) (node (lf 1925315) (lf 1112497969947000858) (lf 1925315) (lf 1925315)) (node (lf 8389566549) (lf 1071934784022380558) (lf 8389566549) (lf 8389566549))) (node (node (lf 1237015) (lf 1116999921246863400) (lf 1237015) (lf 1237015)) (node (lf 132503030833321) (lf 9150593952646429409308) (lf 132503030833321) (lf 132503030833321)) (node (lf 15101239449) (lf 107764152664132) (lf 15101239449) (lf 15101239449)) (node (lf 70927023726655) (lf 792721500716531744) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 18144022454287) (lf 963886881576763476) (lf 18144022454287) (lf 18144022454287)) (node (lf 16711622837) (lf 1144008871808401452) (lf 16711622837) (lf 16711622837)) (node (lf 13134604257418382426148) (lf 15972810803) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3326245) (lf 8781713118765142343716) (lf 3326245) (lf 3326245))) (node (node (lf 55528088969251) (lf 954857688666898476) (lf 55528088969251) (lf 55528088969251)) (node (lf 1581121) (lf 9298276022413756923988) (lf 1581121) (lf 1581121)) (node (lf 68726792429613) (lf 8781541968785162420236) (lf 68726792429613) (lf 68726792429613)) (node (lf 3490135) (lf 15838576720) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 548883) (lf 3359083) (lf 548883) (lf 548883)) (node (lf 6641602578041397330052) (lf 139647641436232) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1728707) (lf 1112485874379390988) (lf 1728707) (lf 1728707)) (node (lf 13503584176538450182222) (lf 693632413309550606) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 1171471) (lf 878304192119652376) (lf 1171471) (lf 1171471)) (node (lf 130303739076749) (lf 9297915703657241051164) (lf 130303739076749) (lf 130303739076749)) (node (lf 130855776862350) (lf 87966299349024) (lf 130855776862350) (lf 130855776862350)) (node (lf 2040055) (lf 7305649328194964455450) (lf 2040055) (lf 2040055))) (node (node (lf 1319065) (lf 1035935128356700206) (lf 1319065) (lf 1319065)) (node (lf 1532083) (lf 9150359766565317345310) (lf 1532083) (lf 1532083)) (node (lf 68725718605909) (lf 135802974240838) (lf 68725718605909) (lf 68725718605909)) (node (lf 3195139) (lf 1062937480238071840) (lf 3195139) (lf 3195139))) (node (node (lf 35736342749213) (lf 1135030264486920288) (lf 35736342749213) (lf 35736342749213)) (node (lf 12953542813) (lf 9150422825756193669166) (lf 12953542813) (lf 12953542813)) (node (lf 13208400242012121219110) (lf 6493947545257412608012) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3522871) (lf 8781641067768174051376) (lf 3522871) (lf 3522871)))) (node (node (node (lf 303109) (lf 3473779) (lf 303109) (lf 303109)) (node (lf 1384489) (lf 1135043455203901560) (lf 1384489) (lf 1384489)) (node (lf 56629748359175) (lf 16577036300) (lf 56629748359175) (lf 56629748359175)) (node (lf 16175194349) (lf 738668409583337486) (lf 16175194349) (lf 16175194349))) (node (node (lf 10805715087) (lf 1008913529384468508) (lf 10805715087) (lf 10805715087)) (node (lf 131404458762415) (lf 9150368772665060474908) (lf 131404458762415) (lf 131404458762415)) (node (lf 5704933445) (lf 891811143516471332) (lf 5704933445) (lf 5704933445)) (node (lf 8523833435) (lf 8117459189826991996954) (lf 8523833435) (lf 8523833435))) (node (node (lf 837756402579759250) (lf 878307492936286266) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1515699) (lf 9297933724652820332584) (lf 1515699) (lf 1515699)) (node (lf 9298167940976811344076) (lf 108863664685126) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 3244303) (lf 8117360116132747804708) (lf 3244303) (lf 3244303))) (node (node (lf 106113677910169) (lf 1144052856904466556) (lf 106113677910169) (lf 106113677910169)) (node (lf 16980025501) (lf 9150611980239078457396) (lf 16980025501) (lf 16980025501)) (node (lf 16175112361) (lf 8781370831999322030092) (lf 16175112361) (lf 16175112361)) (node (lf 3260741) (lf 120959433146436) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1237127) (lf 3441021) (lf 1237127) (lf 1237127)) (node (lf 12416589993) (lf 6862945483724127797272) (lf 12416589993) (lf 12416589993)) (node (lf 876623) (lf 9529876494) (lf 876623) (lf 876623)) (node (lf 2056419) (lf 107761669537806) (lf 2056419) (lf 2056419))) (node (node (lf 3556974611) (lf 878296496611885096) (lf 3556974611) (lf 3556974611)) (node (lf 1369121227842879528) (lf 8265006121918684200988) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 12618104419007622332438) (lf 1112496871911751728) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 14020102025499227619436) (lf 10335813658) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 10478164982626875817996) (lf 1116999922857476160) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 3825639465) (lf 1080959579623637036) (lf 3825639465) (lf 3825639465)) (node (lf 15504023779) (lf 12013535312) (lf 15504023779) (lf 15504023779)) (node (lf 3277083) (lf 990882084149657636) (lf 3277083) (lf 3277083))) (node (node (lf 8264866511433774596240) (lf 774706006990356510) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 4228243487) (lf 1144031961552699464) (lf 4228243487) (lf 4228243487)) (node (lf 16040960235) (lf 8781442889593360089100) (lf 16040960235) (lf 16040960235)) (node (lf 3244369) (lf 8781641079862801956934) (lf 3244369) (lf 3244369)))) (node (node (node (lf 92369178460292) (lf 107214464483380) (lf 92369178460292) (lf 92369178460292)) (node (lf 11879686285) (lf 9298275989428408090648) (lf 11879686285) (lf 11879686285)) (node (lf 15906480325) (lf 135800021450778) (lf 15906480325) (lf 15906480325)) (node (lf 7852433461) (lf 8781641049076476379150) (lf 7852433461) (lf 7852433461))) (node (node (lf 5838725143) (lf 878307491996762156) (lf 5838725143) (lf 5838725143)) (node (lf 106114751733905) (lf 9150611967044938924060) (lf 106114751733905) (lf 106114751733905)) (node (lf 1117015867253227672) (lf 990899678147739716) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 1148555360443678910) (lf 8781442900588476366880) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 10551816850933027127318) (lf 131955624009812) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 12416524441) (lf 9150539918246993887276) (lf 12416524441) (lf 12416524441)) (node (lf 15369789605) (lf 2023552) (lf 15369789605) (lf 15369789605)) (node (lf 3522857) (lf 882802289357127728) (lf 3522857) (lf 3522857))) (node (node (lf 29140078370853) (lf 131952939237420) (lf 29140078370853) (lf 29140078370853)) (node (lf 11806208975238511067168) (lf 1135039062526099552) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 13429788191944845590572) (lf 1062926485121794060) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3178845) (lf 129750962896976) (lf 3178845) (lf 3178845))))) (node (node (node (node (lf 1335429) (lf 3244397) (lf 1335429) (lf 1335429)) (node (lf 8412526040113556504708) (lf 1117009265485086804) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 11953940565910847266882) (lf 891811141905858572) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 140203907735787) (lf 6493974567954688507918) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 9961593105864873598986) (lf 1008913529116033048) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 61026184060967) (lf 7822194192156302082076) (lf 61026184060967) (lf 61026184060967)) (node (lf 184723389923400) (lf 990879885126164512) (lf 184723389923400) (lf 184723389923400)) (node (lf 1693423836756623476) (lf 7231916395095520575514) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 32437673631771) (lf 1144021519413788718) (lf 32437673631771) (lf 32437673631771)) (node (lf 3825639461) (lf 8264952079822667284510) (lf 3825639461) (lf 3825639461)) (node (lf 53332555767837) (lf 1112510067527876678) (lf 53332555767837) (lf 53332555767837)) (node (lf 3514795) (lf 8707854082677108604960) (lf 3514795) (lf 3514795))) (node (node (lf 53330676293663) (lf 1117018065000661092) (lf 53330676293663) (lf 53330676293663)) (node (lf 16980074677) (lf 8412724199592309817390) (lf 16980074677) (lf 16980074677)) (node (lf 15504007367) (lf 8117261023746805940236) (lf 15504007367) (lf 15504007367)) (node (lf 3473723) (lf 8781713125362212110384) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1351813) (lf 3375481) (lf 1351813) (lf 1351813)) (node (lf 1333091880732508196) (lf 6862891440528599253016) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 98531217821735768159698950) (lf 806232303759261710) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 132507124990128) (lf 8781388847497343172622) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 11879456909) (lf 1135014318951071772) (lf 11879456909) (lf 11879456909)) (node (lf 16040583343) (lf 8264952078723155656732) (lf 16040583343) (lf 16040583343)) (node (lf 7852433477) (lf 135800692539428) (lf 7852433477) (lf 7852433477)) (node (lf 16980599019) (lf 891797397205205018) (lf 16980599019) (lf 16980599019))) (node (node (lf 981886983952621714) (lf 1026927929907249210) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 2023609) (lf 837761894499958824) (lf 2023609) (lf 2023609)) (node (lf 9298154428528259072156) (lf 120958292295760) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3178773) (lf 7305793448880598712356) (lf 3178773) (lf 3178773))) (node (node (lf 123708011454623) (lf 756690508969213980) (lf 123708011454623) (lf 123708011454623)) (node (lf 1135012671697354908) (lf 9298276004821570879540) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 1117024664420122792) (lf 7305649320498383061004) (lf 1117024664420122792) (lf 1117024664420122792)) (node (lf 3227975) (lf 129755526299716) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11208351879) (lf 3383707) (lf 11208351879) (lf 11208351879)) (node (lf 102266259734690) (lf 837753098406936600) (lf 102266259734690) (lf 102266259734690)) (node (lf 1695949) (lf 98415821193230) (lf 1695949) (lf 1695949)) (node (lf 1859763) (lf 8117459183229922230286) (lf 1859763) (lf 1859763))) (node (node (lf 5704491033) (lf 878307491728326696) (lf 5704491033) (lf 5704491033)) (node (lf 106114751783085) (lf 1144000075715379228) (lf 106114751783085) (lf 106114751783085)) (node (lf 1108003719927611542) (lf 135801497845808) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16980599021) (lf 738678305187987488) (lf 16980599021) (lf 16980599021))) (node (node (lf 121506572230797) (lf 117660831105096) (lf 121506572230797) (lf 121506572230797)) (node (lf 4362543129) (lf 1080966176693501996) (lf 4362543129) (lf 4362543129)) (node (lf 59930162520133) (lf 14765416540) (lf 59930162520133) (lf 59930162520133)) (node (lf 3440927) (lf 90168544067620) (lf 3440927) (lf 3440927))) (node (node (lf 1335331) (lf 131951999713310) (lf 1335331) (lf 1335331)) (node (lf 12953575583) (lf 138554572243016) (lf 12953575583) (lf 12953575583)) (node (lf 16040943843) (lf 107761535320076) (lf 16040943843) (lf 16040943843)) (node (lf 3375445) (lf 13288603718) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1155085) (lf 116561319952468) (lf 1155085) (lf 1155085)) (node (lf 15906218149) (lf 8486213928416270598172) (lf 15906218149) (lf 15906218149)) (node (lf 15906480269) (lf 12013748250) (lf 15906480269) (lf 15906480269)) (node (lf 16712114357) (lf 9530507278) (lf 16712114357) (lf 16712114357))) (node (node (lf 14429642899) (lf 1026927928967725100) (lf 14429642899) (lf 14429642899)) (node (lf 7084346957107568115856) (lf 1135039057962696732) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 1794139) (lf 13154312260) (lf 1794139) (lf 1794139)) (node (lf 70927023841377) (lf 107762877497376) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 105014166282395) (lf 1008923977362178134) (lf 105014166282395) (lf 105014166282395)) (node (lf 1414197357364863026) (lf 1080987067414741036) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 15906676933) (lf 6051171644292049518604) (lf 15906676933) (lf 15906676933)) (node (lf 3211569) (lf 8781532981377116962864) (lf 3211569) (lf 3211569))) (node (node (lf 55528894341157) (lf 98965710766132) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115691323553) (lf 9372081021903331885156) (lf 106115691323553) (lf 106115691323553)) (node (lf 132507057823917) (lf 8781641047976964751372) (lf 132507057823917) (lf 132507057823917)) (node (lf 3293533) (lf 14764998748) (lf 3293533) (lf 3293533))))) (node (node (node (node (lf 1597575) (lf 3211631) (lf 1597575) (lf 1597575)) (node (lf 6912548903) (lf 1026943870007279712) (lf 6912548903) (lf 6912548903)) (node (lf 125908377247941) (lf 135799081926668) (lf 125908377247941) (lf 125908377247941)) (node (lf 140203907735727) (lf 8117288046444081840142) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 783713206245908614) (lf 1135014318682636312) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 61027123585039) (lf 9297933718055750565916) (lf 61027123585039) (lf 61027123585039)) (node (lf 6107619411) (lf 1112518861070893088) (lf 6107619411) (lf 6107619411)) (node (lf 2040053) (lf 96767358402586) (lf 2040053) (lf 2040053))) (node (node (lf 85231410240267290920763402) (lf 963877534721294388) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 16443154597) (lf 1080969474288910366) (lf 16443154597) (lf 16443154597)) (node (lf 12839366271999406669852) (lf 16577511494) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 3178765) (lf 130852622024736) (lf 3178765) (lf 3178765))) (node (node (lf 10625612834976808796184) (lf 1117019164512288870) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 12953493677) (lf 8264979113515059462196) (lf 12953493677) (lf 12953493677)) (node (lf 9076870067985174806694) (lf 693631317019148300) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3375425) (lf 108864805060676) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13221798021) (lf 3473785) (lf 13221798021) (lf 13221798021)) (node (lf 11342766245) (lf 9150287705672744402968) (lf 11342766245) (lf 11342766245)) (node (lf 1035945575395639430) (lf 882803942785318926) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 811091) (lf 792711605111881742) (lf 811091) (lf 811091))) (node (node (lf 1204243) (lf 878307491057238046) (lf 1204243) (lf 1204243)) (node (lf 8781505959783715618958) (lf 7822257242551085383708) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 121510330785989) (lf 11006271524) (lf 121510330785989) (lf 121510330785989)) (node (lf 17114816731) (lf 1071941381092147226) (lf 17114816731) (lf 17114816731))) (node (node (lf 51129505521691) (lf 1144021520219095098) (lf 51129505521691) (lf 51129505521691)) (node (lf 1564839) (lf 8265096200508301541416) (lf 1564839) (lf 1564839)) (node (lf 53332555735073) (lf 1466448) (lf 53332555735073) (lf 53332555735073)) (node (lf 3375385) (lf 8707745998485074772004) (lf 3375385) (lf 3375385))) (node (node (lf 106113677893777) (lf 954848892573876252) (lf 106113677893777) (lf 106113677893777)) (node (lf 1564735) (lf 1135039059975962682) (lf 1564735) (lf 1564735)) (node (lf 136355549839528) (lf 8781388846397831544844) (lf 136355549839528) (lf 136355549839528)) (node (lf 3539273) (lf 1071964472044535876) (lf 3539273) (lf 3539273)))) (node (node (node (lf 10268844165) (lf 107215269134347) (lf 10268844165) (lf 10268844165)) (node (lf 128655344124066) (lf 8412553050711841521688) (lf 128655344124066) (lf 128655344124066)) (node (lf 1695939) (lf 792718200235491354) (lf 1695939) (lf 1695939)) (node (lf 8121131109) (lf 891790800135438350) (lf 8121131109) (lf 8121131109))) (node (node (lf 10182981046451145162756) (lf 1008913530189774888) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 132503030849705) (lf 9150539909450900865052) (lf 132503030849705) (lf 132503030849705)) (node (lf 16711950551) (lf 12013928496) (lf 16711950551) (lf 16711950551)) (node (lf 16980549853) (lf 8781388857392947822624) (lf 16980549853) (lf 16980549853))) (node (node (lf 14832378013) (lf 16107724872) (lf 14832378013) (lf 14832378013)) (node (lf 8120639513) (lf 1080969475228434476) (lf 8120639513) (lf 8120639513)) (node (lf 64328745918501) (lf 1112518865097424988) (lf 64328745918501) (lf 64328745918501)) (node (lf 3277089) (lf 990882086565675044) (lf 3277089) (lf 3277089))) (node (node (lf 1368227) (lf 92368640999464) (lf 1368227) (lf 1368227)) (node (lf 17114325179) (lf 8412724220483030745172) (lf 17114325179) (lf 17114325179)) (node (lf 2056427) (lf 891789697402585100) (lf 2056427) (lf 2056427)) (node (lf 3359063) (lf 14764703824) (lf 3359063) (lf 3359063)))) (node (node (node (lf 9887652997285959254020) (lf 136352529252472) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 11879686309) (lf 6641584557038233780252) (lf 11879686309) (lf 11879686309)) (node (lf 7449747535) (lf 98416626499610) (lf 7449747535) (lf 7449747535)) (node (lf 16443547861) (lf 6051252716781923729434) (lf 16443547861) (lf 16443547861))) (node (node (lf 7895918115861830975622) (lf 1116999921515298860) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8855301943827497287824) (lf 9372080982320913285148) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 12765696388745191374874) (lf 1071964475467087940) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 70927023611969) (lf 891800692518862880) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 105014032031887) (lf 1135024766928781398) (lf 105014032031887) (lf 105014032031887)) (node (lf 12819325083) (lf 9371972904725949218860) (lf 12819325083) (lf 12819325083)) (node (lf 15369543845) (lf 639588118269378572) (lf 15369543845) (lf 15369543845)) (node (lf 3473717) (lf 8707755012281399296048) (lf 3473717) (lf 3473717))) (node (node (lf 88255274378863047984037892) (lf 1116994971833925690) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 869299194036617376) (lf 135800021213210) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 9298240007368016167116) (lf 9396289548) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3375461) (lf 130857722298476) (lf 3375461) (lf 3375461)))))))
set_option maxRecDepth 524288 in
private def p32451 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a1c5f4500b8816402a8bfc4a90a61435e03890d6a2fb09ac82c517b84d6084a89ac249042543ee2a290fa8a07140c89a50d9806e43628bcc25100c945de17a8a9aa1f711b487d517588ae118429848238ff6208a2bdc56d0af619628b9c1e501b945c605d915ca2df00b413485610e2545960279164a2db0fdc15782fea2d708bc8b4c5890b71459e137808a82bb02d40ae516580a20d228b1c8170bd5057623a815d22c300d4043515f888600b424b87cd0e4201e28aec10f00df0944036c06d002601ba8adc40b08da130401f8422a2b3176c1568258a0570cb4320902b0f0d086612583488423086400b8210a2af015c15d80a2a2ab05f41a451358a021962889d1352225454e12983488f1f0cb43d3878e8e97211c3a5510b84ea43aa3f8c5dd22151d6e3ad87f0a2a316fc2de854f0b3d453e01b824d0431425e205846d0072425a390c8470e414536207846aa297102c01f84249043251c4a986fb129d1fd63fa88210f5d452630f90f2a28f1afc807514596962d1c37d8b4ca2870ad41a451418572403289fc5410a4144f62ef8658a27709d489cc1db04b944de2ed825a8ef71e743bd513589063fa2868c5db21a120ae4158640a267007410947598ffa1d62898c29302ca43b2897c51f21ee1f3240ac815108e1f32896c29305a144ae25485368e73211c39c51298ebe069a893c0e30e7720d439d47498e9221143d447e3907a1f8a892c5df0bba1962891c04d0152028a890c2b921e9447e0268035015201a288ec7d50ec31e743b0511b8bb2175c32c5119881600e4212511782ca068a88ac2d103460a4c0b280a6a2273f0c888c47f1fa9443e011846aa21b0dcc12e510b83c2097a87cc03b21f144262088658a20f176c882c27520b1440e0ed8256a203076c10750ff802a04d287ec4a90a4543be01d81db21dd1ca63ce8728a137120472c445188a2113484d50fb898214c287cc27501191d7e410875ea1ef211c3f850f58bb618a2879c5db04be009423550f18bb611aa877c275041d43b602680a6a1d70ae4874c5db20b1439e02680a90141438e2058471007a438a872c5431e05438e2bf8424a1c3013405780a0a1bf176c12f50dd8ef21f4a86dc44f218d43660ed8026a1af01ec38f88450e92050484d50d58a7a3f5a869c3810265425609e90b3018242523a7c8210e9d43460ed825ea19f00e403550cd80a610f2865c2732193076c10950c7a18201ea862c45921870c4c1888026a18340542f650bf821a019a85ec599087942ee080819d00d608bc16a50b98572028a85bc53d1f5d1de63fd8778a12300b484850b588ee023281fc473207d42ce0388029028e01e2858c17902f60d22802c21f200942be014807f202a17aa40cc7fb103142b6238808ca15700fc213461d8c3a185c235506f8d220f7c83750a98072109a3e4c7c908a9429e3d587cca14b1ca43ce87d4a1471cb4850c8471029427e2d984f286f30c1c08b8378a13b0c1c1bc485590ae21521a0c34107fd426e0608120a133423c03d47ab908e1eaa84bc4c1084542560909093a0321c7a848c0790832423e394879d0f65423634590048f4b1e943d388528f23215c3c8508b8f420fba844c56b0cb1421e077849d099d1bc634886f10682135a842c10f00cd420e08781d0a10312ec32c507f8cf217d437141878d0e0d4c0c3507d87c6189a83dc6870cc2404434d87dfa0f61f7a3c1c67d06411c6638c87828fb321343ec4da59b4a368c2218da69d03050c740507b90ae20da83bc35d0d0e41da3b6c8270ed920ee41e883aa0f31a8c1bb507784761a6c83ac76d104e20fa839c35d0d0e0c1433181ef030f1a6c18d877d1071060e0c18341030d362e0a18d8a8eb7211c3ad507187b20ffa3d1c7a3020d1d0e41e874290531f94405c82710151c7638e88290c811df6426877ca0df1b0437847858e3a1e14196480790ae201a814c32d20521cfa3d1c743107a1e8a836c68106411e7e3cf83eea0d7043c0354745841e161a38bc7170e8941a618786910d821962190c30d0641419e7ba86cb1ee141961e490638d560dda830c1f10469417e42b87dea0bb1ad4377505b8baa41660ed825897f72fec06f505783b208b25fdc7af0e7b208439e4bf98a0a04c25e2cbc517f21be45fd5055807a021a829c3d90de1205e40b87ad906a1eb2268c68d09a1402e01e900a8ee70a941968773107a1e2221ec40d0879414601e84710111413e14080888eeb209c3ba504d8056098c03d904b859e1c844238776a0930284051806900ce03ec1f0836f04491c4e03d87230e261eb420d50478a424116392904390421fd2820c4030ac200cc20d503f8baa11aa81ec5cf08d51d963fd8764a07712cc291503986fe05dc0975037853a025203dc07100f502560398094a06b0aac0515033803a005c818c25100d140be1b583fea05b133432087e12057213441547b5908a1ed2814c8570f09409e1238068a04b011c04a5023849a01a2810c3e5203f1ad4807501d8e3e1cae422872aa03704241a45019908a1d2280bc74b108e1cb280ac8190ff61c9a809c3c106ef0c1c1bb5011893a1332807c6910de1089634982250691403624680a6a01711c421246218d221884804c22b0b3d401e1a6824f860a07dc18d4243849e090c1a44be98d161a345f44b8f87820f0c5c750058a92163a34bc6870d2d) (ReplayFast.packedGroup 6 0x11c42608422a49f158490d524d845e07ea81ac04d2069492e080806aa2a709148a952498226042c1a45247809a019c0348113021609148a1834902fe027a922c4151291490e01080bf042a0c5406e52418c6e16fa91fc2bb057a0d228f2c1db23c948f61b9811ea2870ac48a15027806e01340589026a06b02c481a523b840e009a91cc57f215548de2e18610a46b1e6c3205233828e48c62e18832a2e745cc386522f857a43b28aac17f22a948b6033922d00d51cc627e81670e620482916c251017948ae00e8214a4531e143b4823a8c5318a42d0862ca44f15dc2105225806e019c0358247017911460b384510125488e06080dea4434854396521f808e12140b3813d243b024c80e8078a437170c2f5517b83b645ea90cc5c30bd1485e05f8136a3eb47d403c52158e4242ca908c4772421484e01a80b5010d484613e808ca41f09f4045520da11e461a905c73d0e4948262ce843ea40f098c03d520583c2154a888d11101c5480e26584a909e147ce8f9902480df02ec0374065806e0192900c261219147fe1538258a17b059485e51fd815e12348ab90b121c147ee057804d2173123485c51f98a76073a8fbc545039d47d6847841aa3e71cb4390807aa3e3174c2e88658a3df10d414985890c4d47b628186590ba611aa8f5c2b904bd20f6201883ca3d309c4301458388de160a8f3c0210425160e2c1914aa3cb09dc10951e38baa09c412c51e184c201ea8ebc4730b0215c48eb51df878a0b2a8eec5070cb1476e15c905aa29b202440085668db711cc2ff86db0daa140c8a68658a3b311cc2ba856b23af140c29a85310daa42028e2c5cf0506471241ec14d096620f28eac477006a02d48e9c27d0111474624690e6a39f09c4128863505f546de13b87c583b609348db46a78d4e1e743e251cd88de15dc88c51cba03a40928d7c039235d0f7e1ef86c10ddd42262ba90888f8f159c40187c6a393115c2318602a38f202c3c34055814201541a451c58c62180a8e1c6350c0947062aa8602a37f173c3178602a37b12f42628658a03713f4092410d821a406a8ddc7b323731ca403c51b7806e46d62bc8212a36718d42bc8602a36312cc20c47498e9246aa032c24d00c9205e0188816a35f014c03351ad84960dc28d5c0c10286048207ac34901ea03e401347318e9e1cc404951a98e5a024a8d3c5450a69469636585f0a347178c29147498e92461a8d0c425084612f433f856d0cb1467e04a87330ef20b3a8cec053004d466e36585eca333137421d474d818213f4039874d05260254396874b00224604886c1d722191d3612c825b03ae0dcc388874d0249405e89d905905260dcc04a901702491c5638a87c8a32f0304090518f8076463a8cac78123271c5c08351918172463240bc5eb102e461a8c7c275010941562389054a31b09bc828511383ba444a8c5c293014d462600b82588b0b15cc2c28658a30f12cc20e41098212090a289d0a10f1a144c2f6400fa03213f40078120a30b053403e5183a03213f4092800f801e1e228c0c4fd22df0304092512184ce4242889c56f0b2a154a888c1ed0e19436623182588f4b1e9436850d78916016405350bd87ce420a857c349212b166c1165091805201ea843c07b00020252824c24d00d5404614e9024a00b0024049485d8b860a74309485789160164050484d8e3e1cac04a484b80a6103486c48478fb612e2422c04d209120f60389090906b01d484a483380e242ba389c02d0e2520c601490d6830f198c0c3482f880645ba416c68d210d20ae34590048b231a2c2c845938d16164a2c7c68b0b1d10662018418883b100c20e44178806105a20dc40308350dd61838374899b1a3426648278d1a404234ec6870d391a6634386988d371a1c34d44cf8d1a133a374c6890dd110de202843686f70c1c1bd411f80ea047a092c0750249048e03a8122886310142184435880a10d2090c0750241025e039809686370c1418d409380e6024a219c405086501e6038807880fb01c403e407f80e201fa40ec7e922251ff624691208fd311f488847a7891242f23cdc7a70f351dbe3d3876e8e8f1e9c3a3479d907a1fa238dc83d0e351c563ce87148ecf1e743b347518f3a1d4239ac79d0e691e36423878c8023211c0084763908e1d8a3e1c7fd0f851f9e3fe87e68fb71ff43ed47538ffa1d4a401c82710051ef641387bc9023213441547c1909a1f02407c84d1095200642688008f2721343c945cd90ae173227fc85709fd012e42b804a8ff71fec42e4711906a1c423dbc8350f6d1e2642287888e1b211438647ed908a2072320c8330c811fae41886408fd320b432047c7905e19022e6c80f0b991f1640885cc89ff1fa427f47c38fda13fa3e0c7eb09fd11563e284548f1b1f0c22a478b8f8e11523c4c7c108a90cb63c6832c8f0f1e2c196471b8f120cb2387c7870659012e38d804a80231c3c00847158e2a0042388c71100211c363868010a04b12140399024a153102c854505d8d224172855c40b2155414e3489052888310342204439881a10e2376c6910dd91bbe34886ee894f103c25344238816108a379c6910de5033618980cca0131a4c804459f8d26167a803c66d200d10fe206843e8877103421d45538822154a210c40b0841109e2058426884b102c21244d78d2a135a8abc48d22ad416e13b905a97d3)) (q (ReplayFast.packedGroup 6 0x1a723d1c0e906ae1e8c9504235843a08d29f8c66306354fbe1f186f2a7db1be49f5c6a50dd14fa619687170d714f9e3be831aa7cb1a6436893e3901e20e29c5c48727154f863e98498a7bf0f8c80f53dd8d621ba2105c3630d02082c19053db81d2041a9ecc043008a1c6a062c0eb018946262429188818b03a4062844d01254f5e42a8768a7ab1b8430253d38a7612629e8c7ad08a94f3e43c8026a5c70f8497153cd828e068a9e5c22b057d4f261b78348a78f052c03e52bd85724af29e2c03704954f0e167835505a14f0613c932ea77f058487c53bd8056481a9ddc26121d54ee6120859d20ad4ede28292bea76b1b7c32c50d38a0a056486953b384964ec61a4914306fa095a9d7c481275b14f49b840c5818a03a4090533fa67e15929d5c8390d354ea602c8026a74f085c2d7820e84970c74125820ea74b0a4c88353a384f202329d0c74b23554e7e29f8498a73b119c316539b8c3e18da9ccc5db0c594e2e9c58094a72f014c0345395870e095a9c9c45d04b94e461b9913aa71f119c013527fa4fe124a86cc26f21b14e36021816b012548561ec86f2a26748543e64013802644ca9c5c7331046184a8bdc03722f54e2612b80210269048e27e816702454e1e09b802104ad4e16858809ea7070a74825807ca7031cb439092c682e7031c0b98130a02f09d480b537f84f24df60ad8084a6f709cc82c537980b21e9a9bbc28d0baa4d829bac5810ae219629b9c39704214dc696992c6a6df11fc7dc528f88b64a3a94ac47f1442429c94a536d860e0f2c3c7536b843e4da62a48590a6cf11fc24c526b8702096a887c509070a443a8f7c27722711f1e2e185cb0f8d216e42d86e8851f15e423b828f237d4626023872b0f6a47bc04a50d9815a0aac8c480890026005c86c80a2a3130aac22b845d231249aa907c477241d4d9627e813f02414d4e01a9352a4c3448c93092e2a6c700b420c533989824ce29b0c1db070209722f9c47308d217cc29b535f84ce01ea9aec44f26b709a42f5517f827245fa9acc26721b54d5e2bc8600a373052c29091b90ff14bbe977807ca6ab03bc413520980b648229a9c47108454d460149350a6974d2c78e535180f24d3e23e9322a69b210c34d534b8a863f9a9a4c23520ea1a6a8f0c72123c14d1e3e68498a05715248155345827a4b029a1c059091610ea9a0c2f50b7d4cfe34d88011071443e8878134a457004c915533d88fe125a96fc48525bd4cee2408494a67311b42105337937a26fc20a89c2a66b281c5088415143d4cce3308698a6630f94379532f88ea0584046532d8d0e0d7c074871aa6330304014931902494cae0af83b8a65300b403d532789020252992c2b3056e0d22902c56d0b2a4812991c7210f9a125a932d265106d4c862b5850289df1a5434784eea3eb00b48fa531f81ee009a98ec31103c2140a98dc1db006e085298cc74f0e4a01fa98bc46908c21a4c348862ca62b1a0c190531387c20f7486f5311901e2162987c4c30a054c362408496a617125c01892c4a6131e444245307805a426420c530588fa125a981c6930d22188a980c46908b6023497fc01704b91c4e2018712a5fb459403552fb8b8611fc3c452f98bd6155421352f782a24b3297ac2670bd94bce01a80b500cd4bc60a692c725df411428f52eda5a2110c975c7cd0f562882974c047086914ce299845b0a714b9e09e826700f904b6234812d04bd03e607c80f100cd4b96016928ca5c7019c03482232491496e01a925aa2cf05848b350c1a18201fa970c2ab07fa0bf296fc04708654b7601c8844a35713f48d552db84fa4b662ea825ca5af1fd429152d58ea21fe2969d0a509314b46221927aa59f1c9c399807b0002024a966c45d08b60e04965c1352593008412e52c78052053403c52c5a14e1062961c145258300b403c52bf870204d292dc47724b54af62469122a57701ac271843aa573087c11c52b78b5a084a304c65f0d2d1806300845d0c11089e01390c3044e0d2235cc0e9032a041a35bc6b70d7211aa052c2bd02f6029295ac0530f4d4ace2218494a563102c236846aa2fb176c8be52af8d6a1b8a956c6630d354aae358909ca553199c28d86d0a54f016424580a2a54b3bd43658ef8a0bb0f8c30f905c87e31be41e383f0a547186437952a1878a0fc294fc44f0f9e125a94ec481092e4a0404a529b8b9e181294cc03f03b615fc89a5297805609a403d52958a7a124a949c5c10d8a1812827c03b209d4a463b6877ea51f11a4301528d829601e2945c50502694a260a284fd0a3d16de34785b6a50f075c00852858e221c8a941c577237d4a0639a87d4a4ff1e243e551a9818246a293ec167012549ee29f84948ecf1d9c40d47b78f6e1f3a93cd0a500f149de852807aa4eb13f43c65273831e0b423cdc79b101949c600d806aa4df176c8f5526d8aaa1b1430351d388ee474a935c0ad04de0aac04480a308ba007412c478b8bd620643c552698066158420e5267808e121404952658f220dda931c22f00d9498687383e12245497e14e8096908b122c029843d108a10ea92ac03524a940de2439036a4bb1b2c2a08524a36302a4026803500cd288601891b09437281c50d842d1441496e05b82898512022292cc7350ff1034e0698202a4af00f42389255816e494e1378088a35301d4202804702ce00448d45251807a) (ReplayFast.packedGroup 6 0x7fe0198561249e1d9c0ff527788863d22930c44323ba378a91dc38104e6095a917c59b20ad47b6089924922aa48ba8f4c4b30a3d43fe13c838102aa4b3498090ff01191c3e3c9870ea3bb47742458cdd1bd9479e2b082650bd547762458cdd1b96359e2458cdd1bf6122c66e8d6708fe134c6de8dab249e20643e984991d0b150c6ff4d67891633749bc8dfc89a70164245843b09a6135421e859d006e0934425806b019a044c8aa914321d9337602680a9006a4982298ccd90a621b7c2814cd98a6a4c3c2994cd3809a00dc8614cbf8282051c0a68e849973083491d4cb3802a479a220c6930d2a016422045f388e618042f98606995b11fc7fa4c81a83a288262fd277092d316e2ea91e898b311fc23e8f06989f14f47904c4d850e14e2601c47323d91f1631a93568e5f13f475d432b861a0c3c1dd432986260c3c09a43238a863fda180c443092d0bf62219304809709ec1808c4f0e5e155417e804b19590c0e28491dc809732040c5872f0aaa0c04195832306160ca41848305005a100c038830318b231343e28c030a9e110c62d94070e3e1c8c386873b00961cfc083814101b9300e23f8cbf21d6359a181cc810e5e0bf41818c0318be057c2a291d898bf0bf4640943518bd3206626872f0aaa0bf46408cad99a631642bc8cb29903155417e830106560c8c1858329060e0c24182802d080601c466e8c590f8a320438f87230e424064386873b0f5a1f3420d84430096316c39f814101ba047c0928107032a113424c4c818aaa3164016807918b604f46404c5b8af2316a3e2c55518b21b84239802d00e2056428290390f8a14d425480410a7610743d687cf0936110c2ea937721a649ac656809d280132062bc8c80989b1cbc17e8cb918be155462c942d189932e6397855505fa336462c9377285a32e2a03c02d280d50f610b83970c0d50de20c90a7093550d60a88175285f1754a1b5423804204ba66cd42d19b1317e62f943519b11cbe397847328794fc622d84690c0d4fb69698078a7bb0064012820ea7ab0c7410853d388ae118c30353bf88be009a02ad0b100a94d8625d8536a6331a5407d83488b6f1a4c2db5315828e47d2974c141023d0bf631a82fca55b00b42218c0126090bf6a1d82fc989b15e465c42fda85a18d41808c4d01624ab42ea82ab0c0a096c1c882fca5a315543628600a55b0c0495652bba14a4e7a956c457206a50b46264109817604228d4c4852351114609d84508e6304fc398474980621d228c1c0752305003e03a800ea10f120484347a383261e8a955c47d25a14a660a0931897ff0a0c5ff4123827e048a942c65f0d35461e0189186830f0c140c3524d84f6508a903c35327e148161e393eca3df121497451cf879a4f728e2c27326c117762ee9204a2cf11d48b351b384d64a628c0c3532559458e1e692aa814b1234052512b82864602893d1630835444e23a93be98eb17548f74c7186ca4c522ebc5d722251f16016840306160c2438692850f5204e4895841c86030c0413d85d50f8a1cbc23986e10c0e155466e8cbf18b300b4a17472fa85a35522a7cc01092d0c0613d85d50c6a0c0429cc47327a90c0613d863504a20c04a16872f192e34442a78538860302ec1fe83008a9f0c2c183813d0a9d1cbe13d85d5285a00b42018047090a1cbc149926b239e31c405d921f192d3006853841a8e5f01cc18583090e221cbc04a4bff88e6094431a8037236615e48e2821303b20774231801d0b7216fc95d859e8a9f059c9609093023d14e669e854f285a355429c815918e914e6370847309022ffc0a390b3224e1c8425487cd27a614e25ffc6e108e6120401683031802316428290390a6a12a426184bb0a7647c424c87cd0e421eac03d841d04c21554303454fa2e2014ca168303240e2ffc63884730a8a1b840af85390a6a130c230846904f6140c21e854f0c0d481e0878151240e11cc2a286e10a0a14d2903d42d005a0c241828cd90baa09ec9b08381197209749038263002e1c9c03587652499511e28281530a6951160bb90d2a24f00b41858305224e4b02a21c3ed05a151061ea82bea87f1b8481c543d8baa1b84303542fa40e098c3938765285d50ee23986e10baa1812a1cc24d00d950de1c092c9025d50d60a292c32126406aa19c2ad24d5406e185830720354a161858309005a4a14960507da0fa188a89ac037226950b6016830b060a4b1c259942ca41b00b490692c6a86314f424c542f86120c140158202a85b0534893d1270e4545fe9b1917f258150ae01c90a909ba01aa856c03d215950a6975927aa49f099492750398a0a056429b424382a240e2084c24300ce0424034424380a2013c086824300d9509e1c8839d03995096136837d0552095aa11c5d528430df412d541f853a4132a0ed08f2309506e924806aa833099ca0bd39f214a4f1aa0ac04d015e4212a09c17b22a5504601c9030a81f1f34986540d90761e52a05c02504b150262219040a80f050403c46d18e3a21243685109881e4422911c13b2445501687b90a10a3e114c2f55403a74a4092a00c4d9087543ee282815321f54ffe2bb9338a7fb175412c53fb8072108a9fcc26104b118ae240927a8c4b18ac2318624a2fb0ab48be53f78d561b429fac141028637d2950c66525411b3e2f386cea7e70d7434c52a18bce1aac367469d86ba))) (q (q (ReplayFast.packedGroup 6 0x10f403685a9141126c605281dd23f6515408780af005a125c3e687210f5601e49b180d71361126ea3481dd814a07747c8882f194e3cc20eec1dd014a00b4652935f0e421f3499e849b26f2439678f8f998a86400a652cca5014a463c3e68721277a329c8598edc994f0774269c44109a532969bc81dd814a43947cc8ca503ba3b94a458f8083bb11f4417807122be07740a38ed083bb4ab42aa8037049a512c8f081d903ba167a652cf7d269e00b441793050f9a1c8403d826121d6329c652930f1d15520e2aa8712a69f20bc23e802d00e2457c09e934f1da13e667768f7f028e11f4776802d00f21c843e68f9909294396052802d29064d7c39087cd260a126c8728fd6a9070294a4194891e0a3f64a45d13326795226a419455014a5224038930522be1f3439093bd028e3b72a44c03703b609348f0c02d255a4c142aa87cd23c2084aa43c5430935520ea418d670572176c76591ed290b0c3c18890dea04700dc8115483814a3f4c016934f08fa01c4982915f0f9a04f439093bd1db94d3e8758261181b4d3c03d412782ca20c2052c127181a02923a4c4fd0e914df601d937ca9031324278547f9032486a81dd043207551f66a18d3f21614e469c8912aa8f747141c0815108d204ca052c0a51bd951e687b9470a8ef51c496a91aaa8eb28843d79473a08651c627e84b30286147a052c127181a02929bec28b26f9303601a9414814b049c0528443181951ae0bc9453a2a604340364c0d9bc60164245843d015e043c870859d00da094ca3540a5814a372a5e5c48b08791f1e3508348877b17243e34255877a09541db40a5a8e237ec0528c2b28a6104c321864b0c9a309c60684c90b0e12cc2b08bcaa8a70294093810f1bf602bc036825323fa514aa38c1270a8a043c057815f039e07541fd810f015e01b4122946aa8df09148a9931928db1a3c279546b985e30ac85854539b7a514c6fe40a5a8d2049a032c0a522ae04340325469815e01340878064a8cf1b1429953918b824e42a32c5c309061e22816c5c309061e32258c4b1095640b23f5c47f1f251f0e3e187eaa8c7150c7ca4f998a863e62a30c53d1e4950a623f9301280f43fc74a539988ba44128c7d33d1ffd45363d687cf2679449e03a9460a247170c2f650e78aaa432601d8275219135162e091049993155420b4c9f8a9245342c747b19022202441541ff900e20dc34d412783fe351464f8c1f1a8e335c0938cb72082501c3d84127806a02a43268347024d327e6a281ff2246338464f8d670c9a0d1c873918f089e11fc8938cc8a31f125c3e687ab2082330a873c0350152049e026827503b6463c044845708b2439c01381270199327e01a8441193e349c23e8279265e50a46af5123985e35126b3c48d0d221a4c15c93989a8b359c7c28d6703fe3514a3192bd22463d4489385c31fd1518e6b38deca83b0eac10a5049806e41226a2cd671bde00d40548d45009a5072a30c4fd25f5514e2e19126a36320642f85123a362448c02680a9006a044c08582b528a5517e126911ea247448c2319104a8a70ac41a4827528a551760638026a24f00cc2b08265224d06961f685430349516e18683110429516623e8f7ca8af14fc7c55453a18a02226b3c1ff1ace02a4a29848d0c6e2822a2ac47f08fa3f62a29c0350152013466e8875218551460269140a89b1624a254d679ace37ea868d0410f5a1f3c17e4d6783fe359c23e83010f9a1eac820944d1b790f761ee90d0a89f1e143b48238a89b359c126803703fe076c23e83010f9a1eac018841b0aaa09cc109544b8c6e16e26b3cd671bc550d63d687cf0601477613990ea9b6700c420d4d67809a10346b380a9006a430c4224d679b6630c46b38dcc9b67134c0ff91dd1b66410495a944ea53f4104019856104ca1eb494f9126a3bb50d46b344d3881a334c2694441891611020ffc1ff0d1e192c3218343068e1a4c20991dd183e351c66b80a9223e093465b85870ac216d4a0387b1230e34ec23a916102ae18dc0c291d0a80f206492792bd1a95477634a8693009a10fc32586430826110c60d8d2719a202a488f824d0b0e32c42b0826504f227b21b7d24f1ea107fe8ee804d289602a401a911f00ce08bc1b78245049a501c6a281fea80f512c88f91dd049a00d4026944d0f622064a038cd5218632d422f924f22460ae46a441ff83fe3372a25d1dd1bd9465e09d9196a3db123415c90ed009a05fc0be91530702097c00b81df23d950b627e942ca3bb512c8ee544f9b961ec440c8dfd249e36f2a26d407289630746a2804d015200d488f90c522c2093465a92690966058469b544b8886195c3248413009a50d460b8d23015200d488f90c3049a32bc2c394498ac221eaa1ac04d081a430c01a8c2aa85b04fc28f5407a3ba0134a0380a9006a507688f8cdd00ce08bc122824d04a607fe22b8463091a022413080a9009a042c9248fe71ea23e140ff81d72286097c1ee809e83ff07fc7f4509583be4252a03d1dd1bd9500600b90dea61f013424682b90bb6403412c817d02fe005c0ef915323db47b4035523b83b648ea980c07509fa4e7c93bd2fb0f9508661208218a4c34e7c00787caa3bb477493080a9006a337422b808904c21234231911f04a60934122822f009a019c221810b24923df42218fd3009a110c7ea9143013e0f7412f81d724ee) (ReplayFast.packedGroup 6 0x48be25484a69d0748bc8bd424b9cfe092c8b8802d22fa45ec2aa841b23ea1ea439594911e2220f40a084871e163a0c91d948b21a55246016917b0aaa106c3d687cf2619522e0b291318526025a125c26122e245ec41e85551c3e092c8fa4e7f9cfe44c4a4582691ea1522e0a39490a26309a471790b30e421f3499e948a9cff09a413091711dae385441e94911db204e40a08e7f0a0a434c1c08165026a008412b829322615246016948f80f21c84a0742fb8c660ab417d548da14a4b92a45ce2f1c6e4c149dbd2b51c59381e0ac93b689370c3424d424b83b6509461b8c3902720504703923b070214141538135002a031c1258348a1eb0ab487a5315828e01fa917c5552629015e02b922ea91320bc8b88edaa8ff44cc986547d8a8a13220e6c15103995156187831104bd512e36283b4a6930d749a4508fa30a423c8c3508b8efa422a9ebc5c3039d4f363659122a77f0ab413682f8a77709b48ac51b1a3621c9a9c2c5870b754d6ea3f8726a69f007400b8066a637410c291531980a610fa962c6510dc549de1cb825ca2f7091c8bd52378d8a44f28f6c53d28e946b60a08e0ea2eb49dc99e513f88fe39d289ec54524c544c6240930d2502025a28ec4530a3943060168111105e3daa840c48118bd35261818136994f4b1424b4aad8a5e20ce2619080903b052c3f8c6cb227d144e344868b0c1d134e28281590a690dbe12f87f122790b3612690ca822311fc62f4065809a02bc032410383b6122c02c8bcb0b3a10ec26a8110814b040c0528f8483bb1a841b841cf829a1b2c860419f874e0742052c103014a104c026819f015e043c0e7848b0876215ca34806d09aa05ec0ba8fe704ce4de4269858d1a9231ac2b085c3028220ca0e7c19f021e02bc0268103014a0774811941500da0054117824504a647ec40e947d04ce043c057804d005a01c4870809f05262ab40e7807f0e4e20641b741cf8b86100c09c81cf039a15141f382cd0eee4284289924f1e9d2ab6230802d1eaa1584556807f0e461eb420e918709523f8c2a2815f22e92ab609c814102623afa269c253048a043c653419f833e040c052802d26f207749af872710320dbc269819f833e040c786448387da069a0cfc0a5005a07749af87271032040c0cf945106de029408181dd033e2ab4a288101005a4d7c391873b0e4e2064133804d006e09347f48fc32436120c0a385550526490c0ed93bf21d92ab6016935f0e4e2064026904928a20dba0cfc0a5005a07749af87250ebe040c5568147020205940cf83ed1fd52ab6052802d03ba4d7c3938819009a040c8248aad06df0dbc7f44aad809a41240b280a5005a07749af871f20321c9c40c81031a8634fc7a885db23da3aec8cb845323cd163665a8cb722a5120e016935f0e4e208c3bc881904ce170c241924f0c264bd49e182d10c220b3c902858d27ae08e23d9c505026d07760818fe682234ec418e83fb02221a848d64103820601340ee848b088210ec26a8aad015e043c87087b300d92ab60528103155a3bac7c9904b88fe42cc693c7210f9a3476a3184989a3315849ad4aada6f207760ee844302063df2248c26926310a5e33c8586820702940ee8443020600b40269469015e043c036822f052e122c220843b10ae4a9c26a817b0526413424882670aaf412c9af4491998a454a14bc22f021e02bc026802d052e099c9af87270e4220643bc87cd059e0a4c051809f08f612340bd8179093214ec129946f1a52493c6574297845e02bc0268f4b1a46349c826824504a60a4c9c241a588fe48da081c0a5005a12449af87271032040c0d29379052e3c7c9278eda852f4de4016935f0e4e206414b844f08fe479c7b14297805a4d7c39087cd0e4e206424c8543052e493c7b24297a6f2400a0d2c4d3020707742218f0302060294016849126be1c843e68727103207742218f490ac24d748fc84988207029424881dd08863c0c0f1802d26be1c843e687250ebe1c9c3bc88190e3e099c22180710806347468c81a50fd23f5424c939f0b864bd497d921b0cca10542ab8102834b01348248101091a06947eb41038b864d7c393881925ea1aa4391873b0ef2099c0a387c301be0674082810305a20b5414d8297289d1f0e06180c10f8506961f681a522620b42248c0a503ba110c2488263155a134c7b04aad84c609840268f051a46349c7a58037209209340ed820f0226042c10991432762415c12b81470b420e5455682c3151512462488fff08fe4c6a9a5c79506ed4c6e052802d00f61c843e6849926964002875c315263512460ee8443014a00b4248826104c64de48758f4a892301ec39387250e421de43af87cd26f21234782934f09224eec1f68fdaa7773c14168829321da05949e6534f8932150c7ed5319a7763caa987c14722bd498e0af8532a3f3150c7eb518f8a863f42652c2631e9526c62ef825889370d841a441dd809a0774057810f194a126c24584410876215c03684d50f6705ec66f9152893726c465281dd014a516424d87b304d23cc23d9c10f015e01b4129824508261ecc0bd817919be329ea37915326321514321864d0d1e52023d9c02d1e6241043d987ad0e521f3c03f8493027247e2652c1dd021e02bc02680a5005a26c4133935f0e4e1c843bc87cd092e11ec051829324c60b3a4d8c1dd021e02bc02689b10916)) (q (ReplayFast.packedGroup 6 0x55c4e88cf493af110c94f49d180c20b0405289cd84f2195a45ec47d25d9213625989e68fa3022422e913a82af0184160815704f2013432bc33b06720c44187825704ba176c15f420386220c3c96d406199be537464d94e900c1055e205803d21850186628848102ae1f440b3813d00c2080c1308311061e3a0c32b8053109a095ca5a82931952025c80e92c0909b0984188830f005601e438f913104ad195e6918269195d080e24081570fa201841308047243e3194001802b0e623a0c6549097197501860ab87d1027a01f424081670e3e1cac04980010082002c93387210f9a1c8c3d692cf0eca0ce419e81150302213401c884d040601844e782e713ad080e32b8649109a00dc2c3830d040627444ea88bd1399080e32b8649109a00dc2c3830d04062c2c5828b01117b07cc6604203909a017c01b82ed05d2292445e8cc11aca4d9c1018cff256a338a101c56124d2036410148bd833a2c7a426c3110626213445e82ed118e009a45ec8672185213645e90c28fa3055c3e88c65109a011c67a87b318621c8484b87cd18b931962218b3498bb120463247b38902539409c807d0e3e1c8439587cd0f66024a426c7d1008e055c2408311061e098462e8c7b29ca3a0c09c8cc504ae00ac149884d00f1317613082691d063174a728159298232ea3d9c1650f664e7c6ab4c3198f64a5ca6f8c5c8fa31f440ab8c310f6642cc8528481296631fa3d9c30f06261eca618c339067a06223e8cd1b1aca014ca5a815709021f44a608cec8fa31f442b0919d006e33023e8c33906220cf418783130fa2062409b846904da09723e8d20d18e51d3e0a58281a57601e20abc6570c921d3c6158157186202dc01a919d05021f440208047296a430c6918caf0b0e512467147d1806a467468d84810e56024c0b2828118ee31ec3e887cd0f563174a04925718c10a061408e8298ef0c3c189813708b64952618c15718561d3c24087cb18625394632d39f18e530c6a78815518e51f4601a919d016e31cc63292ab231a31820abcc2b0e9e055c63b447588ea49523a7c48129da1d3c6188c23027e13f4a7387ef0fe230d23a7c1670902357406094f326ca1d3c3e854f382ce53cc39592671a2600d48ce54f38f5202dc01a919d1a260a148288e8319da502465d54f189024e7aa77c72b0f964e7a6aecd5d090203043988047006a467469154ed98560c44187830d22ce058414283b305c2095aa75c7cb26cd53a6a708cdea9cf1cac80c9004a9cb0ce419e830f0626538e0c4812ea9c30c44187827125b1537e1358e83848e3a0aa6ec0b119bd46761888313081a46720abc15729ad536e02694b4864b0c941bb54d981821cc2a6bc50506510cae0b086e105220caa3e2c287049215e43e283af0421300e2ba8c02a9ab04f4757535b84d24d6c94b5261827e4982003c007001a4beaa69c54709e953469da852ea99f1a0432c54cd82923752a65d1270f954c862ba93208497110c1255487a90e37e2a64c4610a6d1d9e3b38202a98f12a49a954a5a94a1c8a3e8c7d1273d53166d492951b610aae23982aaa9870ec45bb54c18a7e4dc2913c46f244d485e0b29216851311dc14454bf89fa04fc3f854bd8d964862a5dc26d24d54e262828159271147c68f89488a62b00a498a54b980725052a5bc813243552d62058039218552ce2a18498a96300e49248066a95f23b40f988f6a95b1c843e694ab893252a62a18fbaa94f00a40178db4a29b205490d5041a29a4102741c0371d0552963d6841ca94314fc6d5548f88fe37f2a46ce851b5507360ba81cc8be700b439087ab00f2106c20c81390be5522e83683b4813b118404e8136a5d3523495544d381824ba2155c6e109a502c615580b129154ed636c93b4a70b1a3c34986430c964e12a45c04d2066028c2319394864714fc191547f8a823f7a9cac26d04b147d6969807aa2ff0aa49ca500582ce40149b24e8983ae1c322f9c555095217ca59ace89294245c4a478b35107a42047ef4b35907a3f7ca3f91b70902098401685d5166a155420d91f50f5204e465f872b285e522c9354b35907a3b6413082510c6a180462d85bf0d421e0c8bf91f503ee07c459a54a1a91e20f473552b388fa4acaa47d4831d114cee73a92b51cb145fe09c92cd197d3a26a50824b1d1242047f34e8984963f9ca509171049620f4744947f1e2d3a26a509171005a523ca50848104c2092c09c814702823a248bf94a50f5145fe2828261294e1c7c3e5933b0a764b348bf54a789020984a52c72b0a0a434ca45938987024e22a51c381026d52861258e72a92f18d4a4b549f84e21812a4ec4690a6d45a62aa9168a10300b4840549b83be097aa4cc53d1dc1525e2aa8c5aa92b150c7fd5493a51e141c84451318e5644c2a48c5110f19522637084730c0d520e31a85d51899472631a91c8a06b1b842f95027a11a1c4e41493548497092c81387130496409ca44424ba06a092ca41917aa2f30fcc8b250c18d261a3c2de5035a1821c4e4178f51049600b403d87210f9a1c4c2aa825104da521c81a863322b24efc2db801d002e0c440ef83f3283543061259171005a20bc70a90811dad40d612590c09d070c34188820e8497092c02680b104c245c481a82ab08c6027c935825904b6005c1be818501e245e273fc16524cd0bde15483f305ed092e73f8e830495) (ReplayFast.packedGroup 6 0x547e0a48da2aa3b11642338606aa370d9419f810f07fd482e0a692c724160392a8cc1c907fd0de61e58378aa2f213c41d8698a73b117c9ce551590761a724dfc9bf0cc2271a04fc04d013d544ea7a884927ed2b6656c870115bd544632f866b15bd543e54f8a9715422a5454e8a7b0cce1bd4a7a883727e5473e330866715f5215642a91cea0eb41d411cc35d043a08e29f5c35d18f54d26161934895ab21549f54a9395262b5456f8aef15f62abc54e84150bce0b0c7ba4a938d2e0d7441f88390eda203c11c821d15522a9455892a115255326010825e97db115ca644bdf97be145c28c8be297bf2f7c28d8bec944b018c2dd47d180761f42508c1391422289259fcb3f0a362d1aa86c3d7030908a61ea8229093506060d78180aa172bdc37a8af883b307641095349843a4d22a4ec45d293954262bc85be83030f5c0c054e38d220f6424d4bf78df61c045fb422b87aa1a4c115849a8303538c0c04beb97ea2fcc37b8beaaa0f009412f4a118a3614645085505944a270428a89be944b272450c8517144941ee1ae907a95332a6454f8515152d540e3c990628ee31e4c3b85501815249baa7fc10f00d953c622b8626a96f449ca5b52f3821e014c97948178b86205a9e4c5ad09e94bae97592b2a2af12040b380930e561f2ca784c9b806a02a404440f3891a01348ab806700d2326c07993c89d133a2412f54fd855a44da3e8c2750fa1539e2b094e6a9f712cc978422384460afa81ec683042d0816246903c83fb175412d4005840a00140fe464f8c8a193c2c354f981e20612315c48119f618aaa7bd26725024aca422c0a9108953ae97d94eaa9eb1e4463f40ab815631f2a79c47d298153b60b294a2a29b45349b351f7821e47daa74c56126b5457e240807122bd13ce26b84f2a9cf09a46b852d5a2de4b54a3854e584be53760108136a9af49248a886a125f952d60368069201b014492445d988ba176215ec2bd2019529628485070af5128625184a1026941860b291aa98f70874161906097fb0f5c0db818897930f2c8314bc598f62f145fe8bc8a90b014c01c91af00d213742d29318a85f00e482ac05300d531ee3729054908b31ec42240578482015a17bc26d05ed42561599094a5bb09eca174c4f8a7e313a42ec48710b931fe1e68c7ea4df536c96e52438bb649ba648c06119211d360a1874ca22300bc8885173805e45ca35ec015248511ae35e846aa82302eca08546588fa53bc8085449805a487a97cc40528c91cc60a2848702ce003c38f928d0002000c39852efa5de1c9c254881925f150ce24094c0a17f01348fe80af217d50762219080a7c300b462253d780a609342bf90cf23334464854845723314ea6029902299f71f3467d87ca980715ac601536584fa181a056c0ad014917662ec91a0a20b0a4c88252f58f9a14349b352ed90324f82851d21b21464042973c1390a494b6e2e192f48ae715cc8de52d9897a108a95dc26927ad497e243925ea4df09b4a19520f8072019a652c267194944e61399138a39712cc0a692eea3770c341b190b0a08f05348239184a33b0e3c12e518da83a084a8a7c61f07c61bba899c015003601a2898c01d002e01a2896c4b3137d44768e593bca1bb098c1338f5aa187158484750a59aca3eda82acbc520aa2ff637e8bfca0ab1bd45e34bfd8e062ff26e8cdd1008e35ea6b8c02d294a01fa6b2c26904ce3ca26b0c02d237610726aecfb71b8609946da4d2984f242b2691c5550c01340e148932e99f71d2c395900499db1cac81b4ce380a610f42d28068998f00b4201807109fa1e2438f8482903b099c9e387270e4a2064821919b08a62072662c16724cd33060588b34997703a49b6934c995f0c6c94882388f631a2c2a487b081e703c407980a0994317442a94c9b81460f840504c7f8d620dda241c14500f103de2a08482819b129407b80cc97970184673428380b22f2a090c74b0241084614182490af2084263ec15b241d31ee1888313081a4ea262bc15329ad31162218c0c89db043c2764c3381620292615c15b20a91ece149948486530afca2a4157960a3592030c06105822c140ab80a50652536c67d4329985601841608b0502ae0294188830d04ce1ecca6d8ca9006e0ca43938819049a08542aa921b098233fa194c1570f6601841608b05014a536c6548cd308ca321c615826700fa4b9c09c832918c11ece0ab84c1185601841608b0502ae0294a6d8c87277a1c843e68cff08fe52cc68144c186220c3c937415782ae0184188830f188a0a4c2608c05053a437c61944c198a231141498b0500c20c44187829d18ae099c86f94551942170422e8469098201ec97380010f6631f2260c48100e20c4c393872110321f342f585ed273e12643628d610a7614d42978139098233fc8af85611a52212c6634c5786220c3c86f8d7098ab1f343e587210e56421a622cc9b18ae31fc03082c10cae09846158c7b09324d9c23e8c55256a311263fd1331855315e03082c10cae09846158c7b0a86315a63dc48118f6421c04b87270e421de43e682d1032e126263dc72d0e661cac39087790f9601f4168819b093130ae0ab8c2a98ef01348064c73a1ba510a62ed11d034530c631085bc963f11bc2bb85fe961709845804b0584f62c06188830f25b129261468579229d2746896825e840711f48af41578406)))) (q (q (q (ReplayFast.packedGroup 6 0x5244e146cf8292362a045c22707420e8c0e489db044e08942da839f07420e2c6f9808513fa022a28ac227044a1b3c1cf83a11bf608ae01a8084844f0d940e2806300be01741d0839f0d9e16d411290a9045614541138dad1bea37642598149152d14561b2805f00c614541158365038a017402f90a900c608942da86cf07420e2c1d183e702020c541138dad1bea3764259803102922b6c07289d50e7614ec3ae81a6844f0e7c1d0808d08ba11641c590cb04b6097419080210c86089a31fc4b3152d08ae1b2805f00c608ac28ac67721960c82115c365038a42a403185b50d9e0e7c1d0838b074616ec2df822b05ea41c44f589c113da18fc5ef85150bce07c44f3865f26922d1a4f3cbf10a2e2f9a31fc63f142e279c5f58be117762fd4333951293cf19744f38b4316722fdc34b93e327ed279e32e835d0d3620e440789e7172e2e345fb93f6942f2f8c5f98b49173619844f3463f8bce18fc5ed8b4b173a2f9c16184151ee118fe32f863f228a2cec5a68697142753d441b463f8cbe07c41ae93490d362e545c884150c7d27b64f695110bce2ba457d8aff151e1bec0f88a9293db2a1c5778af1155219744f3c21d058641da4e0c39f07420e2c1d18a8320e2543c4f389c116c62dbc20a8fae9383197c4e086970d360d748a286f5166127ae0e28546938320e4407865f13822dc45a98b730dea4fda4e0c8370f22197c4e08b6516b62e2420a916302763bd24e0c839101e20dc3c889eb0dea1b1c1ff8b5d07ae0de44e049eba7ee4aa43528b5c93cf2df45b68b5516f62cac5bf83258cce146c355835d0dea4f92112c5b50d9e0e7c1d0838b07460d945cc8325038a089403190a90b7e0bd44f349e9829a051c77a49e7a0e2543c0a68077028e3bd4210cc33017908962108b99064a1b3c080831500c642a402f82252682432c01489e904c6279c7ba49e98052279c79f422586ca017c0318101062a099c1348225219600a479489e78966482a4f0c02924150896186822488432e6419285b50d9e018c02f80770b7e0bd454290cb167d08961f982f504490c961d183a1073e10844ec8325039214ec36783e7020242a4014814d1392270c99b80790bce1c948948ef893b327cc4dc851b13cd1f661eb83d5013d182613490c288430c940e48b990b6a0e7c1d0838b07460d94304842113864b241338269028e3ba48bd8ed888430d941d1838b073e2e6419286090b6a1b3c3ec8a0b142e28bc20a85e708411f6632f836507460e2c1cf8b99064a182403b85b50d9e1f6413382690bce27fc50c8a2d13b218fc178869b06ba27824ecc9d321563dc23ecc32503920e2c1cf85b50d9e0e8421092c9266d18260e489f113ca27b44f989e70cbe10545b586f513ea27bc270907113d20bc424e89dd09720d743ec93aa864b2e641cf83a107160e8c1928a8313e227b44f989eb0e0218245fe432587420e8c4ed832493ab2b8455f8adf15b24a84304d3e30c11274e59f8f2e864b16d4367839f071627542108269064a109c86e917b1e750c961c585b513aa0c945cc83a10746005409790a91d4627644e98fb488433ec4213842113fb005c9c9432593aa2e642da86cf07160e8c1b281af07ae0c948548fb0864b09a419285e7145e2864516865f0c7e4a141ae83ff05e2278231fc83f1072200c3ec85690c7e12e2192ca1f144e284c4fe8325145127565cc85b50d9e0e841c583a3266a4cdc4ff89d5035e4b242f38a27142627f4192c7010cba1aac9fb884f109220ec3c8832526654b262da86cf028e3c5a4eac39f07420e2c4ea85e7261204cc097846925914c2603b931093ab289c4fe89d50e021974355837926124fda988d3f51d8943767d882671ee12e6633b8365064200dc5cc806321952e6633b839f16f30d94a82832096d727cc4f88bfd0cca213c41d8696968f2e6428b8b94968315847c34a99814a3dd2542cf8d04d2432c7974a8395322a0c9888b789507146c28c8b6a8a2b2d0454285190a2a2a0a5a0cb41168e145c5474b3fa1ba37d41328dba950b2cfc54253118a2e2dc25fec9f313c627c432e93f6942311940134225844a16fa4ffca191452105450649c196261bd458845b5873e27040e484eb07160e8c1d084e7293a16d44ff85ba8b6b0d9412885b4844f0f5411349ff8456096a4fdc3d717fa02c41ff45b58b6a0ffa4e5c035265d16d61ea825a844b08942da49c187420e8c2998c7107420e8c1c5823f0a6a1ba622e9138847f11a489c41d9847e0762367c39f07420e8c9f886cf206a11cc27385348d9f0e841cf89b50dd21b3a4dac03521691ba61b283a307160e841cf89fb27e204cc1eb849b0c8631d419046cfaa360c341d1838b07420e7c4fd94e314225434a9189ff136a27244dd89c31372272c4e086ab0796199437b86cf26221ba24ffc3a3073e27ec186838b074228441d1839f0c020bd41b289feaa470c341d1839f13f60e2c1d08a112a364f4c30083650c6a0ffc1eb83d52a4232fca828c7113b637caa90c0bd00ba029aa8dc3a3073e0c341c583a113f628442a35505849a35be009902294234fc40e481c5035e0fd4086813314031a3c63c8d6f13a627624ffc3ff07aa49324fdc3a3073e546c300838b05c607f24edca112a09274e4e989db022e270438089c893b7280438089fa93a7274c38089da93b3271c4ff811713b1) (ReplayFast.packedGroup 6 0x1dec3e9885d05a21bfc9b349fba5c602823d2c35f0cba4f921f8c3d9228d066e0cd85190f4a0fc207ac3e101e927b6334831a93d703b408349e78cee0d9c19040fd81fa4c7a4f1c47f28612776128939693b32764028804f28a527660338069048a043242dc48108fe361a427c5c3090e1f22188d1710621195e1888cdf07fa055c2f0884e8c9306fc5e3431180c234fa187c1b7014106a618783110352098432b863686232c2c0d4430fa9c2055c42d81a904c20c3c4ec8061196a09a460e430f83520984329864906220c3c186825705c60b941da91670dc527661fe83b290b706a41308e82909f09b41d9c6530c920c3c18683b50766057c37141a993b2216c0d48c1d04de216c4ec81a9183a02dc01a8311061e4e4c04441a993b2216c0d494df196906a60d4885b02ae170c188830f061a00ac136825705c6213a4edc50d25f12766030917110b506a60d48d68939b1bd44a949c9843e32ba4e3c29d090e467a4e1c5f90dea25424dbc007249d216e0d489b6800f11fc2e188130fda144c40d877b0e560a7442e903705a24f0c1e3800727b21abc42d49c188fe170c289872b053a217481b82d127861a941e393d910b526fe0238cec936f055c42ac5e10c6d213ea2590c68fb3011c242829d233d1a7644186978dfa21fa32bc4c10cad194661994db19cd06a60d48037049a0c441868273041d06a631786330ca200d44e68c33009a4744a6d80a91796431403381a922c1194631992b506220c3c86f84c10526194434b8c35182e301423e8047204a4a7439584430f96304424c90970a7a308a34bd0911a361c7c395902518a1194666a8c1d1a1632d488e8c46879f1c9c04588190952519c2f843bf87ca03ec807865109ad08fe1e780e90f09083629e85411de5060622e85df234104bea06869a80bb043c02e408b805a426420e405f82823a7a02ec36500be022c10689c300ba0e7c1d0838b07460c341df823f22660604097869707e62804a5a469787fe0f5488143bf86ca0efc02f449b881e102c22c853509910efe1c5839f0935081e10682070d020c3465c938f1422082a11fc0b10fb20ffa105c6c32211017e1b2906d01150176045820b077e0d941c5808b20da08fc1b283a1073e0724045906d041a017c02e86cf071604d4899849b9092440a1dfc38b07420d94045906d09ce0e8ca4e9138864b18d42c3405fa65e151a02ec05f064a0e8402e8365039221244e3432587420d940e4805f0d622a2c1d183a103920d9402f86b115ee0e8c1d0805d0392139c1b283d507fe1ac41c58325054e538a192c6972a164fcc563883915f20f34a81405f8742017c53e83a307422ac41c58aa50d560174557865d03920d944ea88370f220c9416083ff077e0dda192c3a100ba2abc1d18ab10cba41dc1d183a11562086c10f94e315562acc34986f509360fcc7ca405f864a139c02e839f07420e2c1d1836500bd1a5e8e7865d15c1017e02f89b7139226fc4e388551375017e0e4869d07fe0efc1ec805f05862a345478a811522270434b405f909e3e544e08afb15922a34832821d0f2e1dd415082a3011e182c05e863700be42d24e0c9c1151e1bd454849c193822b2c5708aff239e284c4ea49c18cba1bd4566885593aa5034832484f95ea2a2ca8582c31f291a7617a8af515ee2a2c4e089d5106e1e448328ac6864b01741cf83a107160e8c1b28325137245dc0e48a7b152a2a7c54e83ff07b22a8437a94f50d3921261ea82e107fd1ac61ea82e307fd0c96273805d073e0e2c1d18365064a2e0c5978b8716e22d6c4f9866103920bd41ff907107ae2e2458886b113b50c9602e839f13b20c945c0884909c22dd2424c05d073e0d941c58b590d56072442783d710920ffa427cb0f06f21e543f1935490930bd44f8432593b207241cf838b06ca0c945ab8b2710922d7483882f513c5212637a86a5109d0c964ec839f06ca1aac1928b2d13ba2cc437a92a910aa21224eec1c920e20bd44ee43258d56199c19289db86f21e5441d89d586ba1a6a192c39f06ca275419289da93ab07241cf836507b227541ff8b0d05ea273a4edc1c9170a2c4c1eb83ff05ea27d2427c84f25512766273805d073e0e2c5948b6f16a60d7435589db16e61bd44ec89e70286458a4f3d5150f29276e273838b073e2d4c183805d16de1a1c1b294e309c2275410d8b69160e0f2c1bc80ef0e1d2766273838b073e2d4c02e8b6f0cba4fdc427d515109d27560e489fa9387082c04549c18cc219745f24697a9ea20dc32e86968ebb0f241bb469d906e1a72374d51727ed08a678094d51bc10176045839f07420e2c1b2906d041a0174374808c80bb0d94087808b20da082c27484eb045201743ae83a1074614cc4e0906d0af215fc6eb8fb71f763dcc7d7881d1ded2706045836520da082c087822900ba1d742bc84208ebb1a3c1f982e10936168c82b475593d253346d146cf997e1b3c6cb813b1b5108a6106820b0d1e0e7c1c580690452440a31ecd91028637522dacdff04ce400228ac0ef02de1d5c3aa87e30f26133431e837881170e7c04585150d062de20ecc03703b114560458c7100c6017c865422782923a02112cdf51baa15846dd408b87420e7c113822b0b6a08946f9822707420e7c1d189d90116089c1d0839f045642a428a822507461d744ff951f13911d762f386cb1b62)) (q (ReplayFast.packedGroup 6 0x20ac0e5818b060e223c0418a3914ea2adc42a80e906a22a9c083873f101e4a8c571408394be107c523811705ea0f641cf838d074a0e9c35f882b0dde04cc0e5818b111e29ac51787990ea6187421c8083029e296c531461d8c3a4852531c0830bf6366a52fc39f074e107c41581cb148e03a408b818b01aa2eb43558a8a94b71b2c6cf4a4785ea0f641cf86bf1056072c4478b17148d1bbe0e582f507b2223c52d86ef0c8a1a8c24d818b14be2964460889514c3045c5b14a5f910a229c52ec0d91159296e22c845f2291296606d80d7111920ae13c82f50d7e02f4415861f18ed1afe90a81b307b20bd41ff8335074a0e3435f900e946f10e451b8da294af2274529c0d51169293e3368a4583e632ba51bc13b1b211afe30f86bf146d107e1ec82f5083e06cc1ff8333148a187c04c82be948b107c0d983d905ea0ffc19a83a5071a403c35f9215146f061409a87418042437a20fc3a5071a0e7c20f8a370e822b245d2485585ea187c415c27b0c6d203e3458a5c8e8328dc1d383a5071a0e7c522874101d22c5406a8a728e830db42d985ad05ea41c40e5818b07b2293c5998ab5174e2e7c5d0835b0a321994083873f0e82201c407882b0c161bbc35188550da5293e5298a4f0cda19a45de4a5381aa2a02527c351043e32bc0f980d5158529162d38b55174528de20f82f507b2223c1c68a63146e169c5304a37871a0bd41ec888f073e291420f8a63074a295c51b84db16b2293a51bca3714b2294a527c4db0b5a16cc52d8a5f149e10b49b5882909a1296606d8a58883f0f6417a888f083e403a52ec221047d223e0e2902e883f0e341cf841f06a60d7c529441f874e0e941c682f507b20e7c52e81cb07fe0da49518a65154a293c529888f0d7e061c0f181f314be036c2fb864f14b218dc20f861c954b2a9406a8b14954b063407480d5174e197408387472699299655a8a37158a29cc540821f0cc60c14343869b030e20dc0f9823f15862a942fb939a94bb1a8c1d383a5071a0e7c52e8a65146e29cc0ca86a3074e0e941c6839f16b629745328ab5159628dc331870101d21a648c9884094cb2b045298a650cc61c0428c93e4958303545d387a58e0214643d24a5d874a0e341cf8b9f1582035452e4ac981aa2b225b1c0e91515292e06a8a4a96bb03a49b64b1781aa2c5a5adcb1514e603545224b5981de296a5abc033194d2d5606a8ac496a7120467d8498969b0f0c10e835524512c46365853d16212d2e0388d251a4208bc1268f4b194a44440758045020e1cfc3c2829923be025a5a4d09528352d1e104905896871a54a364b3b8a7a4bb48d24b3995c20812598c2630ac2022a597c02d26bd2cb614691f0965712048fa4b11a6b22c3a298ca2726e910e62cb814702823a1c014813900be10e42a28c6f18d614c484b8ea1021e3a6c75e8b11014a099c393871f0e46383c40c872b0f5a2ca47488037049a412482a801d00823ab481b90251d7e0a4c2ed827304b12c9e0e3806a96233a6c9af8ebc80bf017c21cc147028245c4743405f828e0504743843900be2c440148ecb021e4d7c393881904ce4f845938eb09653158493485f1095248da593d2b500a64124766924f1d292c462cb814116212c4e96993bc9623425c7524b0fa5a64d7a573d4ff02f305e4a094439827205040a38e870b2e10e43708ae7212e09ec2398b0b1d522c3c9b387cd0e424ef48db8e8c961f318c2f0815708e614ec29a91d927e12c2e317929a95cf051c0a08e870b2e04e421c90971d2d10e62f0815708e61b842a28ae70a6a110c23084650872319c575443988e61b8429a8461087210f2084c2f702112c1e13d93fc8a6311cc37085310a6a10442308aea8a63336429884bb27692bfe13990e895fb1754577c27b0a7110e634a869308712bae13d85d5207e2b84a444ae9a6be407481b459782820534761443d88e61b848ec8cd90a6a165c2308ca1003a10f2573c5e102ae1b84239854524c614d4254930704c24fc463c8e9f23ae098c74a45038c624a6a25fc503097e446c9584ae18a0211846014adfa33a0232559c3d504bd1f3e3e78e1c9563119c22c8291153b2a4c30247cf95662a742058e1915623854019841b0f5a1f3c20682fd1c352b6e54982912a392ace54e840b1c322ac470a8033081a386c61c8c370aaa15847118e1d08fa2a4ca8e829104c2317c6ba4ab195662ac256cc467004a2b361ca825c9563009400c8ab1049a0c7c10a4ab18822103c61c8c3715612afe549828d2a392ace208840f187230dc2be8ab1944e1962550c4c90afa40f254fc5f912992a762058e19081a386c2218e1c952b119c22c91c295271b5c36e91089523077c15893fc951f424c8954a8d844218348464a8b879642740b787598eb21e62543c15125b91fbe25984030a3e1fbc3f987890f5a17048e09186950b43dc3c692930a412a0ea1a8a2093b3094417dc26f05f5206e3198251017645b44ec481384ce486c409881b0e561ca481b800126bd29ee057926e945f1aac1bc4a29a25e1262090c1210e5907a60f480e29433099c50c8f1c944f177c1c19138943f30e42208c8c943346dc1318eda942f285c57e86ff15cd285e37e870715d515ce805857326a5284e149827d27f9284620d855504fa46fa500d281060127fe23b89fd84fa326a3f6c29d1026206c40c80070fda) (ReplayFast.packedGroup 6 0x29416382c9204a23c473d828b14874a7c71c4a3f80be018400c840d1a06474c9088a3f15b61554521815b0152397a521c47d088600c42a74a3f948634ca420c05f00c2102c00c840d108228fc6818ab11a66341c521c8bd1ac528fe02f8a3f1c4e02a443e4a3f80be102c77e840d1e1211f4067846708be0c043e5872b23124044793484192be102c067887d0d3e02a472a86d502c205547da8eab0e2f14fc5a946d588b200649d1469f819e0b0422c8019081a110c0528e5f2746056e240816102aa3f4475b80eb99f64e7a067c05f0816103478484431df9017e51f80b5148a017c51f840d01d6033c0578d8881d702d46f884431bd1033e206805f148e37a402380cf1c0a03ac240846508b2117c24b929d0f960a4c3da90f3086a1624837939c81d7017c0758a3e820f441481240cf890e033c7ca805f148a28fc0ad90110e561f2c18080eb816a37c2067c05f147e02e46ff405f947e02ec7f5810f148a290c02f915f019e110c06b8892819f110c242802d194d017e0878a4b1486103451f8f95148a006400f8f4d04c64ef439387230eca1eb4526810f00d608bc02f8139038206ac0df80cf01d613d42d88107082a001434cc0d91131041e44a88c10f46250a075c40b081e057c26440cf84c6119c22c840d0d3e13d4254867f0cf649a47ed85ff0c5e4e0c7ee405f881a290c00c801f1f922914087806b090234cc697802d0316119401180cf2212196c34f80eb00be090c0b9915281d7221445a835f0d32210438b810701d203ac90e40cf881a290c7e48f95148a12047a68019003e043c0358253277a1c8c3d6873b0e3e1cac393877904c6062c2058401081e19141908a5f110a229c06c8351019e49a404588ad16961b542644a5f88ce116422f910f00bd29362068fc91f2a29145218f4d04c64202521ca3f081a290c0578e5e948728fc0578a431f2a2934522802d1cd238e452dc47d088629561318c5e949b28fc52680af1cd1293651f80bb148a103452691b7014a4f8472f4a4d9f2a29141338a4d014a39ea526c26108ce009412e857908ce1164012801928792916522810f1497007c8244a47816a28fa522c40b147e291405a8ddc948b102c7a18a431f2a10347d18fad147e119c2328459004a006400f845f277a098c01587270e3e02bc3bc872b1caa40949339011052605947df90f304b2043c035822f16560b5429d83e70732420a521c0bb147d07762338459050e2a72086c10d03b91b5623286d494833e5422c801924a5056e22c840d1bd2056c9094a3f8032007c8424a3b9aa6103c298c531157d28e682285228683121490e4335866a0d0251ac053087528ce6ca81431bd528c60b28a86945f17541c0827b29ba0972507c02504b905d60a8817490ab008c0988399026d05d60ba92dc90770e0413d92ca8dab11cc36a91a68f374044940933c8ed72a143e643138626032c9ba473fa5ae461a387d4c90269155e13389c7053a00042ab46ef856e176c1be825e8dd300e4a5a451da14243dc29e86cb0a3a466a35fc36905e241c2003c007224519be0ed82732789187648a8703122514ce027945c8a2b03a41e28784832314540c88a69074a0e7c29945158d7e145216dc3d505b60ffa28ac36d0a2a2d9c0c88a69167a0d6c5ec85ad0d62169c5e98b9317aa07c463d861d0a921dac5ee88010cca179c2b342358cd207bc11a831a8c3b0ea41d185338a662b5a11ad291046914ce06a8baa8a2b06445348a0f03662c840df8ad7031603545d5838b17720f2c08b851501ae2f3c26d8bcc832318742758bd10cde2eac1d0805d15ae03c4590819109d22f341d185170a663c52337c4e90cde0d3c59e8063141d19be3378bd30b5a2f62337cbcd0cde2cf435fc5b317b119be3378a45043e2f542d38bd88c3b071450742c3810202f211ac2c304690fc6991807c81070fc404146178e7e1ae22fdc68d065a1f9c268408390aa020a20fc4391b2d020e415869107b20fec0d4861701060bd41cf838d074a0e9c20f86bf0dde223c38786e90b664bf430e85fb280218da374c18b02661ba43cd87a501aa29ba3d2c1170a3228bc51887988f37292c374c3530cc603543cd8a4d0a321c04374479b8f360de4351900e8f371e5441d91808e1f0f641cf838d074e062c1fd8691035245941d281330c3a17ec31b94010c16186403585b30b5e403c351870f0f4a045c1bc879b0f32142c518c753029f10e40a747a594861e9458d479b822e0de43ca883b0f3629545d8880f86be4a123cdc5190e023b22387cb8b176e2ecc58c8baf179208843cd908c8c77045c545461785ea0f641cf83a5083e1afc90a861f0c32182c44790530d46185c5388a3515462aec31d835f06b62af42d98a7e8c771a2c1108b5d101a163c846863b15721c3c2d68abc8c2f0bd482986a30c3e186435f841f07b2223c1d383a5101e185c53b8aab14760d443878af30b5a16cc5768a89043a293a387c3cb24ca1a6a30bc3a5074e203c17a90530d46185c30f861910560fec0c586bf083e0f64447838d0d2206a412f949b003a005c1a480e7283616cc3878351020e1cfc3a3879110860ddc34d83c914711c3e3458307148228cc5188a3f17920f2411083530e1d28e655785ad0b660d445548a7d155607cc4e4480f8cda19a43318af10b5a2bea041c2f507b20e7c1d2841f0d7e))) (q (q (ReplayFast.packedGroup 6 0x2a8e382870713552a7e53f89ab0e0e263a544c6fd155e240a539c3ad24ed267e0ad80cf00be102c4cf89c3152633341f68c869387333c1f68c88933f08bc428c019003e41aa0adc9c302b615963478b051525056e4e18a7727be056c2b289c314ee178402f8411081a21440d4862f201229cc4cf89611526102c206869519ca10b44be4a7386b21bf44cd89a30cbe152499f485188ce11643018aaf1349056e2b289c300be17d40ad89c30bfa15d42338411004a103c834825c8acb270c53b885100be119c22c840f11ae29cc54485650d22417435a8603160242222b2c94f0bc2254c4a686fb0bea16a44a389491282252c32f85490aca1ffc40088071072197c34d832706be4da4448842d09c22512539c851153e270e53b885100be29cc5518aa50d3e18bc55893ef13852ac602f8a73154a2a8c5588aaf156b26b437c89aa956329dc539805f10a22a94558869e94e729dc428805f11ae29cc4728ab18c5e4fba4e1c94f12a6270c4a64aaf8e061bf44d785f913512aae82f93549553017c38186f9266226b2553c05f12a2253c37a933112a52a9623384590b6616c42ff485190a22a7413d8aa388ce116430285af2a392a762338025152b0e44545c3a704b92a2623384590b6616c430148518816009400c885111ca06a42fc85f5119e238410983a311a607dc46accab1525214602f88e911ca18bc42888e70dea4854475485191ca23a42f0846708b2169c2d688e30c0e23842a486650aca200c42883a5071a228c46a86ab0da6146428d88df09ca236a542c8e506d22532540c1c110fd29fe3818705131929f644e8703112129de233802504f6096253ac3d304bd29ce47486f911d529c60e5887c94df1a4435a910893db0d344f64a6b88ce1164549827b0c0d18b6233845f0d7e0da4358862c94d31afc0df83ba94cb25844b186f512c9241630e890494c729344744a5f8b62083a521ca431341293646b870311cd290e4cf8703129529064a089610e06258a51fc9a9134a1bf44a640cf881633e406748f985d221f2106c20d1f4a150c77a47cf88ca116427484eb0a5d1a7e4d389a50e062532269c4d31315033e31a846708b2033ca4f4531910207044c744d3934e1c044d240cf8582195c067415b93521bf44d240cf819e119c012827104b9033e31a8459081e1aec8448c5a811726a437c89a680bf1a7c0ad805f08ce102c012840d019e37a47848fa30f9e3e542988f4d277a1c7c80c808b1866397c12e837307023adc0b384d2811710340ad80cf1bd2017c784840b1f461f3c7ca85311e9a4ef439087cd04c634cc697869f08ce116454986070aaa022c2548b0b1fba3f2452193668a6310340678d331a5e103c47c85311fb523e620680cf08163e8c2f0869f02b637a402f87cf1f2a099c210886a8f9f10340ad80cf1bd2102c7d1802d00be3c246998d2f0d3e009400c80b114820944080814721661c8c39d87ad11f23d3489a820f0aaa0c5420e920d01ba12a47e880c10f9e3ada47cc05f081a033c784815b1bd2102c7d188f91fb6051c34f82690ac248c47ee863311f923e620680cf1a5e34cc549869f1529033e02f815b11f2018423284590822102c2078a3f1b62328c77e80cf1e364ed4101813914be20cc29b420380e2080a067c8f902b6017c51f8db1019e102c41e8efc947f28fc2058fbb11f228ee038847d261d23e634f815b00be119c22c840b081e37c47d68d511a9a354c6a78a4d1f2a28ec435842115262404302951d0aaa022c333920d095e422431785a10d463fc447c858b0da129360ad8df108163eb402f8f13005a02c4734921f1d82011c24284650046051ca76921c9477353c13182671eae28ec7f74a4b804a006400f8023279d28fe0ad8dfe8d3f056c34f8dfe8f9f1164208840f276a40e234fc7cf147e1a7a523d471244606548d54a43881a34cc697846508b21044207853b0a7e53447e84a418032007c916469f881a3f5c34f82610f9e4ca438f872b005a290490f926702ca21546228ec0948309843e793290e421f3417e8e6890ab119442a469f84c2017c520869f1e2529063e78a3f816209ec05247cf88163eea34fc15b00be102c6d88efd019e42043e742d9803e117c16c82ed0145056e13c840d02b63f2434f8a3f148202b47348047090a017c78984590032023499781551fca53647604a4188b2006413c8088947f09f422c8019011a056c6a78d5300be3c4c34f8d0302aa2b6c7f28ec10aaa1d240b38c9b1cd1284e1ce825c941f2b3410748ab81b6250a420d24512851a7e0ad840b1f59056e0ad8f95016e1a7a36ac467141d1a7e520815b80be102c20682c11082056c7848efd019e1a7c31b80a51e4a1f3c023929f253a4e94770469f80be102c0ad8efd081a3c2423e802506021f2c395869f13fe389a34fc04714264c9a0adc15b0daa102c683805f00c2117c0b081551f6a3374755853f16a639520adc40d058228fc05288ab1cbe3f6c22c869f02b64a7c87c8f4c915700649e08841147e0b0431b844308fa0c043e587b50fa61de4052846708b2009400c8a4312822b7c522846500460984040838d01060b4409a8293273a16248f788ab1ce204fc7094a4588b2006404483a5010d290e2218875147e0b0422180a5148a236412680631126064c0ce94f7148639ea522c47d06021f2c39584430582) (ReplayFast.packedGroup 6 0x24943828ac1123e262c4ca892709be25ec0f98a5d11c92b2e79f86cb1e7529762d5895f085a2672492c40b081a3e843658f9c923f033c560805f0e0a102c2068fb70d963e7479d85b314ba169c48f81f311be238c46c842d09be237248fc921124a246c21684df123d2976206840b1f3a260c2d3899312b610b426f8978941f033c5078acb15ae16cc56088fd132a179c52e4ad7819e2b0402f840b1f6e1b2c79d8ad715b2179c4e188e095af102c79d80cf1582233c4f389c2941f119c0128019141e119c0128019159616c456682169597017c38186c502b6119c012869f15962ad2557c467155e0edc509c3b1004a284a557caaf076e017c4d586fd135e056c34f8467004a14c4565c2591577119c012914f0d820972050c01f08be0284051861f26612a8e2338025154514c602f815b0d3e033c23380250a622204551c08105da02f431b839923d514c65518530955f0edc5578abb07562b24562892b019e2b044cc88e903e6102c79e4ac18822102c5604ac99586009400c83ab158a085255dcaaf004a006455d8ac304262b162d989a6958716b44d34abb876e033c208840b15b22aec560c6730b0d2aee55789991202119c012892b0cda401c0fb877f1006269c12c823d13422ace2a48568955f0edc0678467004a19c437186bb0762097252ec40b1f6d2126208840b0b0e16c49ee43b782b6033c02f88a910922abc45a83b70e0a1bfc45b88b90ce24aba1dbc3b7114e2abc45a868f061a19dc8848a2713cd0ede4578aaf116a2124205840f156622141db88b70ce2132452e43b7862a2abc45a815b1152017c208840f0d8a1be445c83b720d219d452e4ab3955e13ac45a4aaf9092056c45480cf00be1c0c38386fd116e22bc45c92af0cf619f445688a701b222142a388af038e2192424c15b1152017c208840f10922abc45a86fd117222cc3488a74955f056c45488490822103c34788b314eb06a49da4a718d1e1044205840f0a8a23e65e593b49093017c23284590a6a22dc29b870309ca22d23d2c9a513521bd44d345978df6269224dc4650cea126a0adc8490b2e1e940ad81bf10f9056e233802502b62a24232802311f204c40d9887c8f4b21240c5859708ca008c1d2838d074e22cc09a8939134e23e452281b30396231c3d2898a91f322cc232845908160c3c53885349093119c01288f904b2165c42482e110f923e6424859711f129ae0fb8186849309249ee4a37804a456247ac2e90ae9229622c8019010e0ba404648498b2e21241d2839f071a22941ff836b1561229623380251565212600c80250b2e119c22c8adf08ce102c012825d071e0e04535459788ce116401280190b2e2b7c13c859794ea23d4205805f08ca008c2cb83a5071a0e9c09a8a37116e22d437a88b9010621222cbc8f5155e1ac419b80cf14ea0b8c0d4805f0b2e23fc45289010dea4e6c48148a58822102c20788a4955f23d4171801f08be2abc05383d707fe0cdc1998369157522961d493b50eaa229255dc1a90032007ca0d4aaf91ea0b8c232802315760e941c68135017a212253ac8f508ce00941b686b114ea0bac12c4a7591ea0db43588467004a29d41ff48f591ea16cc00c801f00d2071403548f5819e2abc54483fd0b2e23d40e5886a8b2f102c23380250032165c89c838b274d23d61fa805f11fe23d437d87011206407c4804abb88ce502a544c45900322a22557c2eb019e017c1cf83a50c6e2abc0e581c915752abe1c683a708ce009455f8a778c3e097a46ac8b7116a1c044574849881628dc432463d881617de1878545146d165e8528d5c85c70bac233802505c609622bac84904b10d1602f8467004a096412e88490c3e0e441b68abe861f165c31e415b87220972067c5f7019e103c46a81a90c5e056c1878a7707aa0afc13d8ac1068a2b0ca8e430f82b62abc46a81a90bee033c02f8411081e2b041c683d32a3a15d48348abf061e0ffc19b8ac387064222560c467004a09ec12e4abf957e2b044c886f5131d2b0637d8701135d2afe4d589ad0dee2632187c01f08be072c1874abd8716097230dc8c3115e24d4530889682b723542fb815b045e102c2fc85f50c360e8c4e18f3c955f23540d4868f15262abc46a4abb90de218406a886491ab119c22c88d504f61812558c92711362a9606a88b294d728dc45948d582b608bc535861b11a92a2604681bf011123562fb83a302b6102c47e892703de32a446a4a6b874e17da4e6c67b099117de13d85f702b6017c477894d035208bc233840b004a186c12e89cd129229ac0f88caa939b104420785ad0bea15d44a7895120d2273230dc025003246d2193c69f07c6187c379423d8822103430d9008846f08f41938236938752bc0f781f11245267e4af85ad148117de06785f708163dca2fbc99f07ce056c11780cf00be10442058019081e007c1f682c9154a270c5448ab10aea41a42fb869f134e1c1403584eb131517de2ba85790032007c2fb806b076a0d941904ab18816321c5354a8987da102c643808b15122ad42d68a6a954b056c4cf805f154a2ac455ccab7135e1bfc4c74ab78e0a1be44c84ab1845e006400f8ab1164e2202558c22f0032007c37c8b2711052a960ad899f045e017c00c801f154a269c43e8705164e262a552c99f02b618bc5528aaf8b5a09eca8e4aa580be0b1c1f393ef1209)) (q (ReplayFast.packedGroup 6 0x231c08b8938828325d406d892c823b046c0ad805f129e07e40f6852712e2047402f811b02b6253c0fc852712e204e42328023072e04d40a080d71139050633e830d02721164208840b081e0d9419093b521f2318c0a08c12841f119c012821483db102c20789cd0236119c012820f0d7607b410ac3ad04b9083e4b880cf02361b8c33e811c83f311144c686910d6a193c0d491090cf619f40f6c971023b036c494411b82b6017c208840f076e046c08e81ed041e07e410a852b088a1a4410b898d14ea193a10bc05f02b60edc08d811d03da083c0fc82150a5611143488411081e1c1c53a898a842b078c01280190d3e2a7c294821714c608541aa85a11486087c1738703030e24aa173c92912e226ac3338cae842f1a7c2d785a91486085c40288010e3220e4173892913da26aa173c703230224aa10bc2170e0625cc4cc85490cc215a210bc99713561994559420f841e04741db842b03da07e41048ac903c6046c0128019231a168c3e78a7f1136249c472899d06ae19a44e4420f83da0edc53f85b1023a017c1db842b03da07e41048ac90e0a078c08d850b124e262c4ca866d13da14a426f878112de25ec3ed849d09710826012801914be085a0f6c1ed03f30edc2338025141d07b608e811b076e056c067805f0822102c20781ed0aaa082430e869f153e3edc294868505ce26ac4948ab50bce41a447f81f90142102c206815f02b20584a53820f149a07cc79b8ed31d1a36d490f8e2a841f119c012820e85cf08240f685550c3a0edc08d805f023a2a7c294868502b6104420787030dfa26bc83485310769083e173820f04bd1876104811d02360edc02f852b0c3a262c327c7071349187602f811d04120edc08d852b088a1a44208840f14e9111622289910dfa2632222c7070dfe26b2104c42b041110be4d486ff131510ae347811b076e1044205840f02be23e2200c68f0822103c9da420983da0474104892b069a19b456288e903e6269c2d389a10a9215a440283998e320c6a104c1ed023a046c1db805f0e0a08241cc842b08022482215c05f019e102c7db81ed0bce047408d83b7080223b40fc886e8803102c0f989ed02be1dfc769876d07da08da1ccc6650e0a142c493898b09be07cc294897b13da25bc24e88470f01082608e805f0e0a046c1db8209124e262c294896f052f0364275889a841307b4332811d00be1c1408d850b076e033c2058fb70d8e16cc46988df060a14a426f88db11ba1a3424e84b90fae1f7438e87190ab227b20f6c11d02360edc0ad80cf00be08240f68297158226644918705130614a427582d98d3225aa14bc69f14c616bc4cc8703132d0826208840b0a56082414b89830e0e265a104c411081e1a3c5608a75132907b608e811b0a160edc067805f03da266449187030e0a19a44ca8997130614a426f896b12f2127443d84b903f21f744e1871913d907b608e835502360edc0ad80cf00be119422c84110816161c3278ac10cfe1a7c29781ed13562ad4494914f0c3a08d447f887f03f3070455141ed80be033c08e8ac1076e1c0c495853120e6240208ec15b019e017c208840b023a07b42aa8587158219e43408941129e254434f89190dea1c047db85af0b4246044a988d7129620dc41f9073043e2b3440387bd0b26453422241ed82360edc0ad805f0822103c4a48a5d035207b44a8852b128e07e446b85b3129e1bec4a98691276907e60ad894903da2544067840b14ba3edc0d4811d02360edc208840f076207e49da89c3195507b6067840b14ba3edc08e811b076e056c02f85e711de08244a786f512a60b640f688d685b3046c1db80cf08ce0094173815f07322a8c12f80a1041f0f8c30f82228413056c0678a5d023a046c1db81ed0b66235a0f6c40b1f6e103456c8f3708163edc2f388ef08ce00940af815902c20e6456c8ed3294e3a346da9315243e1c9c715877905b22744794411d94ba0edc08e815b1292033c2058fb703f2246433681ed14fe253a0fcc3af075625442f388ee83db25240f180250032246410a92070b521dfc4a58803156504760f183b702b604741d883ab0412254448c88d70cd20d3c18d877d1072297453f89d5129d04761db815b08ce04740f68395227107b64a8805f08ce009400c820f0b62253c34f86f512a62aec5a3411d88ce0e7489c411b876e247c233815b0236284c4a8411b8816017c0678aaf1596056c08d8ac11292047446b81f303e22b5a08ec5b31299046e205805f019e2abc56589250d8a056c42f8401081a253c34f86f51f6e254c3658adb0b5216bc4a58941129210b4215842f0bce178c4a288ef077e0eac1cc8855117e24644978ea303f207b408d811d0e292b6e0ad805f129e1bd44a980cf08161b1434f8fb7149a2b644a489410b422b344a54ad98bce07cc56bc8ef07562462566c15b019e102c207840d0b1210b42dd89450c9e1bc2557c05f019e2494362815b0822009400c840f081a2abc4a7869f0d0e1bd432e870112a6251c126918d149a25042be85a106ba41a44a5892f043e10b44a283bf09c222fc65d8890955f297453fc025003216b42d9918c94bb056c4a64a0f87562b3248fc3b7155e283c1d58a5d04e6247a52eca0f0816017c06787030d8a056c34f8a5d20ce0bb443f4a5d80be033c205870314fe0fb454092a4923f102c02f80cf1596) (q (ReplayFast.packedGroup 6 0xc1c2fd432d91b225544ad889312ae24c44ae8355043e199c076868d093a0c1c1e0902a85bf0a9406782c38236257a152c05f07ce104420785b10ce6168c27585ad011625bc472889b133a137c83483550d16087c4bd8939093a03b418383c1065a1f9c267842d133d07e605680f100be033c15282df09ca07e4161808b0b5a0cfa161c0cf08ce117c26f906f266212e435184eb0586168c2d686268587182c161895f11b225544ad895712621864333849d060e1ec44ae42c3823618641d58415121a23844c9889912f20b0c49b43ab9212236c4b6889512ce24cc161c2c70d1603b416141f98b6607e44af433f92ca266c20a897485bf017c382840d1572111448583bf12ee16cc02f844511be0d5410e82c70b4e16b44c2898312b210b49b4880d0ede08ea152c0ad01e2017c38282a5088a242c46185b311be0b1c02f84451572104420785a7130a2564345842b09d219d444b906901d224d4161c30716990a9605682a501e2017c208840f0116244446384e509be0f0c4b7897b0d1a0b0c4ca85b10ce62394275906906aa0874163889b1272064c18385150f3d0b0e067841512bd0a9605680f10b660a82151c5ad09ca23dc20a88f28543006400f83b4835b231420a88c0831325742d488d881e3017c38183e7003e117c45a869f153e07b4078818912761b048a780a7035a23fc540887f05da0b0a0d6c467004a4fe20c4c0f100be0f9c3818467004a0dcc355818914fa06b41a68929037b0eac12e41ad80be0a8c1f381ed035a4fbc1518a9f037a0c1c46483c507ce1a7c208845f081a241443f82a511fe0b143ae87950f2e1e4c3ba87a107de0a8410d82210b3e290a150c71b02d60a82151ca9f037a23241e281ed07ce1a7c22f860b0c32187c5218905044221fc15288ff058a1d743b882a2854b0bb4040952083131aac18383e700be1c0c0f681ad01e223241e2869f06ae064c07481890e3605c60b886190c3e290c110890482e3086c02f869f082210342cf8a430442087c4828a6307c60b7c15f808f02e21d641bb41ad80be1a7c208840d0d16290c30c859f067e1bca0c4c05f0e0603c446483c50f2a418a078c05f03da2a7c1f3869f0e0610341f281ad155241bc1df92a30c16187c49d897d14862fa44828b8f060e1aac11085f700be0f9c34f8a9f03da0f949518a43044206c407881150312427404780a10f2e018c3ba8a63058e0a922fbc89d06ae03b438d879520c906c61f281b129f112e61f2900e8857033c02f844512d216b4200c415130507e606785b10b66046e4ca841512dd02b609c805f08ce116422f811b061a02b434784b90cee10ac884910f0d9e07e422282158b6621420fcc9e7003e13ac82440ad8272017c38183e7019e07b410b8439015a07e44b880d714fa08543408997070b1054520421586ca2a7c09c8459064243e436781c710fd07e6205840f03331a0c26440ad8272017c54f81ed042e0f9c34f80cf08ca1164208840b0032103c20685370d0641a449d854509ce227452081991d0e369408b808711924cc40c1862f0159046e09c805f0e0a07e408d815b09d6248406d896883f31c0c1f38a9f1252035406d8a7d09ce25c20adca59123a035444a414192de036c493411b89ca126a067c05f02b6046c0678215070a07e4187840109ca0502200c05f03f2100408d83850df224ac2fb80d5113d17de067805f042a07e40ad84eb061d100608d80cf070a056c48c80d501b622442748942861f2ae44a989510dee251a0fcc215019e056c02f81f90bee0c3c200442f885e2532187c1a9085e0c3a2fbc1f914e2033a1c2c467004a29cc1c2805f042a17dc067808b0b66006400f89af0dfe263c1dac4eb00d50e1602f82150bee119c23280cf0d1e0c3433b91090d862adc1c283b48bef033c347830d0cee442410a811b0272056c02f846708b2117c4a989510dee251c88783b4842b085406786710bcf29bc2b4c339203d14c606d8972842b046c09c80cf042a12e623284590a6a139429b4445934e1c144c5442ba1f2279a1dac0cf023604e422c89e721f218f208ec4451041033e08d813902b6017c2338025023a1a7c1da894f12a21bd43808953128e085c06786c1229e096413c863c819f046c09c815b076a017c08e8951129e1c044a386f512a6085c067840b0d3e3edc36586c708ce009421588bf14ee2a9a215c92f0272119422c840b022e0de475187990a6e1d4c0a7818d076f139c44843b5823604e422c80192746046c09c805f023a2a7c0f6863d042f1194011821683db2ad438186fd135d047608d813900be11942058023023a07b4186867d072e04d453783b5088a17dc09c845900320eda1dac11b0272116400c83b5076f0eb404643b582b6017c186867d14de254c37d89470046046c09c8465072e04d431e42e78d221ad40d4910883db046c0ad840b081e07b448c82e701b627344a142e780be056c08d830f05ce254c37d89470a4e22aa187c1a912990b9e35a8691221219ec45541ed80be1044205840f0e0e1bf40f6867b0992149c222898b0d221ad40d4883283db07b40fc4215823604e42328023042a085e837813483f3046c09c8459081600640fc811b0272119401192be842b102c09c8459003207e69d1830e83db046c23281390822102c20780230dbe0504348902120d24ed409881a918c2) (ReplayFast.packedGroup 6 0x22c02e8953019e119c2088025081e10544a4868120d206f207fc08b129a022c00c801f015a0a92043c08b010e03fc10a894c815b16b44a480cf09d202b44a140ff810e05040e5814f01fe194c829414f80ba220a07fc3f50386008c27280190392072c0db836d0d1e009400f84df01fe0d240a7839f13ce090495b887c829f053c44688a701ae24720a7c15b115a03644424141828205c41d2808709360e342d6814f00ba119c012825f04f6033c9cd833e82e3021c0a78a890b5a547402e846708ca1164012825d07160e3c10382090a6a22e44c88903125a266c28c81f713a505062338025028209741c78467004a2af402e89a920de0eea0a0c087074a0e7c24d81411165053e02e82e313520fdc3798467146e0b5ca83805d05c641bc4d4408780be05c40a7819d010e1c0402e81af1495067617a81cb09a5053e0b8805f01161a7c0a78633154d053e045808700be1c044a3814f00ba022c837895282e30174045819d12a641bc02f80870e02022c0ce894702e206d443941718116067402f80870e02251c0a7c18b022e070443941178046119409b808b117e24bc355805f0e02251c4548379022e1e543cc8753029e146c4a183b707960c1c02e808b12a6017c34f80e902e24cb20cec05f010e1c040c5805d004a006400f8023033a04e40d78abf09a64f3c1ec81b3111e081c49a86ab0c3506be02f8701033a062c0db81cb039221f4433888310c206bc1038870835f03a4355863a833b06740e181cb10c906760128019003e008c45781bf279d021e0458467004a253c043839f1579021e045894f12520a5c043819d1139021e02f84d3131a022c4a7805d135a119422c8019004607140d781bb119204c445a8535010e1464103893b022e107a103c467004a1b041c681eda29e09620cec87f037e294a02ec08b00be1b940ce8abf0f4a017437a894f03da081c14bc1cb10fd081e02f86f5040e0a5c1e9892907fe0e3c1b58a56852f017c37a89290d4a1a242338465004a008c49d83cd040e1b541d288b5026a0a5c47383690d62097a14bc305069e0b64489821d052e0ffc1eb88c906f2045c3ca8e870e36063406d80ef113a25c426e897c85b31ac414bc36b01aa22720f6c19d0116017c02e86f5129e1b943d28abf08ce00941b081ed0d620e2c12f420785ea21fa0f6c05f0dea062c0db81c90386232444e88b501d207b41c5893a83db1a9431d40ed8a6e151a02ec1ed12e6022c4a880ed06c2017c0ce86e50f4a06a455f80cf0822102c00f802314ca10544cc868103de0e84105805d2a320d1c192838b040d082e45b897301ae227a0f6c19d0116254402f86e50f4a07b417a888083db1b9402f819d0f4a06a4045895101da1a0c0f78abf06c207b41ff41ef88ce11941a183d3041507b60e5888081db06744d5808b12a2017c37287a5157e24ac1a980ed06d20bc42d489a10b5e26649428837100e2a3448a83d505b654640e1889f01aa22da076c8e9033a24ac07688e9133207cc4d5866306a64a149f3883881db07b44b9819d135624ac3318353060a017c37287a5157e16844d08a65043e1a2427384d90d36227c4bf883701da10b440387850dce164a0f6c92b03de268414b81ed11d10a5e02f819d0dca1e9406785af1332105453241ef833a017c37287a5019e16840f7423b83960ffa0f7c999082a258a0f6c19d1356198c4ea883f0eda0d4c95c81ef1202022c4a880db074a22da0cec6e5033a07b410dc30d043507b602f81ed047613944b78297124d08ee4d386f7131507b62d681ed1332033c00c801f12c6105416f897283db16b40d4819d0dca017c37b81ed1306086c27585ad1246139416c41ed80be1bdc00c801f03da08ec4b482df89d20a962d9806a847713ac272823b0b66236a11dc019003e08bc03541ed80be1bdc0d4819d0dca033c20a89590b4e16cc4ae88d90436246c0f684df12ad07b60f9834f019e105433286a5093a0e640f6421b8d1e119c232867703f344241c586c283db15243448641060a0c1c48d838b12610676372808b019e017c18784e5129a250c2d68949015b10544a0408b819e017c1f380ad0dca1be418781ed011613942d6896301e325cc20a8998815b02b44d7805f01e22a7c1f389ab06b206744cc8a411356033c02f841512e64a1441b8843100e417c0fc933111960f7c49e821b09b225fa10dc68701de4db402f8411081a086c2cf8a43085a13420fcc69f0c16187c30c890514860884846419d833a017c1f380f1015a0c9c4d7419d80be0f9c07880ad135e26ac0ce8a6303f22414163835904760d643b4876f0f22210c34d8411081e18e432d901320d224f20fcc69f043e0874521823d1209067602f85af0d3d03c60568ac3015a033c02f899901e2067422240f1815a266406780f1131e06764b1841509ca25ca078c0ad135e169c4d08999019e104420785b311d2258c20a897309d219d444f9069033a24f410f868b07820c1c274889f06ae136c4bf80ed205227aa056c05f0822103438280ad01e207e415288af15721114310914f0b5a261432289830b66237c1aa821f149e24841b38a7f06410a960fc80ad01e2033c27282a505be08f419f84df0c3e453c99886a30d8213ac2d9832d035a0f141df88db12da22544b383b512650efe20a88e1132622644bc8937076b0d5410f80ed085a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24fa14bc411081617d42c3423984720aec439829710f10aee0508671057621e216bc23910e50aee11c887301421bfc43e82a585ce220a14bc70710fd09060528dd284732a7405042358816103c264421d8b2e262a10dc67114dd085633d8214842f19ec53742158816103c29684c88413033c2d68140840f14343c641f98822103c18694ce83df02947d440a393f6028a0e7cb411edd072671d84431c7d070e205840d1e5a3cac2218f288117022c043895080bb021c02e89ae837b19cc42441bb8baa20ea0dbc02d083506c62bf914a835f0db4838419d88de4a0a02bc2bb00ad016e02d93b8810f1b14043419988864782081c44102050646129946e831b0c2c3e141858a024d820b8c029039d056e126858c822f43048a840ff88fe52ca073c405205902864408087822e017c07f80a109a62afc073808708ce00940ad834507be09720adc05f01fe02840128019003e008c43f8701279d045e073805f01fe028455f84d3010e119422c8023074a20ac46a8535148a0e3409a86ce81db119c0128170814303fc073808700ba104420680a113520f64076811707fe0da40ad8c311225056e07f80e700ba26a41ec808707fe0d84494836b113a022c542834b046a23f41d28a52822f03fc076811704a2239a08bc0ff014203b402e89a901ce119c012822f022e056c0b8c2e904b1056e07f887e822f10442068c3081db039c02e80ff014226a4208840d0cba03b408b88e506ba1a6c41b879102b630c4488415b90fa0ba447e823520ca249c1c58938822f039c043805d1352022c32e80ed0582045c233802505b64e5208bc411081a2a1483b821d043e2444310899c81db039c02e89a907b2021c04583ff06d60d84542889b124e41cc47e83a51549028607f80e7010e017406781a901420da417886bf0b520b6c1ff89ad1346245c1eb83d303de1a1c32e8221119a24fc2d7833f0d0624b41a98cbb0321028607f80e7010e056c0b885a101da239c47181170cba1a1c1ec840b081e41c419a80a106960dac1b088d1110e234c11083050d3620dc11f88bb01b212e406a88db030a19144518159099103b62d0818d06d61ac483882c105ea21fc32e80ed20ed0286838833308ce00948a7861f0d82510412e882b014105c60ad80ff01ce021c02e89ad11d605c44968199122e1ac41b588a120e6240c1d280d51171066602e815b01fe23ac0b8892d135a0d7432e80e7010e08740c6836b03320ffc1758235120506661ae868707ae0f4c466893f09c226044ea80ef26da210a0c6c019003e01aa0b8c05d01fe26b432e81a901ce021c1b086810d6207bc48b83ff043a06620adc1a901fe039c043805d019e056c4d6833f133623ac32e81710d62245c10e818d125a1a0c0f783ff03330b0483b418d83e606340c8c4e71141063683a880e82e3266c4d688eb06d60d84450892d101e07cc41f85bb0eda08f411c891682b7006400f80e7010e03fc0ad836b00d5056e358907105d60bd443f886910f621ac436865d03e24d220a7c9c311c2234c0fb88ce81ff03fc27280e700ba053c10d8975125a13ac06c88a0829f021c07380ff06da41c415084e5019e16c4177814190f621d420a887681ff039c1b6808700ba03fc4d4907102820bbc43e414181ce050433a84e9010e0db402e80ff135241c434782c10cae0774208840d029e249c24d83a511fa21242dc86211136239448883510469053e20784110cea41a42338025073e09720a0c0ff12be021c073836d00ba26a4838868f0582195c0ee846508b214bc0a08ac104fe082433984650822103c0119069074204d445286cf1165050608d80ce825f10044b440ff81ce021c02e80ff03220db483882f510e903fe073836d01fe04bc2d681a90d1e039c02e80cf08ce119419f892d0cea07e2097c0e7010e1ac42338025272a41c207fc0e706da021c35885ad00ba033c07f84a9082a0cfc48690710d7e0bac470812f11ed03fe073836d010e1ac42d6805d019e03fc274833f121241c435f82eb11b623cc097c34f046903fe073836d010e1ac402e85b301fe2284445888720e20d3c11a82eb111103fe1a880e706da021c35885ad00ba16cc2d3812f01fe266c4869071046a0bac47b412f91d641c408bc2f510d103fe1a88a4f01db087410f890e81cf022c073891901da25342d685a7015a25244a5889106a216cc46b821f149d03b604580e71232017c4a78701128e03fc4a284e109b203b207fc05f011601744a980e7123219a434f894f06a61c044a3906f125e1aac07f8117154e06c430f8115120a0f24097909c822f03fc045894f00be039c48c86690d3e0d4c38089471482033c45f84e7128610544a485a1148610b441687df0d3503fe02f808b010e039c4a78701128e224490189430a8e246429480d5115103b644880d91285039e045840f082201744a9814f20d224bc183808701fe253c32e805f0e02251c0a08691061a442435182170d0e1a7c06780ed117e2a9c1f281b10306182c30f8619030a224404789051486039c1af83c904421e3c2a3877310a6142c16086d30bc20292076c40f082201740458953029e41a404380ff129e017c3808947028222a4232845902ca045c0c6889109ce03b20a7c08b01fe017c06786830d02250c1c289488283017c520808b029e05044a1414f8816103c29481988283) (ReplayFast.packedGroup 6 0x1bc495849b0a61008e03780a1010e008c02e808b035e0bd44d34023804601bc0508467004a0ec4041836d0ae9020e01183b100de19c423384590106023435a81890c06071c29686e2811b01bc02f8083015a16cc2d3808c815b083c037408d8106009401183b10032084c076806f0ce202b434780a10822103c2dc81a90cb21aec0788841011a0aec15184df077e25ac46d83ab03e20b2417281c281e30854011408380460ec4037868f075e020c5808a92815b01bc07684e9015a03c408e85fd0bf2046a08ec0a100ba022c17481ae81e303c4056806f0046119c22c83a9028103c6056806f09d2017c011808b0ce213ac5808a6f011a16b421740ad80de13a4011812f026a03c40e380ac81e301bc27480870d1e03b4208840f023a0e8432c81bd0ce203c20e3c06f0d1e03b4045818903da06f408d41358d1e0284208840f0102108416082e90cae022c3388658825f01bc2748087004603b405086530c8a02b4537808b01e206bc1d082e9037902b603784eb09d2008c02e83af0106023602e805f01da0cfc09786ff07522102011c05f004606a432b811d19220fb44a640238412017c03781dd0ce2071c34780ed08ca104400c840f003e008c32c8a6f0d7604d436c8083011a085c2d9806b09d213ac0564083958206f413f8082842f017c037808d041f10bc0c7c4e505850236037867101da116400c83a7011a08d40c7420980de15940eec06f0d1e0284104805d011606bc08e82f503b908260e3806f01da0284208840f010e017404581af05d206f41dd80f10cea41a20e3c06f0142119c0128367038e017404588f5035d071e037868f061a104420786770cb21aec10740ad815a04bc37f833e8283181c2d6860481b7055490840838142116421090f90516093410e406f81b6020c05084110816017c02e867900de28fc0a081cb023a071c177836904760d0c549824d0b0d071e041805f00de28fc0a080a10396047406d805f147e017486086790822102c0128019074e0e8c5498744823b0cbc19c820880df036c041805d0cf2017c050846708b2117c2fa82970b5e086c83f8217023a08f488790f90472092436781c700dd09260508019003e2c9c210423d876208761d793dc8437020c02e821b01b617d433c82970b5e087211cc8b9116a1bf4454421d80ba14ac0d480a108220064207801f004610349da9113186601ac0e3842105da09241cb928b193a347c6298c2f289231e210dc0db0106017433c85af052e017c00c811d074609cc8804217874e0e8c9ee41ff853a061e01691f2828308744d440db81b605040ff867b0816103c0c381ad014107fe06d81410cf6104420781ff08164ed426441ff81b6050433d80a10816103c0d485bf00c6061c19e840f081a13ca0d6c693144a2d0a0a7c34f149d0506041805c81b7020c02e80ed01060cfc0a08467004a036c54a884081b71bf402f4083829e036c04181ad0b7e028404581ff07b20bbc11d414f810606b40a741ff81160da42df41f9a2a616fa0f6c411081e0b6a0d6c0db010603b42b482170235063e367823881b7036c2b4821a830f149c264414f89a6017a06dc087134e020e34880a10352036c1ec82f5111e021c0a7821b113e26ac041892b06c20e2c0fc9071127a1a8c0c581b3037e232c53088b6810702840d4821b0106119c01281870d8207b20c3c3150142020c043890114d241cc474414f81b6021c05082f507b2223c041814f1202227c4d5899906be203c32f88390efa061c127892a830f02840418467004a2af20a7c0a101b6020c233802520ba096206dc1a901da0284045905d14de085c10d90210cb619f40d6814110820d641e280db123a25ac484814f115a063c0c388f305da17e431b860b0c3225b411081ff2119061e162908b200d053e1d88a6b11e5036e076867d0142105416f818701b20b8c06d82390762018c0a74239915a1054458421b8cf229ba0c4c1a9043503b64af81a901da062411c823d0437086c045423d831203b44a0895905b2258211cc94112b2259437f805e81db0624050823901da08f41ec888f12be06a4537867b0ce213d211ec23903122564208840f12ca257c0d4805f0df6258434786710cb21aec2338025151503b605082e101da02820c4c18912bd08e604389628413195c16083fe8313062446c82a112c20d7402f808712c608244ad865f0d3620fc3b68239047a17e431b85bb0c32259437e83a7128108f64b088d912b623c49f58907047a16ea11cc0a105ca0bb44838c7b11e106260c485b312c106262d480a105e606a404389630412256c0c4894103960da431683ff0c6e0d0c54941898cbe021c4b1805f045e062405082f303520d6437e869b12ca20dc41c905d14de201c3be89070cfa088448d908d200e182c47885f90c6d082605081a908b219e42fa829700be29bc4b286fd12820bd40e583a921f210820a0c2a512e1028643e82390412050443b887d0352028433d8a6f05ae1a7402f420989ca0822152c961082a265a0a0c4a9019e08e417384eb054a0502173c23905ce137c17582a509520b5c067805f10f60cfc20a86fd12c10bae050840f081a1ad437842a585ae017c34b887d014219e415242e7895221f410484f085c7224c20a889885bf19e433e892285b70c3433e865885b31c1c02f42398472017a15dc3c70782)) (q (ReplayFast.packedGroup 6 0x8ee390802b00f2175462689e8841f1b841074215837e110c66081b8838b313c78d41b99e3a008c0df8215038a1b8410781b91dc5083e107826127c1083e2f987cd05f9071623e81c5041e3b8a109c28d26ad083e50c89e907e106e623e80290371071601681c5040608160a68ee8837f008c6d680231b4a06fc8db8da0837f08142e7862f15de06fc6d142059b5e368c019847d0a9e155413d85d5291253120f6cc3318c906fe23e81bf1b5106f600c862f0b9e11cc10281bd15c2191c2ca931d0aa5072e29e80248387070c7744189850a08ac12387d1072a43ba011c02308ea07b2011c2a301e2008a02ed1cd1e2d008e01182a313b20172011c2a300ba09241078f03006a0a240398189050a08ac0aa8e8709fa008c77d82bb0f9a08ea011ce87080a110c78e818f0045071e819806900da45fc806418fa9964cf20c4c0471dea3c6478b844320824a7476c8293010b4e6492a405d83123bc402e8f01049200d4151818f04f202120c7c4fd090204e4259818f145106267758189054a071a0c4c20f042606240e5421384263ba2152c03523a60a8e05b81ec854315546d9425f888611f420282fd0a9e1f340f5801083db07b411ac035278108b614e929c844b454c5a4421da0224a0417e421588863bda0f6c1ed1dd5083622190d083d3110ca3a41cb841e385c0398ee5008e11f42028eef041a3bb42e181cb08e2438c88c93531da21554254827921fe42b47438139005e13f489380c1296e115439b81e90e21072e7778ee5080a3b8c0e582fc841b11f48e682351dc507b60f68189042a09247818f1521fe3a1c13c85db0902101402390e3041a3b6a10ac1c71de23c1410e82a1191a00d403082151daa441c337824d056e45945a442158902099411641c7a1fe087474384fd0542011c24081c7220e0a4c94e8443044e08920e3c2790bb63a1c02384050902071c22182a2838f120424b929d0f9a0a4c3a582c2831307b412f8189038e08547838f05191a322c030900b26a6155425e805f04ca3b545138584842b017412f81c718b213f4023840500e611c487191190aaa0854808872d0f1a039c2e08edd04f2083210ac4fd008e10140398f231dbe099413c82a50b821e2a0e3c20f1c363894711805d080a11c487191191c2a155413294b6831307b412f81c7042a3c1487f8f071de2100c74391270f96062210ac21509fa017210ac073042a1cb439587cb05fa0aee77c80e71df508560398c59041e404410a41c798b2083c70d8e251c32388c2028301038e1f2a12fc20f192e387c78c8f17042611c4871911904be3b620f6d1cd03d90a9676f820d805e1d320f6c03524220554743807502720a4423b820f03da173c15284fd041a3bc470d8f09090208e429e9346841b13f403a840508fa0aec16284431dfa0834317876b09310b1623e84970f9a1f2c3a5872b204a0a4c161d12b06e644da15dce191c4e110c8f642a59e023bd470f847d088600c424b854f0f9615543958607204a0e7414981fc83db00d490881551d0e01d409c829108ee083c62c821309fa07b47838ef104721f340c442398966100c87b87ab0f1a148c8c385c124d907b6107823918b200d490881551d0e0a440f6820f0472011c20284fd18b201d42218efb20221cb43c685c1236e0a8e3a6802f1da507b60f684968473316411c8e1a8543083c70d8e19052f11f411a425f8aaa093e132805e8493083c710423d81c6002481b423b93c63bf20f6c7cd0f961eac395901103d9084e62c82131e0108e670c823588862a0a116c56116763c22112c5db0182405a10ec20f1e023bd470f8f170886011c94f929d274a3b6210dc47d088600cc2a74217a232155402f4215880a389477d8f23008e110c94f82fd253a08543e682931a8a1e3210ac79b1dbd084e77a8e1f1e322804808420fa1b2083a094c01923a211dc102812922c1083e05480f1041e17840528ef6841f02a407889ff18663be2105c285265d071e0e38e1e83db288477d416f83da05ba104c53d1e4d07b63ab87e3099907762a78ca70cd6327a0e5c7cb038f449c02e41c5943230320dcc1b91b45070e29e8f94837f12cc5ab41bd8032173c246847316721b6a0dcca1918bd06be873854e831f14f4784418993c63c2204fc0af013d0506184830b0e1904d63418363064104be84b8e4e823b2864994411b89fa20d2078c27920a103b69b8844d25e1039625490a881c33dcc0528e428007039400180e0819f49e407f40ada1da02f2050c019228e11ac807408d8ce61314854408b80a208b2043c38102a2020ea11825e80df097c1c9825880bf170c3f685ea80bb43fc74340198032033a012c47d25661edc21a40239fd23fd473a8f1f0c563b3200cc01900b9007e018841b1442089200cc08300de006400f808b00d616cc2d88023031e01ba011c06f0032007c045806b0b66119c22f85ab0c46028401180bb015e19c4347808722121aec012840f048a017c217944106dd022e0878022810f008c03780a10cae02bc08782c103520cec19c84670032007c22f806b0b56188c1944083810601bc02e867100461a3c35a8a6f03da043c0d48ab08107008c05081c1037206fc02e8019003e01ac02f806f0ce216cc2f3842e80bb022c2328023014206fc22c81cb0a6a0714037840b081e021c02e86770992021c105405d916e) (ReplayFast.packedGroup 6 0xcb69a984a908e2446429f847d273e0cb43e690f7285a43fc708433b86760cba19ece5101623dd219dc05d117a3eda051c04d01450ce671a8c331e7d0cbe02e832f08fa0c8c24c87cb0e56331487f8ec2866b40cc034806d04b201441549248860f0c1c24c4333888611f4a4a8494865f0cbc199847122324d4c735832d806a02a4026832c86673fcc1068fae865f00d471880a9009a30cc79d847122324d4c196d11f00ce16942d784dd145628242168a1c829f053c07143278d161a34218430f8b96163a104c209061e017445e8326865300549384327a39a496c6eb432588864aac0198c00861f082402e925b1b7618d48e68dd50066110c0588d81008e094423e94870f9a1f2c3d587b5083645a421a429f82ca514211dc59519410826104823b00ba473414f8dd6861b0ae412c429f861a018431785cf053e00d423b91cd08fa0a44908813902aa0c3c02394d91d490c3e29f847d080a383403a84fd0ed64e7a186d1cd1f5d0c1e2a18fb485c7139c26e8a1a8477082423e805d00c2473411d8dc3182637546ed853f28ca12646bd87cd0fa601343a587790baa09ec10a8a9124920b8c0fe825d0526005c035822f05a60fb46ee42e386e60e048958d908477017411d830705c50c2e4f18f94860f11f49cf42e3806a47347d98f711e7627fc72690110e5a1d2c2ea827d242243fc09c8ea3005e059c06091a9221a047a16cc0a923a508ee8e687cd0f961f543b0823b1ee614fc395874b006a473423e840513fe0b64a3292110272395461e8c410e9643dc1f681a321fe383427e81b9285a05a489585210b92172c25684b5246a418a16cce53200a0a2687f8ea884771f2c3958fb31ee240444ff8e4c84130174104823b051222f417e8dc90066110c3e687d30f561de420d862f05b209846fc83ed17820b541cf81f317510b662aa86011bf20fb45e08b61074607dc5d44289917a36ea11dc23b05110a7e246930301e50a2645e8f5881e700d405480f284770bf4019823a84b7150c7af423b88ee110c3e687ab14210826018805d117a0174104823b1be6017412d805d28c60bf43e5872b0f9a1d2c22182891c82011c22890ff1d390a260548547140d096e221847d043a0c042a787d30ef2155401a847713fe175413e92110c0e0e7412d8e7105260fb4a2181f105a508ee02e8df704764acc3e5872b0f9a1d2c01a84770522484464d81551cde3b1c02384508477150c7fe4209917a36ec7ae8f2f08ee08744fe8e30837301d493a40f983b603e4989821929690176781802380ba008c31981b904a2430401c806127764efc00e83f31691070e13094fd22b20df400e8288837f0e0c12e402380ba06e48d981bf0372425c011805d0162070c11d802b04d20b8c1738209165508ee0dc8023212e11f476c949926e1070e7128e1505ce387a0dfc1b9212e008c8e6847d1e2e4eb4792418f8a7a4fb2011c1b9004601746058251007201840c782a9035a1ba20c7c023037247346d68daf212e36a4202823b04c2063a0d6c25105ca0a9c15494d6831f47346d685c31b62278c36587cd0f96428489385e91d0e1554935845d223105be023807308fa101499e818f253a1f343e5829f01ce1cac3da84f924ce10cc077816e80bb06b416c8e17037e06e48e68eed00c2321402e8023017a0b5c768802b04d2425c0e18b2a85d70934170c6930d1e16ea16cc1b9212e0b640df802908fa2c3c16dcc4f1e290b660dc9097037e28640dc847d005201ec8e682d91e2d06b677581b900ba013401c806105b648e4811824d0afe015c824810b0226139c27481ad283648fc1ee82bc85b706e40df82db212e11f4170802b161e313c171d0971e290b8676c802916223b8216dc1b9239a3c7216cc7210f9a518424c405d837e06e402e82d905d63bba16cc1bf05b2017416d81b9212e0b842f08023017a0b8ca1c824d0afe48e4274924085c34ef4173871f137e387a16dc05d037e06e401c82db059a3b7a16dc1b9212e0b8202ec1b905b606fc16c81b9060e425c02e91cd1c464e048084307a39a3c8a00cc0190a650bd600c8aea81eb006407a40fd803203f2179c01918050bc600c8cd285df006487842ed80321ada16fc019207d009e00c802685b30b6416f8eef037206fc175d0971dd20b9c76882e980720b362bf82cc85cf170c038802b04d24a5c863871f0e424bd497c42df837206fc16c909714323c7c78a802905bd0b8e84b8a191db207b477042df8b8601c423e8b0f05be4d7a170cf1900562c4479342dfa18e276c38f42d9837e06e416c804d212e160c78b857f049a412491c8101095243ac4f042d985b20b6e8e68eec85b3425c8e68f231dba3c5c9de87210f9a278c79242d78afe175c1269023287244648548d6f2456116c22e839306ca0eb48b282c5a37a1bac36142c3a7421f3215dc22f048a094c167915523150a961c082a3a936455211dc1ed1b6108561be82b504b507b69e6881513c506e60dc81bf03da092c77b41ed837206fc77b8443105e4f841338ed1006e076c1268198837f008c6d541b9837e06e410a81ed1df1085610a81b9037e02c470c823b1df618c42e78c4d04a23bd4644828700c24b1c38f872b204a0a4c17c83f307f24594144c25122b2092600b8b48847718d411d87cd0baa313477e89e31de908ee31a872104763b4c5ff92c71de9))) (q (q (ReplayFast.packedGroup 6 0x6ba19dc0cb245d0cd623e8fb3088609340d7c031035d0cce199833508fa101498088bd21fe383219ac8bd1ca50cce7268e6f05430934221933d0f9a1eac15090c8820f05ac0448107066601742c18e011bea3614a3291b31b990cce044816b020e01741998df5117a3762199d1b70111041e871810700ba11f48db833b117a394402394651eea53641158ea6820f01748db8ff91cda3ec410e8f8d016e0ccc82787cb08ba1cac083416b81120174a2f8335069e0ba42f0847d080a01840b58c3318264c046c88357806e076c337923b0032450a1a7c08905d20d3a1a9d1cd1bf50bbe1778e00869f0224a2f91b7067f30cc6ec43358112517c6f942e3a1fe3a920b5cc331bb5022602e808905c60cd40b5834a841b0ca470341bd891a06f20b5c16b067e150c1068dc0867f4acc3e687ab281236f20b5ce8500c236f401984430c164acc0b587cd0f56106c2aa833f1b0a11cc2e7862f0dc217fa19fc48d186606f62e7862f260606f219ac2e301120cd419f834ba12e375a19fc443067e41046de433f841a36fa19ac2e31bf60224171833f066a018404793ff1826123c17a433f866a0b8c0448dfb08e636f46fe821d0436525c6e5430f8a0a0c3a19ac33505c637ec04482e327fe375a19ac2e31b0630cc04482e31b7a0cbe10d832d8aaa0c962ea827b29110c3e0ac81ba85df47346ed42e3846a0222152c261265d08868e68f4082d7110c023803329ee4acc012816b0f9a1f2c3d5872b0f6a106420d902525be156c11088271052163a142c5431e85082613e89ca83eb49447dd40ad8a863d92044c05d015a0a94104808903ea0a14921804722ae3662142c209011202b414282a503ea36f4023847d05c601741928dd700c214fc23e84990f960e043959025044e0a4c22d833f22310b8e02e91570a7e363c13284990d9e1f3487b90a11b3e466c22987f083eb02b402e8285054a0824044806103ea0b8c177805d008e455c0308d99185e00e40c082fa85df11f49cf87cd0f961cac933902502ca0a4c6fe804722ae01cca3280e7181e363c27b803907020604a7242e3864a375a161c26d07024e1a0fac209011236f20f3cdbb0b863084612804700e6101459f9037053a1fb402f87d922461cb49c585590abe07d40f386a501ce0634008426f93c6380a113d267204a059414981378e8204da096d13704ba0adc1598226815b08240448285054a04b405682c31aee11f4177826f248635e2137c05d0a7e126413287cd21ee42840a482e308a609ba177cc070072017429f80611b0e060417d82ef1af10bee1c0826d24d609740d6903285df4d9c3e690a10b860994171d19b1b110b0e02e8d7308fa13f409f853f09321f3487b826f8fe23622056c209011202b4124c0b11b9502b6026812d00720a941428209011201740308249015a359c13740ad8a7e36f41328dfd185e02b2124c05d054a14fc142847d09321f343a5804d0412022412486cf058641848a042c38a7e11f424c87d50ec201348a0816503460fb46cf42498a7e11f424c87cd214243dc2028249027e13f498087f11c0909266ce8d8d0b8609948cd8d9e825b0a941428209011201740968d77064a35ea096c209011211e402e82a5050a30cc17d8ddb091a0bbc29f8db508fa02c46e1804d2282059415c848d09321f4c3bc82651826018416182e3057604b40bf8248858714fc23e82c309310bee15282850412022461980b11b8636d413281ed1bb90b8e6c883251b190a9610480891be502b601c8061248e01340589367229a1f4c2aa87792232115c22e82bb219e042c0899143054a02b215dc04d05750a1610480891bf509be8a0817f02fa08920e3c38124d6097404c94dc81130174197832d0112071c13790ff26a611c488c85550696495c74f84a90a7e11f424c82650f9a501409c8d2884df0d2ca0341c781120cb4197826f00ba14fc17190ff26a612a423891190aaa14fc23e828524ae071c70542858a7e126413287cd02925012137c05d0a7e11f417190ff26a612a429f8e09038f04fc069c4fd14510226196805d065e0bec06981c7061e43fc02e82fb008e455c74b805d008e455c01a80b7050a022422e825118c6018419a41c7917a3ca402391571d1a094405b8cab006a018413781c681a701741a7830f21fe034a113d249269d034e132805d0a7e11f424c87cb0e56409414987cd2142011ca32915700e6101475485db04f209640eb8227005e0044069845323363aaa069c02f04ca11f424c87cd0ec643dc202878d145214842f180d2869f011c8ab88bd21fe3a3217dc34f06a643fc17d422b816e08aa1aac0b11ee50bee1928355064a11f42028e3b1c1a02dc128930105f6394a1aac47d080a02a4058804d1d2e4c0485c8f76864b15841924353917a38ac0588f28869f43fc1a389d70a7e11f424c87cd0e9643dc20281491d4a13f48d581b9285a44ac80d85210fe217142e384ad096a2f243ca8d050f390d1e79e8c331c650cb6197805d068e0cb21a5c53f298e331492c942c868f14fc5a98345a1fe3b2a19fd317294908ae142815504550c3e23e939f0f961cac9c690250f6a011c039853f080a110c1928033004a50dc96f855b02821a2c110882709621f9427d880b061e49fa19dc8bd1f790cb6197833b065a0172171d35308e2446401a80a9009a447c03385a505c5) (ReplayFast.packedGroup 6 0x11f40239011053a428c39687332716315439090a101ce1de424c807d22461abc16893c30dee19940cd422184b608847b3425b88fa099c84b8f5d01ca3daa0f3c1e7070908ee2e1813108fa10a46bd8dd120220a74399872b27161de43e582d109321bfc6ee41e7a12e0e140f38429297202220bdc2b502f6027a0f3c08300da04c40f3823b239a37d211dc429011201b4098823f239a0bbc808872b0f9609ba0f3c1310bc208ec6fb81e71b0108ee23e826501ca04c46c4847d04ca03942028073008e08ec2e190370e5a1cac85087cb0bda081c9b3423b82623812065c0391ace11b42468423084a131c2b684be80db08ec065806d08fa10a412d828119be3ca471d81bd1eea4a5c39087cd050a347402e4285850238ec66f8ccf06d90a06098847d085204bc8fd805d050252b49de428180c206f479f94a7050a2c3a12dc0cb0476096c7b8842919be01b471d8ccf06da01740a5847d1e5200ac140425b80da032c11d813108fa10a412d8faf05da017429f814b294e4fb2176ccf519f20db212dce4d1c564ef439087cd2862395211dd097019601b412d836f02ae3e442e7862f244e11bc2bb8b1f084a005c11d8e4319c2123417691bc86df01b4065825b239a3fcc214847d04b60dbc9de87210f9a0e3c02e8263282d0e3e8e694b91cda50c473d436fa39a3d6c71a94b906d5096e12d8f8b08fa0dbc21494f300b90dbea5c8e4106de38a21c5c14727d9096e23e842904b600ac587838b064601721c5d4b91cd6099c23e80e5297239da12dc26708fa10a41c5805d282e00a412d8b0e8717099c23e94b91c62039471c40cb885202240368131019635ec6088c1306db02bc8fe825329fd0d2e0988dca847f4734a5c8d84819710a404481312972360a041c1311b7901b60419097069601b47b990970852032c02e8f3d0056098c1138fba8197055c84b810f0a8a2d0c7db85cf0c5e0d8a036c083212e3dcc1a58083212e35942f0808f026211f4214823f00ba018405e836d277a00ac393871f161e1de43959267032e0b54117938500da44c4089810b0dde032a1b6cf430a860db211fc34b08fa020c84b8d65008e01cc202838b277a00ac393871f0e462c3c3bc872b0e760254933829502ca00ac0a08545212e33dc0af90d321063a9421c83e701820b541199173047e185a1c5d0971e790d2e1a58082870b04c46eb436388e61514370815f23b217fa1a5c1310695079600b806a81974c948b290ae8107020c0658faf1f1647340f28ff2844f150c59541e59eb200ac23e8b0f0a76011c9de871f0e56025414987230e761c9c3bc88190262473459f803900e610142148d5b1aae17642ee8ff7064601740878363095246f41138ec308720304386911101c617c40f2870505a90e0e0a3802904b64fb21b1d0a927920d8a1b6c0291655020e041836d01950de623e836fa52e1c843e694311f290db623e835fa75a3e52041c0cb01060d7c065808308fa4eb47a1435f86d23eea041c08306bd0daea60805c86bf473423e835f20020da6131802b06cf14f4595435fa39a4eb47b4408388fa099c0728083052640943968721252e3d92041c42908fa099ca0b805d01ca0d7c29d8f65277a00ac38f8047021e2d0c395926702ca01cc20285db28aa17741b28ecf02a2020a1b2c4fd253203041b98e88844f14241134363807242a421184f50b4653c21afcb0f00563d921aec02b0633098c59540cb8262372c0988df3019604c41a98dd6819704c423e80cb1bae03941328dbc81cb14f424c87cd167614742aa80e4819704c46ff408381060e248de8039084642a422d80cb0af5001613288110f1e0c642af823300090d3e015818f1f290cee1338c5e86671b842814131867610a40ae83328197032c098433b80ee10a40838024844f0e24113433595323912199c0772226022205cc0b926f90a8605c8c7c851314fc02e426b816a30aa083c035020d062605a91d282df062c0b74107816a4dfa042c33f1c0237646e6821d1b09009604482e900ba041c0448025010a11f49cf917d031206be2218dd68313062404780bd0f961cac23e938d0f6a093429f92df00da281c4ef84eb09ce282c83d8a04831347740c44107811200946f98085820e017404290e300ba041c13584430a7e11f40d7849884d7041c02e847d24f622f40d7c7cd0e9611f420281af272206e20d7d10b1c1a05ae2ed91c4820f041c871806102d6110c1268cf10076441c15982b7249219bc97e416b808e4e9494e4107a1c6018408384431c9a33c40794107820e09340d74107a2163932042c47d29de500a012c08900ba05ac083808500c20ba4144826b06660cd429f93670f961cac9338165204a0a4c23e938d0b861f4c411851300e61f3407384fb09ee1ed43d5804722ae0b0c0238d911812110c012917b25be162c15043358a7e4d9c3e5872b204a0a4c023946522ae48ec6c74333917a376a135c04700e6309c6fb8dd50886087417e929d1b921f343e582930f56039c39587b504d6076c8bd84f7198a4b7c4d885550afa15bc6cb84cb082e0cec32c42899b02062645e8d7a810b01748718333008e062429f9157051251949b387cb0e56409414988bd010a43fc74b42a189623322144c333008e06248ab88bd05110626199833505420d3c7b880b703110d3e808872b0f9603fc7da41af88fa)) (q (ReplayFast.packedGroup 6 0x484933418d8a7a37fa059c1311b05022613880b280230044214818d22e202220c6c011031a110c660418d831a07ac12d909729e611f41c1425ba16611f439087cd29663d0a101d1cd1ec104261288039017604220e1c5a50c01063612d801104060634015847d0852097c8b8805d243e1d3c13482c10cae473401c8d5f1d8a06040e182fa84bf06340f5825f08fa505a137d4b32005097e015807b0e421f3423e94b31fed096e008818d1f5e00ac23e842922e21d3c02e4221a9560172107c7210f9a0c1a101c0110162080c8e68011031a079c107802b08fa1d3a107ce6d252e11f439087cd296639c2101c18d002207ac058820f04060b0432b8c431ca6086e128863504e20ab48f194fd05f2007400b83d31691083e01580b11c9a052c0678e5484070b0419e92970e421f34058847d03f752cc72a41eb8022079e21481ada2e20172059c0b325c106360c6801103ce09a41308061085201740f59097035a07ec239833283f709a467e81c2835b00ac90f826904c210a40d68635287506b61308cfd1d4e09447039389002a06b489941eba12e520c0588e5083cf425c015807b031a10a402e87210f9a11f4a5541dd8baa0d8a0c6d1710021046631982c10cae094401c90c11035027e21c93ec80db110c036401f8a8a13b2008c01f00220d2a036cf950a7a4baa008c09f003e00440368443031a20f4797409f802201b40168071003e110c23e84051e660294714941d22be4ab417e8ca7013e17943e694911e5d027e130915f008e01c4221847d080a4ab417e929d0bca1f343e582930f1a1cac9c4926702323a2a008c06d0022457ca0e8047005a01c4221809e802301b4008842914760172008c011003e01b40c6844303ba079c41e8cdf19b60db472041e7907a3e3a0eec18d08864f8495682610aaa07dc12d8f95252a39020c6c443041d00460368443105e007c20983350022507204fc47d16ae034412f40118826110c417833522be011c0168071080a086ca0781eb0f5600440689362810700c40ee401f803e027c041401f80da086c0f381f704c2007c13782fd0f961ed4395847d088600cc653855b0aaa0634214809f011204c40fd8203204a499c8f792df052a1c4c2c741fb8886096a0f3c01f00da0bf43e587b50e561f4c3bc87cd0ec6110c019821b0ab6063420281e700e6011c812926723de4b7c0a08293052a0a6434580ef0b1e20343c7823305aa0d340fd81d7160d079e00f826f00da10a404f808905fa1f4c3bc847d088600cc6538131050202bc11081e6850311f42218ca70262080a00fc26f00da0bf43e687ab0886027c2098131003d09be036821b0aaa110c94f809f064a04c46fd418d80da110c94f8033013e04c410e821b0aaa04f40c6826103ee10a4044847d0886329c09883250406096e05794ff13ee094c12283210f06190c9e991bb21c1080e2598d80831b04c4036809f08864a7c10e813d085202240c6847d06021f4c3bc84430066329c10e813103ce080c0578221a9fe28244f2822f0b6617e416a8a0b0e062832101d2951b01079e2598df8831b04c4036809f08864a7c10e832f027b02946c2409f813e11f40368443005a0cec2098429031a079c110826104de0ce412d805d25d23d7471885cf057249ac749813d040509be23e8443005a0cec0ee425b88fa01b4221802d0676027c0c681e700e2101410192ad05fa329c3e687d30f561fec12d866b02ae0a04137851b0a2249fc2a585670ffe20042e688390d5a1c2438583590d3509be7ae8cbd04dd0a0608784a90a76145c2778f5d04df0db4718425b94423d7a110d3e100d9079e0168a5a831b027c0368443031a083c23e8443005a0cec209833903bb110c23e82fd0f961cac3da902523de0a540ee418d88fa01b4221802d14a9027e23e806d088600b462f826306021f4c3fd8ca7255a080c10e833b00e2104c19c804b013e06320cdc14700b90636335806d088611f42028f590956145c28d851124fe0ef434486870e12332a04fc21d08fa110c016833b0826317c1318339194e12a49568555040604e4130903480db027c1a5819b013e01b40c681e71e6a47347cb83791f1d063604f8f310336079c04f91cd044206347c6422185ce3e2a0f3d0970337027c7b9418da58e1c843e6830a813f079c0cd93bd0e421f3411093670a761c7c3959011031a10a412d809f00ba03fc7dd409f821e2d0c67a812f015e53fc1178253048a4134858809e84b74ef439087cd1f5e278c7dd409f8526027a110c18d00da3ee20c6c1e7033601b41109097277a1c843e6826308fa1c7c3959011085247340c6825b1cda52e402e80ff1ff5096e4f1941700ba473401c94151cf50636131847d277a1c9c40c921b0aaa42a4254855f0ab2448c202871f00e24bec35488230b86144c17391cd00721c843e693670e564044391873b0ef210a412d805d04c600ac0388147031a444406f80412175096e13194151ce218dc38286f705aa45ac307422183ce066c03690971fea11f49de87210f9a50c4801419b9e7a079c03682210336425c23e842904b601748e694c11eb5096ea5c91cd1c6a3d6c808872b0f96278c7b4419b8852099c0cd825b00ba4ce42aa923284b74ce487d8555087248c20cdc26708fa10a40cd805d282e3d620cdd4b901ce099c71881ed1c71039e2e1826700e2) (q (ReplayFast.packedGroup 6 0x2ce70e8a471c1d009605490508023009421480110359007e2bf8d6e8023004401291b3021a0044012801f0166092c23e80292166487c38f87210e561f3481294b3052648ec755410d802200948d98025003e02cc12580b108fa42cc39087cd03f500960088037059a0092073c24d021e03441948242804b007c008842901ce00940868cdf199e053421c814703323dc2086c10d01ce02cc00f80110852099c0cd843921221c7c395926702ca51ea012c10d008e039c0088037049a0092086c12f01ce007c0088131031e51a46218c3f021a10e20c7c0e7003e10a40cd4131803e0044098875528d20534726412f81ce02cc2f0801f002211f42148443005a029419d8cdf1876053421c814703323902073c01f025e457c0738f72827b043c2a281af01a1039e059812f003e457c008824d0bc200dc23e842901ce099c03e871f0e421cac3e692670932059429d813d0442063c67f8d01021e41240288637022e1a8497e81af82be0fd40e8418f802202cc23e801f04ce01f439087cd0932457c29d810f168633d4042413d825e007c01480b3003e457c7dd8b111f5d04be008801f08fa10a40d7812f039251a4014805d1a4e01e2097c1af0886063c008813d28d204ba09ec0b308fa007c133807d0e421f340d78443002210a402e94b31caa00a4133807d0e421f3424c87230e761c9c3bc8819049a00dc02690bb0396486c2aa86bd0279072e133807d0e421f34a5991dd1f7d063e00f801108fa06bc22181cb28d23934014818f1ca9072e0d784430166007c23e842900ba072ca608f708397099c03e9417041d06be9a8801e8333043402e40b385da02ca0b7ca17159d02ce05982711f6d0436a2280d1849a00dc087904925fa01441fd831d021902ce008824d002200dc00f81db033102162ed824d006e19bc89c937b06fa4594159941a80cb093431795090bae15e41708037051a2924109801319664a3c18f86d700d6196427184e9094d009600f802d088601c4008847d080a4c1465381990f9a0344943401f82de02140e5813103ce004412381af0582007c059804700e60194012850b0022078c23e8405267a45d494e87cb0e561ed4662938d25be47bc24f860d099a1f943f0876d0f8208dc3598b3d07be2cda0f3c011026209340d7801f031602cc0478131017a011c0e5801103c611f499e822d13be1f2c6e182370e561ed4985876924ce2aac96f408580220094098808517fe37ea042c065002204c48db8084839701940f340b3816605be1428024827b076c01340b38262360c09880b31bae178461940b382620cfc00f818b00c200940088065085215e412682e108e61b841468a49007e07649f88cb3063e174c2e88b2d1066167c253852f09be16ea036c473287d01960128285026206bc032804700d90196008917d00ca04c411d8d7a80cb019405280b280cb004410e8024807f0a34a444025803e062c2148024803f007c008917d02dd007e214805d007e019409e82fd0f96110c3da92df099611f400f413d83960e12032c13d0bc2072c01f816f08520174008813100ca35ec17e87cb0f6a110c173413d826200440b781cb027a00fc10ec4730af20a348df41cb850a00fa036c01101064a7201fc21d02de0044098803f00da375417e87cb0e564094041c29315fd01b601f821d0262020c0e5806d1b85072e098816f002211f42ed828108863774a1887cb0e56072c8124281826200440b785db008e182c23e929d092e0a4c14a87cd0f9641643d5872b0f6a098493392df23de0a0459d90270a390a065108ddc83970a4c9bd4083807e0874023816f002204c40418dcd1b8615e4317824d088616e40e58f94810704c41388dd902de182c00881e3010500fe10e81311be604c423e803f0526409439587cb047f50c46ff403f802200fc2bf842508ba4dea11dd1dd002104f609e8dd8843b05bc214805d002204c423e821d047600dc126810f00d608fc14082971af50a06126857f0026362413080e4847f0044098803708520174087824d00d601040b7823f1b0a35ec2bc862f088616e46c481cb8b12072a11dc16f002210a402e813104761784a5c8064847705bc214805d002204c411f91db00cb02946088c1300c908766138c2300ca36020b7c16f03cf04c46fe416f83ce09c4214805d02620a040b78dcb00220934142821d0b8604c417784431af630446099011021e08ec396904904c2428400e8051009e004c9e283490aaa0fd41be85e90d8a4caa177c13108fa125c3e5872b0f6a40446bd82e7802211f40879049008210cc265801fa61612a400f421d802204c46e68d85043a456c6ec416f826205bc2218dd705020b9c09880110afe09341778dc9021e4124009826103da3e52177c011050204c4173824d0afe0bbc6c09011053a1ccc411944d03490bbe008828105ce09342bf803f0b8611f420282ef00e64044396872b21421f2c24c82072402448a177c0110afe0934098810f2092004c13081ed1b110b9e098847d1bea37346c290110e561f2ca188e0282df04c414082e705da0bbc6e4816f1af10bbe99e87cb0e561f343d58131202236045108d7a85db0ba400842e7826236140238dcd045a3612142d15b00210a06a348010842308441cb8c7484e346dc008425f8baa096a050d07d0142188a12dc27b24d507ae1f282bc8243) (ReplayFast.packedGroup 6 0x84ca388d98859b004414e80330092098c1b4941f277a0c647e5822f0e4e08ec3bc801705a21bfc13d81ad0dda2e120cfc03308fe17840ab821b19c23e2c6e58b2b04c24fb40a2819f1d3d0b2e23f85e102ae36f47ac8cc3005a14f49f6814504263a52163cf931ec637f47fa83691ce9088e1089171009242dc9b784990f9a1c847b98dd7277a3cf2109c27b033d07f67bb8ddb1ca63ecc1b48f4083770f7c9f781fc833f05440cf81ba84230844024821318ea416c1ed822304ee31d42bc93728423084410942ad889a32b4a7d948e853f0a047e140fd802a03f200fc24d003d0a5e23e909a835b177c0d640238852008a147c031148d040e1398102851b0b1c5a64285960a0bd2125c073109d01268db804883a710e412540f5968603d40e942818a7a3f2a138cddf0a7a378212dc05d1dfd092e6f081431b25091e4f889f30dea27d2121cfd11bd248347d140fd894a03f426b423b80a641aa11bc237045a51fc7864237831e3faa116c54305b508865728af50e0e2b4210ec4391465086e7c5853d1f090796a2b8eea838b47140b141bd833a3e9a0cdc17f0579063e19181c483130eec1dc836120d9048e2aa920c81870a1c0944049a56a066c95a80c300923d22061c12313fe4ad4061412d8a7e063a061c123043601740c485e102ae012409680c3037a3f2a061d3bd0e4a1d7c02685cf0a7e052c317945102ca068408080c304f60794186412d825a048a10dd1fb0245072688b90d6831301246f1412d809202c47be4123a56a048a093c53f1cd5048e0cd80491cb2048c01a8d0302460624317805d0092078c2a38323030608845914123831217840ab8049024638b46be8127017a38f4131821c824701240c4805d0bc2055c8e6862f0b9e086c6588db71e6e049c05e827b0a7207240968f471d1e0dcc091421b8bc2055c317821b024e02f41164123a5ca424c091422d84f601247be826313dd08860b38eb08437012402e85e102ae18bc2e78c1b043602f413d85390392378438b8d92843b38f402e862f028e397c1f68a0313de0e944e2420f844e3f420fdcc73286107e629f816728ed07de68b871718cd03ae2408f7b01d63a62094c4b3025248320c4d1d5256a06220e1d1870fea47a20dfd08f1cc10676259873e833701247e141898c5e06242e785e102ae043c2a28b4306c5062602481891f8505b60a2840300e600ac64084b32356030489580df089205b40cd80e306a21efc022936c831301240c491cd0bc2055c6f181bf038632c47168f47090207dc961819d1d1d07de39087cd28623d320e1c0490312378c0e18fca83cf42f416841c3838638f472f93bd0a7a1c843e6909b0931076696194730e49070e7be83691fad06fe7248f371f3a3db41b48fa2835b09ec0df419f8a12524a0cec27b25ee07620cdc4b30066423c03f871f0e461cec8884129a5a21492024c129009106261fe82870c620ab4a7e93bf20de43d431285a5239104a61608657024f18c412890c1043501962c086588093019402440c3891a173c15c87fd04f6189c926901f03850196032862f0022030c6f640e9852214e2061c27d2875019603280490186173c31780e904c214e2074c0110a8a043c5a180e9005218bc2e791f30f660d8a074c62f0b9e311c1b140c3a3f601960618011160a01947a840c3835a4ef438f872b009200447868d3f037a398c187819e809300440248fde80af0134126803700ae506a059d153283501260088f85009204a406192c70e3e1cac81282930052011c03885cf0022101405980e904c60d94750827b033903a6014804700e2173c202905b1e723a440ce826106c9030e008804902524b1c38f872b204a0a4c39290430e461cec2428047029a483439484b3009601c42f0860b080a02cc074855b0ac6444406180c118da1cbc0f387c881d3004482d8f508167012409492c70e3e1cac81282930b9e096a024c0111f0a012400891cd1f4d012609492c70e4a410c391873b0e3e18bc2e78011009648348db8f5104c606240598049091a066c870872f024e31aa024c4b3203200a40a68071080a312470784fd018220c4a38912b2222038c06f80e90796012418b93e883371234981836c81670624963872520861c8c39d871f203200a4008819b096602ca0cdc01100524b1c38f90190e461cec392904304c61cbc0cd8e87053e20c20cdc4b3148e3aea0c4d20d0aaa00440cd818883cf1a9c291419b8982311a0c4c62f0b9e398c15c848d260631dc313817d02fe166c3e381f8825304a40088fde825304a40cd80350312004401a81e303ee4734023848503ce3a84a6c8ef283ef04e490841e7802211dc397827d096618bc94d91bf0d8a155439f41e3806a036a0d1c3ed0a82068a0ecc27b039646fc28385092111072e0a881ba8393173c13d8381025904a600881291bd627fc7304129802204a44ff8e62825300440e481291afe307c60e8db91b2a28cc1b691cd0022374c25980c1005e371c6d38df107da1504a3894770fee1fcc0b287790e761eb463b80e3230e0a4c0f981f7059504a60088e63002237b40548128839300441478dec835f120c9468e86835b00447c2419f8022331475d419b802237b20ccc3ed0a822f0a0c7c14b278e1c9c39287790ebe04c61f69114825f05f40bf81d922aa08649ea406380c6427a086c3b1033d))))) (q (q (q (ReplayFast.packedGroup 6 0x2d42179c24d20a90bbe0428e6685db053490684b32345087e029821e85b74dc47ad428b8516521426e82db22310b9e00890971bc10b6e22b843a852303545d4428ba7f6115c01c8ce3084d01ae638813500d5087e26a80b283b309941338db8800f001c7ca403b80223df495a8f9329d207d47984007a002001c01d815d1fd6076401d82910516087a166c2cd040e38ca166d4e9055b393c1038fb885230a440ecd097000d02d623880b503b1001e003803b055a3faa165c4a315410ab600892f31fad0a460528fba800f40047f5803b0362001c0cc800705174ad40298e77021e412480182071852375c127c05f1b79081e2ab822f053a099c40985550b7216240d2881f104a1c8439a908683eb00dc126823a8333029405792a710ae110467a82b5056251aa003ca7b27ae00e495a8e77047608bc0038dbd0aae3d8a003c22f090201cc13290030b860a740cc8557138e0b3c6148df3001a1ddc103800683330994240835d093230a402cc7d303321f2a01ecdd7014a360a01dcf9520023fac0d8803d007607d402c40a18b3212242ed80a083eb07d48898f6483eb49440fa8e77049e3eec2b0803300be493c18283090ecd093e95a900283eb09844e541b1843e3faa01ed001007a3c8202fc2650ac2017a01ecfeb00b200ec0fa92b500a600f4127828b049a41240d8847f05221624156939f1fed0ab63e988231cee0a740d24291a632138c2de428b9ec63cf47ac84032851093e13281b1049e14fc6aa8faf136e39aa127c26526ce45343e687d30f96158485087791046393c67989c1224506c673a80819fea1c5c87f8ecc807b3fac02c803b03ea4004805855508e206c495a803d1932388478f824f1db500f623881d9256a4d4c80581b1007a0a2c040826104ca42b47ac8e3302aa1c5c74a40818aaa020429f8d551cd6017c7fa428b80a61364273843f0b4a4152040c55516ee45340408ff502922b920fac05d00223f2c72c81f18e2e06e687f8eb08077016405281f5014a01647f5806103e23edc7d78cf91dee00447cf81b91e7a00ec14582832686167426a81db276506e60088f9f0a7e09949bc8fb926de170c9b387cd21fe09e475288fb03710a1e01a884483e33fac0f88058843f00447eb42158aaa084e132914c83e300f402680a92a024d4c033805d09ce00447e5853f144501667ca8feb200216d46ff8d6b1ada3c840088fd700b202f473b8481282e3fdc0f88fbb26521c9c38f877910461cac95a8185200507c60088fd708da076202ccfeb00223f5c7908dff0b6a029402c8fbb0f4e400c23f9417212e3fda0ecd119290a4fea0ccc0070ef2208c4e0418584ce170c14e84871026155c81b885d2022497c9e18611043e4dac02183d1238d030e016826723624d7a055c089018604a40c28fa71e1a3e141f680ab1e1a08dc2a38fdf17860a440a48ae502aa0ea439786010aaa070a0c2c0c3011204a405581990252030c04480490a8e43fc0ec854308ee0a444c3847f030a0fb45e185d50c0a0ea41c892ff2421061674f8f731f16050c0c241d988ee3fd41488c9b03c639d438b8ecc833304a4061808900923c7c23f80ab011208dc2a3898701123c5411b8ef7025211dc14881e3136a3a1c09c818589fa1fba094cafd030a37b40448f0d01863e141f68fa7046e151c7ef8bc302962b941d28128830b2bf404480c30a8e076402481f108fe061407f87cd0e421eac0cc90b3042506662a1816115ca372c6f98199230e0e941d48d2283e3150c7dc8dfd1fea00b40a582ad27d9076604480c3009236ac78f8eeb1dee11fc0748afd046d05d62a1816718ba03fa0b0c02d019d030e57e925b011208dc0b081751f4e3f7c0618dec8253052c9729045025105d60248089046e151c0b0817508fe06140ec8df303e22b94109c1491be507c61438b7704a21f145a28dbd03e203fc108d0a7230d0766044823702c201240ba847f030a027e016809e830b375ca608fae82eb3ee46fe8ff5018700b40a5928d0e4a410c0614161811208dc0248dab1e3e3c3478a847f26e102ae370832b01561a3c19b83430d220ffc5e24125805a46e2081c4411a5503a6969811c815711cc07486e102c20a44231818505e6180204fc147019d022657e812502ea049404f8fa71fbe3aec3978fdf009202ac6f6802d028a02247c285d504f60854379810303b23d44131807f170a1c9437b903a83b302ac6f68c7506e62a3c9614103815637b40448f8502063d4413191ca820702ac6f6814518ea0dcc96a409f824a0124055809f1be6375c6fe80ab1b3214f44f194790f99027e09280490422084c01681d908fe027c081853d1eb2098c13d80af13dd040e58993ed1d2a05147ac409f802217840ab809f02060a7a04fc47f005a027a0ecc0491fea3b3429e81d884274dbc85b93711f5d0846092821108fe02247c58f7304363a7c016814527d90846092804901123e4a0cfcae710ad04960cf812523aa37b2092c19f1a7e08447a880491fd245c47c28e63053a34f47d38d411a86098ca0f932904661c9c38f8afd042609ec3bc872b20323f7c75d8b4f05a240dc397814527de0fa400493d9170a04943ca8c7e833f475457e819e8447057c2a2843c833f08448b8804904460b1c23f82cb033e390c6c18e6b0a7a2c4a0cfc5e102ae067c1668df3185e14f44f187cd21ee) (ReplayFast.packedGroup 6 0xec13581b101ca023401d94b90022379472d93af1f9903960468fc50076425c01d826b011a3f8401d80e51bde52e473292c70e3e1cac812901105262bfc7f640e5811a3f8401d8f5301ab37bc015826300e21014a5c8e65008e4ef438f872b204a499c808829302ca3fb42ed8365010e3af2046c03b05d200ec135803b212e00ec0728a7b03620354046821b1b9605160a28f2f1c5212049b8414584d200ac5958e4281cb0354046830b01aa0234184803b297206c406a808d04d200ac0088e3d06ce3dea06ac08d1f09028601c80111bc2305c60d81ed01aa42fc6f3408d814236f4050803b212e52e404681b104ca03d40728df281eb12046c140d5802203942408d7c814300ec84b808d036202847ac82670125028684b94b9021e00ac58880a1285e08bc7358557256a3fd2050c011212e3f2a049c0d7230a12a439390a9103215548d2408d83b206c401d810f212e02345338b611fbe1b2c5eb83b1075a0a44569408d8076425c7ef81b103b21b2c04680930a7602840a8872f208e37b2050c10f014253fa049c10f012600eca7f8253021e483c028934f007228b41d8839d07520ecc07a8256812708340ea408d8362076401d86cb021e104c22587b90f7e1e443a3808d012603540e094c281ab1b2c087820d066e062c5728a3d15a206d41f593db14f1024e5368b83066603540a28bb4811b06c40ec803b0d96043c04981850a76043c19b808c830b0ec41d481ab14a22c345af83eb0d71023684b820d15360884568839b011a0fa456390790dc5024e536833715ee0cbc0d583eb0d722c9201dc107012600ec7c84171986600dc08782f300d7004471e403b81263dcc0498dcb00d600ec049c09302e200dc087806b05e605ca0b8c0931f6e024c6fd8093186601ac0d88173256a39cc240817116263d820b8c53b0a7a3fcc7b08fff02be098c9de829d0e4e1c7c3bc872b02e105ce0088fd282e3079c92f40938126375c035809302e2056c0cc8e4e82e3023c0ad92b50559056e0088f9e8127024c035810f02b6014c95a9049007a36f4614805f1bf9034e0088d931bc209c40e984b301a5056e049813500d5024e0d8806b04ce4ca439187ad0e4e2064619810f0126014c95a9049059a0b1c5948f62812701ac0088c331cb2043c133806b26521c7c39580110362043401684811656081c29d8b4302b600dc824824d0082024c0b2817102be04f4180855528b505c668980851f9d056e133806b005a06c459593290e461eb4393881900220a7c5948f48826b00446f1410d805a2c4206bc14d0d9646140b8872508a64c6a035cf85020e01aa050c9b3138a035406b89f9026a2852035c06b014207bc73240a180d602840d8810d02b6099c0af8545188e312c72581730d8a44f42548185235a2b94a7387051c5e2b441fa80d0830b44f42548545288e117459891c51c5d05ce0168c4b188e057c2a28301218e15842e182ef1c5d054e2b08300821b01ac0508267036204340a9815b814a3e9a0a9ce4b1cc2383c8d6830d0d9613f451c9184821b043c0d88151021a02940578fa502e60732086cc471896392c0df856101ce38ba050c2411afd01ae7f38153036237b408780a10a1615140af806b021a06f417a406b821e15140af80530a0a056c362913d288e117410e838121a6381c8e2870f03660054035825482b714140af854504ce043c8908029041a1c7c86390db03a21cac2e081650702056c04b40a188f2099c02980a10d9634e469a8fa526521c9c38f877910461cac0c287a71fc502861338029218e3e9c2e1845322421c9482182ed01423f8a0cec5c308a60bb42b08d371a763f8c0428f4e82e71b2c10641539fce06740b981531bda0bd621c89c502be3f7a0c8c10f032253fa10ec15104ce26cc4f789c501ae035450a89f90d060e4c1cf84a128fa0752106c20d074e0e8c52882f5153508365368b8315ee03541cf8bb482e7067408781b11fbe15140a9817302be37b40dec6c704ce448421c8727147a2b9454d87790e0a2b4416882d503660e3414c835b14f22b1c190837682e715140af8ded021b099c21c8ae515ee2a6c1d3810d15a2408437f8af882b70a4c3874153833a3f7c0a98dd31f36448438f872b1cfe434a0a9d44502a614140b98c57021e056c60f91530419056ea2281530a0a05cc2a2810f04ce0c042b0815b04190676285810f03623f9c36583390e5e087419a81bd006e3e9c0ce85552092093400e918c837b1cbc7a881bd0ac23e9a0dec6cb03790ce60a881b11fce1b2c19a8337829a37b219ac50b15ee0cd456e84b31f4d0cd64e6867b258905161cf8393178e2efc1e08375028a37b2199caf703822fba197c64915ed0cae0088e56865313f406091ab2256148c06f80e317920d44190c7950e861ae218fc3fb07ea0d2218ec481243906c600391d503610c660088fce83bb120489f41b1800e47340d8810f0a8a2d0c00385e102ae07720d8c1b11f2a001c6ff8053021e412402485e102ae08f40cfc441033d08f67dd81f3805a400c7b28ff71cee4ef418c814d0966483438f872303e61cac39d823c8633507c73b419f815e067a18bc6150c261e1c2a6880b0b210c362598e6086170044795430980223712145d1af00a60a2a183c693087d0c061e7932885fb2624a7542fb8ef2208c395818485f34ea402e42f581aa)) (q (ReplayFast.packedGroup 6 0x1e6060803109fa04fc0e191870e9206545fd401983b631d401b838900320c4c10c91e480ab013c84b8004807717c42f6855508a643f42134005809e473401d81a9021e001412690490afe48e417080132456446406883ad0726116c22e86370bae0b12002c005009e52e403d91cd04d601e4184804f04d6473403d94b9000a01e40088de51b6e099402a4079852e01e47ca8f910436051203cc08d0106004486a4005809e473401d8637009e09ac6f68f8500f63f0c2ed804f239a52e41358089012601e438f87b50e561c9c3b28779005201c43058413080a011c242902524ce05041498299052a05940438f511fbe1cbc06a80a10f12112c2e285c7064e4b7c8f780ef0b1e20244068005093a035c7f540a18f72201c20287b50c16013c8e6826b0e5e03543c485c50b1e10dc34680ef0f0a08cc16a83eb1fd5024e7328e61012639a2041c01126e22c4c7a3407b809e00e401d823b00d716a42d790cd08ae4462031c5831b6d01560088de901423792027c06b00f60154057804f00c6020c7ca821b28b202d424987cd0f5628847c5408382a2015602a806b809e3dca02ac107009e015403d810f00d611cc370815f0a8a14d45a18461050901ae6e58f95009200b4035821b1f26020c23f93711c81020e24093ed02da10e2035c06b090200449d68f7a80ab01540278011010603946e2408380aa020c008810f0a8a2d0c01d804f035200b40629049027a039c020816508720c740b840c58a8a057c0728f2b1efe09a40a94083809e372c0878055009e020c01b82f3002238f47bd848106bd020e02a804f1e62004401d80831efe18247bd4055809e38fc6e3805501890396041803a80ab057c016804f19ae00ec0d4810f0a8a01547968037209204f407382f30082059421c83411ef101567c381cf00a903160278f831f0e371c71f8cd7007606a408780c51e5a00dc0a682f301ce4b047bc8e9b0e4a12149068cc720860672062c04f1f0e073c134908e816b110c7be407b809e3e1202ac2690601013e02a803b009e46dc31b404f80aa013c01d81a915fe0adc08785451686034202ac055015e02d202ac04f00aa039401d810f0a8a2d0c0d48223009e0154072810f0a8a2d0c247828480ab015403d8fa700ab015405ac04f00c71514087803b0352057c8fb81d507ea53fc0c880fb213d015695a8055002201247e9804f00c615140af805500220574024818b1bc600440168ca526be0c0438f87230e4215842ae872b20321cec3e68e2d1d1e4c3421c80c1082a038c06f8351018a465418d4055809e05740248055011307640c28dee80ab01247f3815d0a8a057c02a8dec80c715140af85db009200ec0d485051c0e51141c080150036008407e870f0566018c9c2941a80ab0c042b08f50809f041c027803b0352067c044815b00a902260278151009e0294024805501120134656810f209237cc046c0111fa23d1c1408b128113013c0a8804f014a015404480491bfa37fc0468de28113013c0a88055009e029402487e9002243549b8404f80aa013c0448dd51c9a02d408691b71f6a3cec85b835c821b3ecc6758cef1f6e034e0d591208113013c6eb804f1c9e015402780b50902034c029810f2092022411e40d380224eb47d14089811207f205ac04f00aa01ee00892b51f3d013e0278df3009e39ac08691b700aa0434069804f00f6012c7fa80b504c63d6205ac29d090200b4008932916561c9c38f877910461cac6ac8f59016a0b449e1903704620fa437f8043062d043607280d3805a0154008804f00924ad472b8fcd1fa212041408b0e809f013c02a80d30092043442d823f0f9a43dc0c6947102da3662086c04f00aa034c024885b002235f46f38de90a7a50c43e687cb21ee1caca38925f1462364a069c03b0c6e013c02a803b029e4ad400881a9183635f42408de901ce034a027c04f236e013c02a807b0a7a03b625980ec80f701240f9404f8076020c02780550022396c0868e5e809f05dc02a804f0075014613381ab00f5013e1268037090200b40d4810f209200740208051009e4dc40a6920d0a7648742aa8b4302ca463418f908282ef015401d808300224ebc1218fdb0ac23d320a7c011256a37946be8de91b6e12042b082651675039631b803a81074ad431b4055820e3e9c01d8083014a17540bd80af0352043ca7f934f0b6616bc13d825d00aa1a54321864d290101561298245015e05e402a942727a5020e6f68083236e3f7c07282631ea10396731808300920394214814f02db2a1c0e5825f02ee11849e590cc829f4ca4391873b0e3e40647a88ebb1a8205b2072d3290e461cec38f872b009200b407284b3029a423c0d88fc7206e507c0048045029d06c602481ff1fd1020e01d8637256a06cc0d88fe11cc23f041338083030d06c60d9803b1fd618dc0d481b11a8e02120d8c02d04ce1b2c0d841b39fbe3fac7f381850d9600b40d8d329218e1c94229904305d906ae39382fb0e3d06662aa8d60830b07641318f5282a300ec0d4819e81cb3d1471781ff1ea902d682693ad1eb1022623f93ac807700ec8e6808880f300a49de8079029a3d3a044c03b011206c2046c443252900ee01d808d1f2100ee01d90970362054401d80e5011a02d40fa8a7b030a4ad46fd820306ba2c4c23f8e78830b14f47f94151811a3f9a072c03b212e) (ReplayFast.packedGroup 6 0x15402e803b003e004400390971cad00ee002802f0022015402e8007000238f401d8491010500ee002801100cd00be0008135257a004472c8007801e001c0448000800f003c0028055011e001c03b80bd005e00442408061000200e484b803b04ce007c68b80631e8e09cc0b580f9139e059c7574063805e004484b80070902001402a808f00ee02f401d801f04ce00ac107403b8022001402a8061000233447bd803b05ae3caa01dc14b000a0d3a003c00f005e0044240800500aa0184003803b0a1614fc24c87cd26a6402c254855521fe018c0fb80fe80c700bc38b853f0a160044002827921fe42b40758139280900ee008803900c5001e01780110902001400080391b8a0b9c003939f0f9a43dc850816b029236dc132803b0d9637a2033d0971ef5018e9e08fca805f001402a800f00b9001600093bb03be007400283110072094431990c12835003e95a8000800f1c5c0088d92800b09b41be94fc8003425c0088001000e3f2a000d1cd00220014003800101620154144805d1f023f6400f800f1bcd007e1338082801f02a4238804d00724464034806726a6139c2d78a22800b00440038001000a11fc058805506d5001600080070072001400782d900c5003e00f80b100aa0a2402e94db183630646f28db726ce1f343e5874b06ae364c367800e800b47340038001000a007e05480f0800b02c402a828900ba536c0268dc5183637949b38265229a1f343e987d50aaa43dc39c87790ec24464854845708b612a4a168d9305760e048678101029200bc06f921703410006008801f000e000468b80050622042200fc001000e0cac18c91cd000e00040088d111a2a3f3400f8f7b016a034c6f040b58022345c0308471016a3d1c07fca270ae502d60088d1104ca085a00fc00700ba004492b8de121661c843e680ff1fa100068e68001000e01748b88004800302d4003801100023e0472e8fd909021c5c75a90ff2832379a000c011016a14fc003801f1efe396c9b3829d0f9a1f4c3e587210e721de4395925f206e01040008009251a37940a493530952037c0808193219e08bc169401f802202d429f8007003e041c71e84710022438c88c82151c59041e29f936708fe33ec238801121c644642aa914d04c242b40aa80eb81d60994747401f88fe004405a8007003e38f4a0c8d7c803f062c05a80bd000e041c008801f04c2020c6f141078a7e4d9c3e6872108fe00440839417252e329479541078022371460a8db704ca07b402c40b5816a001c0088e5d2866495c6f340b5800e495c008847f0a7e4dc46f1409380223962035c3f922f1001e8e6810f239a04348e6853f00d6024c00380b526e101ae03591cd021901ae8e68093000e01aca808dfa80d7024c00380b50a7e041c1458499017a1f349a9806b21ee12a4a16854702922b940aa8eca820f4734083810f8126001c7f94107a39a041c086c093000e3c72083d1cd27ae041c05881dd0126001c29f874f00560b6a083c1410126001c1a9409380a650440024007821a0774083809303ca12643e690a1051602f47c58f930bc2402c0358555297a001a049c12d1fea0504086806100a6024c097812d00a60944867810f0aaa4d6c7ac412f825a05046f9412d825a4f5c09e8f1f010609a47b1412d828204340308053025a024e912810f04fe014c050803903b6289c09780930b0904b608681dd025a53040298251219e043c2aa814504d23b6a0a2c14d2461050605b900b290a4d4a09ec28b016e37f2096c12d027904be02980a1025d04f614580b71b5504b608681dd273e1f34850812c825f47fc12c82a92962492416e90ce825b014c1458251016e433c0878555297a37fa087c0532331020e9e387210f9a14fc24c844d089e020a086c10700a602840589501050616243f5810d1b963e4c05881e509321f34390929700e2178400385470fa6208c85080610b86184417e8eeb1f163cc414984fd278e52f486b8e9f04c2155409741078582041c09e82c1020e04b40ee85e120164d4c03585550952001c116914d021e09948718f58825b041c160812d027b02f4145412d820e077416085e120164d4c2aa84a900d6001c1168ff5021f2cec365943104c21f3485690f725cd01ae9a9900b00a601ac2d090cf09ba4c62083c2c10bc2014c2459501021a001c083847f291e32b478f82670259041e2f082c1021a001c11684990f9a1c848909501020e37ca086c2832686014c2d4810c820f0a0c2c493432a02018402980a1294212643e98823021e09940838dfd0b86184414990d702ca36f493083571b31043ea8094a105820a0c9a185e100a6043c0f6914d000e15542d4942a821f54046fe410d8b4250aa083c0530142368442583570199020e01c93c702964bba03ac38121bd003e23f85c300ea406c0418169001d03f671085431ced039e36280e681f71104245828481df4ddc03d40e78baa4d92072c0491bf9035e344868b0c2903560a381611f29034631a81291bfd031631a81291b1102d623f8ffe815f1c843e6826e81431a54183409388ba4b62046c50b26e214f40c74089802201247e940879c46012471240838b8613f423f936729d61f343e58409080e43dc8c1852120c61b34364923480f72c1413d85d504be0e0412e802103be078415f944106860cc41f08a2f1a92116c36e948b0c0d))) (q (q (ReplayFast.packedGroup 6 0x1e650c8eea80cf00ec0028481008a001c31a8077000204a40468f1a808b520c00340438076001c02f804b000a012476f8c8300ce3b4450c829d023a1c9c38f87790e564f0c16882cf24be40dc1e28043008a513a033c005007601dc00380010c6a04a4770405f800a016a01dc005007600f411a805b000e01240478f1508ee00d4240807304fa484409c80ef1d0e08dc27e8239268d016e0008ef6807b00146d5403b800a001c92d80010c6a04a46d84007807630cc0038e73007a0b0402a803b00b601dc21080070022017c9d48fd280bf017c02d8007007a01e495a8067277a098c1ae87270e3e1de439580611ffd01e602f803b00b600b4003803d002232941138fda80cf001c7b0405b80b600ec61980071ce5016e02f806700b6001c01d8ff303f20d12033c23500b5017e01e82c100aa001c78e405782ce487201ec057007a017c95a81470076001c7ff81612001017e003817280af001c7c8803d007630cc00380671b0a015c01a80b7045614fc70881e900bd019e008803b000e016c01a80b7041608ac03381f913ba3aca033c9dd1f99017e4ee8e5a80b7001c6fd40579b0a11d4736403d800e3c748b8800700aa3bb201dc0011f6e001e000800700ee00f401d8c33000a004402b82c10842016c9d4834729d24cea02dc05700b6001c01d8b2f0e4a1d7c0028077058210840088c33007a017c71694390202051c72f83ed0a86069a02fc01100cd015e003805b00760014619803d00ee017c03c93a900ae02f203cc0111c7a01e48be8e5c80f3051c00881611cbd017e04092b5007630cc003805b002200f404180790ac2017c73e4083800e00ec01e800129d20d1a040c00700b6004401d8c33007a38b4033c5611cbe017e94b87210f9a1c9c40c935d2965016e003803b000a30cc01e807700ba016c70b8421165e1c9c95a93a9103238949278e1480b7001c01d800500ba30cc01e805b00ae385202dc00500ba014c3d394e91c4900ee0408007007a017c02d804d00761e9c14185890002019c7dc40818002017c16080551ded019e2e1847f0022099c01490b3028e04448638727019e208c22381a50c1e1ee414d8ad480bf00f4000835500b70004727403d800e01dc0478481007a0b0402a80bd00b6017c0168b0f00ce4ea400891f880cf023c03b82c100aa02f417c405b80ce4ad4003803d00be2cbc38f872b0e4e1de4240802d161e099c02d822700c2400a02dc067256a00f402f82c100b5019e003803d04ce120402f802d161e0b0402a805d044e0a240088b2f0e461eb439388191e9a34b4698856123ce49a406185c50b8e12bc25b86d080c30a7492f819705a1017e01e8007000200a49af805f256a33dc67981ab1f71017e01e8007058201541338011000201741138fa2807b001c0478077007a017c0308055017a4ea2030c05f007a015e02980a100ad017e01e800700c2017c95a806729d23e4a033c0611e61017e02f8061807a001c2408061256a019c04094e9015e4a5a040c067000e0184034c02d0902051c05693ec80cf00f40038061256a45c476d94e91e3d0186003848100c2018c94b87210f9a52cc0008fba80c7000479e4061800245c477b403d80223df4003803b22e20174016801123f20174240838a805f3f5404f8fd6800f001c01e805500c200bc0348063007630cc0494063805e00f402a800700ce0204030806281030184034805c80c7018c034c03500a60284126884b21fe03349048a352836118c1be913a80c700440f88fca80bf00047b9405980aa3baa017c007007a015402c806900be02040318c33024e00440008347005e4cea040c00100ba4ad41438e191c3e3854712856104ca205a034c059000e0044034806318664cea03cd3b71c6d01a6003803d00aa01640318c33006a00041a382a50ac203f48a640638022000472782871f3d017e01e80590002038202cc03d000e016403192b500b6019c0408403090201cc2e1805f093253ac3e690a10f5601a42b09269249e17a42878f8a80d33d6438b940680bf015429f805e80cf08d40034063800e00f402c8481006a00447a48f7d0ac209949e08fd716763f2a02cc48100aa000479e8cf31ee63bdc13280111f3e4ad47dc829d046a3ebc0fd8059273d017e0f28d5500be3d6202dc0551dd6326476d805f1e3d00f600382c10cae02dc01a89dd04a2004468f82f72969001e0008007007a001c02a804f084200446148dcb1bc64ad49d4824f1bf9001e61780111bc6001c02bc03705e60b0432b81db284a4924153805a800f015c0278c331b0603d46de8561000e37cc108939e800f00446f192b51bfa00cc2b08c2d1852062ca468dff093245343e687cb0faa098485087630f561cac3b0921924d21b1425480071b3205649669038800f4e340034057a2e236aa027c0011bad00ee000815a805f1584109401f896601e2007c6430c96161c2db400b827605d2003d27d02ce002c04b81670a8604ec0ba81a1051a036410040058002013c05d800122ba013a000c00f000201240b9800f000a0154030800100ba00bc03b80110076007c003804d0196345c0318f472472015c82482bd03d6066c1eb84e909ce3f4411b822902c605ba031c007000a01540308001005e004402e803b003e099c065848d009a4ef439387250ef21d7c0a3918f02623f42003c02f000a) (ReplayFast.packedGroup 6 0xb2458e406b846a031201ac15907021c3a007c17722fa05ec05b80350582195c31982512062003ca5a82af00d60bfa0bdc135004603442b091870f5e410c25991710206052492e80fc82f3461c3d790430966007c92e805c8117166c045417788ea03120bad165283505ce0b780ba8233046402a4137870204da09fd17d0059042609f94bf0eb6068a083d25d1f2902060408107021203a404f81ab023903760818081020e042406980e881af051c014829d090e099c8908ae902e61c8c00480d70e76037418280d282e7207c41288230e421dec967927300f905c609f814b01fd05be0b38060815718d405580c282db43fc000414382860ca20b0c02b2575057e178835682bb077c8ff415b89660a3a0abd4bb08d20b0a039c403090e01cc2e193d124d10556425801998ea0e1c00c400180021cba0a9c0010ca105460008c6c829f00046344145800231ba0a0c0011a8d04f60008d3a826b00046f7412f800234fa096c0011a8104a60008d3c824f000468641118002342a087c0011e2104360008d088213000464741078002324a081c0011b4d03fe0008d9481fb00046f840fb8002354a07cc0011a9503de0008d4281eb000464a40ed80023d4a075c0011fcd03a60008f0e81cf00047c340e580021122070c0010895036e0008f8881b300047c140d58002335a068c0011bd5033e0008fe0819b00047f240cb80023f7a062c0011bd9030e0008fea8177000478640b580023ea2057c0011f4902b60008fa6814300047d6409f80023bca049c00119cd02360008ce8811300047d5408780023fa2041c0011f0902060008ee680f70004785407980023a82034c0011d79019e0008ebe80c70004748406180023aea02fc0011d7101760008ec080b7000474d405380023f0a027c0011e8901160008fc0808700047bc403d8002343a01dc0011e7100ce0008f50805f0004796402d80023b5a011c0011b7100460008f548017000465b40078002371a002ce63000300bc0058001000a14fc0764005800a008c0334005800e00140168023009200440818068805b002c0118007009200040178f99005a1fa41c540018046001c02480011f71002e00582c100aa008c00380491e3d00be00380230092001401782871bf900be00280070092008c0088044800b008c0028007009239d2005c023000e0124017803b005a002c01980b10fd63e641c5400b8046001400385e1001602c48b880868077008c0038049007a02c401d403d8046001400380491b0e496c723402f8046001400380490002394c0588f76804700f4017802308fe001c021802d009e1d3c8db8f5906462c4a027c043007a00bc011804f0162015423f823701d100be02780b1005e412c01e402f809e02c402c4023800e013c07d8007009200f40118011005e010a011c04f0162015402e848b0046001450f806280870004027803d00a602c423f8f7300b6010c589405b800e00048db8f3c80a7013c058805500b5013e00391b7007a11fc002804f031600cc71980fd162500ce0028007000200cc721404f800a013c02a8e20809f001c00080338c6a02ac019403d80c2017c027803d050e001c92d8055000a39ac710853f26ce1f4c3ea87790ec20014003925b00aa0a1c7108e6b0002014c05080350bc2055c90881390a8e39dc07b83ed0156040482a909f045e0914169821f0526493202fc05f00790186027803d050e0014003925b1c85013e003803d13fe0014049403d809e04d423f807b05820184141858900aa01e400084990fa6208c3ea87610f9a1eac87b803d000e375c6168df3185246dc0a484b3230e36f48f485250ac6156c22984fb09f22044307861110b20a4c90281c880f704d402980a100c201a62458063850a001a030c0051b05013e1248007000a00040628d78808b27fc6f3403b93fe373a019c0b11cee001600391b70009002e003804900aa3bba002c005090200cc005806100c6013c01d8b130089013e002800b00c2013c0338717006a001c02480db1d99019e00380491fe9018e00380490a7e3fd2030c00b00660014003804900c200ec0228f9906b9018611a804e80bf0824003404f801603940034045800e01247b1403b800e01247c9400b80660014240800b008a00a43a7804f00763d62027c18b03ca0e2a022c00b000a12040038045009e018401a847703c6484409c832309321f343e590f70f561cac92f816700be3b0a030c005001600cc0478007009237cc38b807b1b31017e8c384b30aaa039c292404f800a00cc0058dcb006a001c7c5871701b63a7a022c00b000a0114027400b80660014005805f00c200ec06a40618016019c02fc00b00660014000806300763dca005c0070412001402f8007061e37fc6cc83ed0015017e01982351b9501160008faf0e2e0b8a01dc35d277a098c393871f0ef21cac03040338076001c92d80050902000402280690066017c31a81290316063c1c54079a94237ca034c03b00be019e034800480bf001c92d800101a100ee002803b00c600ac240838b00870004a54403b800e496c0274005800a00ec003804900be010c03380791dde43941ae4079805a120403c823701d208149f6407980f208bca0f8eea80f3001c2ea805d00a60284239808f00ee02f401685e102ae44c403c8b2b0a761b8413d8285291206b4230856b1559)) (q (ReplayFast.packedGroup 6 0x1414a4e8015018e010401a402d8022000c044802b000a02c402a809f028e008c03c808d02be00ec131801f016a0584050401f84f6097c96e80991371000e01680cb029a008c0158005186609ec001825f25ba02648964003800a02c402a801f0e461cec619801109662a5c1318063006e000a016c0051866008c370806d17da051414240238056009400280b100aa045400d8023186600b406584730dc214dc5f6949d09ee00bc9a2871f20321b848b78373227209ec0c48324805f0014058805501ea0a12016c02d143209ec31f402d803e1c7c391872520321cec821815a805700140588082804b001401189ff1865008e0568011a4724d4c0188025000a536c01c80b100aa4734211842708ae11742aa802b005a00bc07680230296099c03e8727103200f4008402b818a15548e6800529b600e4058804d0056011c06a805901ce4a3413487271032013c15c862903d60892027c00501624734073921b01b5011e2aa8005016201549de82630e4e206401e8047021e486c07440478aaa00140268047243603e402080a702ca014405981df2936009c095804e80a30594002817f009f046c0334047800a01340a08041014e0594027817f008d013e0b280050282010402680b303be526c013812b008f046c0344041809a0ad415880b2807b001402682b928a2359c31483e504490046076921b0021009684b80050162015402690a90216433c2d894d28037006c21c8102803710e409d80fe801306bc0158032800b0024002400b84ce002a006c04d04f64934548800d27f9003e13082c1014a033c0578267004a0342004c00f0196002403540198caa191c2b88b2c8027037c05f94a2801f003c00480c4801f003c00982a10031003e075801b006605b401e800f00a500f600c8013232202b200dc0130172006687f81730002004c029806123561d4492d925701d6013c0564013827a43fc0c58053010605cc92f872d0e96062c0b98001232e0182001c079096629241268579062a004c9258002801f12cc039400b80fa405496d40098012014c00d808f0582002c00780190102010438f872b01de011a00cc00b015a0024029801904c600a40a3807f0e3e1cac023872710320b04007808f249e03bc07540198066006c004800b00321cb4390803d0083047404f403da44200660ed800900a600a481b90110082011c02b8111021a00f4093803700a2009c00c80ea80af011c0298009005204a409780f7025a055402880ea808f014c004925f003605ca004c00f010e0024021c01b0175007615584e700d90026004800b00e9003600b941a8013002400580ac801342cc39388190e46003402380eb003a002439d8147003600a403b808f00ae157402d8b350842010c9d4802e80b7105407280df01c61eec08293e680af42cc3938819001a011c07584030e52092c90687230f5a06dc014841d095e0024243871f0e5640640a380e50f721e4490c86a900ae0244832811f09fd015e04b816709fd003624390b30e3e1cac04a82930052051c90e8165001a01840ab8082803b170c68c400ba39a002a006c1470052015a005c0eb00a6016c018800f003601bc188800b01ea0072005c487029a00a4859871f0e56002c90e807b0129002e391873b0e4e206439482510622170c0a6800f00520104004800d219e092c08080df0952143c85492390aaa17bc134800b003901ee0b2850b003601dc0b1829302ad01be018801b00ee037404192c70e3e1cac3938779053a497c40e826701ae1e8c168405b8b8600c40a68413003601dc047806f017a037496389bd10c61cc439480e104961ee427d879106f626ec1c0805b02a2053c069406f801e0c448d9801d0016058407d401d84da00e40c0801d0552508200ec26d02ba0944a5a81752492506c1fc86a120aa0dc400e811705ca01ba03ac0ab0105014e0078086809f100c125401ba2e20152007c00f0232006a022c10901f9006e05d800f212e006c022817300c2046c0654045a56a011400d92c70e3e1cac02990250526499c0b2812f01ee003c02784c5026e116c18191190aa201d2027c0390846116c09b4045801e00c684b80ca80374ad401880c521fe02ec065800100a6006c0304031801e4944062401fa5ca0472007c049001d006e060813b02ce0482007c0ad001e006c075801f00aa00c402c8c9100f62cbc0a684b30e46539c3d6802d006e0212018c01f0196020c40e80c2803f03ac8b8801f00f6053425994e7027d007e85987252086051c06584b324ba030a00dc00f256a006c0758055003e016412d8b2f04ce1c7c0c3872b0526499c2ed81730a0a00d200fd0b30e3e1cac029902524ce0a4c0b785050bb600d200dc00f256a006c8b880ba8037014c859871f0e5618cc12890c1204a499c0b2829304a20b0432b816f02b214145fc8133002a006c01080c701160dfc059400f801e031403580eb00aa4ad401880b7003e00b403d85610966461c3d487af20321cf482190ff1d0e050ca38401f816e0524022804f0ac2007c0dc4149816e011c24280310bb609e487f816b02925364031856102f105ae023848500be030409d816724fa46a439681d70e9648f412e40b7816e04f602a80ba810b09348658555230e04f404240b780aa023c13a9107056e020c0b5866f02de060c02a824d0a8e08dc1ff8b031612) (q (ReplayFast.packedGroup 5 0x2b2000c001000612a400280c507020024065814b000e1754582825f04f609740108017013a47340568d610aaa007c07b80a2800f031400380010012032c0a5802b0702002c00184a9000a01346198153015a00e426284bd00524a34393872310321de439d80f7010e00cc075912504c6486c2aa911908ae116c15d90cf0202044c085801300820a8a004c005212e0042000c18b0002032c00d80c5000a425c0064001818a05c4005800309520004004800f0a3d00260c587f90e520022007c50b031608da005c00b000a30cc17480ac8017160c0058583015a031400184a9001e10e400a8d610aaa0baa00ac00f0872000c26184bb0b0602b400282f109520664596400f800a013400e9048800f00140248c33015a003c0a98023212e034409a8007003203fc00a81650089008e6b380f2800f00140248153016203540798006801f000c0028049186602b484b84a90162051c00780e701b24b1c3929043020d003e0028049186602b40019097028e12a4014800f0e461c9439d904300320094067802300d10096002804d009230cc0569097007212340018147001e1c9c3bc87230e761c9400c875f005212a4133802500be488c85d8131019900960248005186602b484b8003028e003c391873b0e4a410c00c80290952207402e8023a4464a240ca811a8033000c0028049186602b425e8153098a03dc88d804d033600e4a2882b9070205f4a4d80b2802b5144002400f800a01f4963800e802302b41878c32801b000c25480ad18660cb46b0400b83b600dc002804d000602b400582771865002e1658026800700440018005009230cc0564003800600ac0128011000a00540568c33001a098c58280050162015407b800b006500360028011000600640568c3302b22c141928023028a4c84001801902b205140028011015a30cc1928afd04f62c1437082df0376003402e4023800a00440018015003202b409c8c33064a15546b884b7095e2bf413d8b0500864b0438f86e10096100c038808701ee04b4011802d0f1213dc16f80c3037600362d785ad048e026c006402d88f60a12011c4530b96172441a92990f3a05a49a54019802202b40028003004a30cc00c8005016201542ea81c50065006600280b10056000c012801504c601540b180190196010c00f8005186609ec426401f800a30cc05880550baa09ec0e384f727e21b1411b81248033005409180ca802b0094062400b84f62a442ea804d006e076c0e2866f144e009c9d88019007e03240324003804a03140158011000a02c402a80230006024c04f808d011201e40af81470076098c00f80b500161b1401680cb1c0e) (ReplayFast.packedGroup 0 0x218005000202a44ff8c3301e2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32451 : (runProg 6 (evenMask 217) (s32451,get4 s32451 0) p32451).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.H4 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3930 := (m.poolC true [31] [4, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5906 := (m.poolC false [23] [24, 58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 12] [24] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6149 := (m.poolC false [6, 46] [24] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6399 := (m.poolC false [17, 63] [58] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [58] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 46] [58] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [24] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [58] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6655 := (m.poolC false [45, 46] [58] 0 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6685 := (m.poolC false [46, 63] [24] 0 0 (by decide))
  have Z6687 := (m.poolC false [46, 63] [58] 0 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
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
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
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
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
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
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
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
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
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
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h38 h47 h56 h68 h74 h85 h94 h104 h108 h111 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u100 := (R u116 (R u108 (R u68 Z1864 68) 108) 116)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s32451 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3776,(R (R (R Z7847 u47 47) u111 111) u128 128),(R u1 Z3 1)⟩,⟨Z907,(R Z4847 u8 8),Z907,Z907⟩,⟨Z1659,Z5894,Z1659,Z1659⟩,⟨Z2801,Z7034,Z2801,Z2801⟩⟩,⟨⟨Z287,(R Z4044 u8 8),Z287,Z287⟩,⟨Z1133,Z5076,Z1133,Z1133⟩,⟨(R u37 Z1962 37),Z6293,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u121 Z2981 121),Z7297,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z565,Z4364,Z565,Z565⟩,⟨Z1253,Z5193,Z1253,Z1253⟩,⟨(R u101 Z2307 101),Z6564,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3276,Z7455,Z3276,Z3276⟩⟩,⟨⟨Z771,Z4648,Z771,Z771⟩,⟨(R u94 (R u85 Z1481 85) 94),(R Z5503 u56 56),(R u94 (R u85 Z1481 85) 94),(R u94 (R u85 Z1481 85) 94)⟩,⟨Z2585,Z6895,Z2585,Z2585⟩,⟨Z3569,Z7658,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3823,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u27 Z954 27),(R Z4884 u8 8),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1759 u100 100),Z6077,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2850,(R (R Z7077 u47 47) u111 111),Z2850,Z2850⟩⟩,⟨⟨(R Z348 u69 69),Z4120,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R Z1169 u21 21),Z5101,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u121 Z2096 121),Z6342,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u116 (R u108 Z3098 108) 116),(R Z7354 u104 104),(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩,⟨⟨Z640,Z4444,Z640,Z640⟩,⟨(R Z1357 u74 74),(R Z5276 u100 100),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R Z2353 u38 38),Z6589,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3373,(R (R (R Z7482 u47 47) u111 111) u128 128),Z3373,Z3373⟩⟩,⟨⟨(R Z799 u8 8),Z4704,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u94 Z1538 94),Z5592,(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨(R u116 Z2674 116),Z6932,(R u116 Z2674 116),(R u116 Z2674 116)⟩,⟨Z3615,Z7738,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z88,Z3863,Z88,Z88⟩,⟨(R u116 Z1019 116),Z4919,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1817,Z6131,Z1817,Z1817⟩,⟨(R u57 Z2929 57),Z7112,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z4220,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1201,Z5131,Z1201,Z1201⟩,⟨(R u108 Z2154 108),(R (R Z6382 u47 47) u111 111),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u121 Z3144 121),(R (R Z7376 u104 104) u128 128),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u10 Z676 10),(R Z4516 u100 100),(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u91 Z1388 91),Z5388,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2451,(R (R (R Z6611 u47 47) u104 104) u111 111),Z2451,Z2451⟩,⟨Z3433,Z7529,Z3433,Z3433⟩⟩,⟨⟨Z818,(R Z4761 u8 8),Z818,Z818⟩,⟨(R u27 Z1554 27),(R (R Z5713 u56 56) u100 100),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2700,(R Z6958 u128 128),Z2700,Z2700⟩,⟨Z3661,(R Z7770 u104 104),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u68 Z179 68),(R Z3976 u8 8),(R u68 Z179 68),(R u68 Z179 68)⟩,⟨Z1095,Z4997,Z1095,Z1095⟩,⟨(R u101 Z1895 101),Z6254,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u57 Z2949 57),(R Z7146 u104 104),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u10 Z482 10),Z4292,(R u10 Z482 10),(R u10 Z482 10)⟩,⟨Z1235,Z5163,Z1235,Z1235⟩,⟨(R u108 Z2256 108),(R (R Z6476 u47 47) u111 111),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u94 Z3204 94),(R Z7410 u128 128),(R u94 Z3204 94),(R u94 Z3204 94)⟩⟩,⟨⟨(R u94 Z717 94),(R Z4580 u100 100),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u91 Z1421 91),(R (R Z5469 u56 56) u100 100),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2560,Z6666,Z2560,Z2560⟩,⟨Z3475,(R (R Z7558 u47 47) u111 111),Z3475,Z3475⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z4797 u8 8),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u91 Z1596 91),Z5804,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2753,Z7003,Z2753,Z2753⟩,⟨Z3718,(R Z7805 u104 104),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3786,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z922,(R (R (R Z4864 u8 8) u56 56) u100 100),Z922,Z922⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6037,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2805,Z7054,Z2805,Z2805⟩⟩,⟨⟨(R Z296 u69 69),Z4064,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1137,Z5083,Z1137,Z1137⟩,⟨(R u101 Z1996 101),Z6312,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7304,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u68 Z596 68),Z4388,(R u68 Z596 68),(R u68 Z596 68)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5215,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u101 Z2322 101),(R Z6569 u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R Z3285 u56 56),(R Z7460 u128 128),(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩,⟨⟨(R Z775 u111 111),(R Z4659 u56 56),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨(R u85 Z1493 85),Z5508,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2594,(R Z6900 u128 128),Z2594,Z2594⟩,⟨Z3575,(R Z7665 u104 104),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3833,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨(R u91 Z979 91),(R Z4892 u8 8),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1765,(R (R Z6081 u47 47) u111 111),Z1765,Z1765⟩,⟨Z2856,Z7083,Z2856,Z2856⟩⟩,⟨⟨(R u68 Z380 68),Z4148,(R u68 Z380 68),(R u68 Z380 68)⟩,⟨(R u85 Z1176 85),Z5109,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨Z2117,Z6362,Z2117,Z2117⟩,⟨(R u57 Z3111 57),Z7360,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z648,Z4460,Z648,Z648⟩,⟨(R u27 Z1368 27),Z5318,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2368,Z6594,Z2368,Z2368⟩,⟨Z3380,Z7502,Z3380,Z3380⟩⟩,⟨⟨Z804,(R Z4720 u56 56),Z804,Z804⟩,⟨(R u94 Z1542 94),(R (R Z5613 u56 56) u100 100),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u116 Z2680 116),Z6940,(R u116 Z2680 116),(R u116 Z2680 116)⟩,⟨Z3632,(R Z7745 u104 104),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3873,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u116 Z1028 116),(R Z4933 u56 56),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R (R (R Z1843 u4 4) u44 44) u52 52),(R Z6139 u104 104),(R (R (R Z1843 u4 4) u44 44) u52 52),(R (R (R Z1843 u4 4) u44 44) u52 52)⟩,⟨(R u121 Z2934 121),Z7128,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z447 65),Z4244,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1212,Z5135,Z1212,Z1212⟩,⟨(R Z2168 u74 74),Z6396,(R Z2168 u74 74),(R Z2168 u74 74)⟩,⟨Z3166,(R Z7387 u128 128),Z3166,Z3166⟩⟩,⟨⟨(R u10 Z684 10),Z4532,(R u10 Z684 10),(R u10 Z684 10)⟩,⟨(R u91 Z1393 91),Z5406,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u57 Z2490 57),(R Z6622 u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3441,(R (R Z7534 u47 47) u111 111),Z3441,Z3441⟩⟩,⟨⟨Z822,(R Z4766 u8 8),Z822,Z822⟩,⟨(R u27 Z1564 27),(R Z5749 u56 56),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u37 Z2712 37),Z6976,(R u37 Z2712 37),(R u37 Z2712 37)⟩,⟨Z3670,(R (R Z7775 u104 104) u128 128),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u100 100),(R Z3988 u8 8),(R (R u68 Z190 68) u100 100),(R (R u68 Z190 68) u100 100)⟩,⟨Z1114,(R Z5020 u100 100),Z1114,Z1114⟩,⟨(R u101 Z1901 101),(R Z6261 u104 104),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u57 Z2953 57),(R (R Z7151 u104 104) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u27 Z518 27),Z4308,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1241,Z5176,Z1241,Z1241⟩,⟨(R u108 Z2265 108),(R Z6540 u104 104),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R Z3234 u47 47),Z7428,(R Z3234 u47 47),(R Z3234 u47 47)⟩⟩,⟨⟨Z727,Z4596,Z727,Z727⟩,⟨(R u91 Z1425 91),Z5473,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2565 u52 52),(R (R Z6682 u47 47) u111 111),(R Z2565 u52 52),(R Z2565 u52 52)⟩,⟨Z3508,(R Z7565 u128 128),Z3508,Z3508⟩⟩,⟨⟨Z888,(R Z4805 u8 8),Z888,Z888⟩,⟨Z1615,Z5829,Z1615,Z1615⟩,⟨(R (R Z2774 u38 38) u56 56),(R Z7008 u128 128),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,⟨Z3733,(R (R (R Z7810 u47 47) u104 104) u111 111),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3805,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z931,(R Z4869 u8 8),Z931,Z931⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6062,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2829 u56 56),Z7065,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z317,Z4080,Z317,Z317⟩,⟨(R u94 Z1141 94),Z5087,(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨Z2016,(R Z6318 u104 104),Z2016,Z2016⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7312 u104 104),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u108 Z610 108),(R Z4408 u56 56),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5220,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2336,Z6577,Z2336,Z2336⟩,⟨Z3321,(R Z7466 u104 104),Z3321,Z3321⟩⟩,⟨⟨Z781,Z4672,Z781,Z781⟩,⟨(R u94 Z1530 94),(R Z5549 u100 100),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R Z2618 u52 52),Z6922,(R Z2618 u52 52),(R Z2618 u52 52)⟩,⟨Z3589,(R (R Z7679 u47 47) u111 111),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3840,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,⟨Z990,Z4904,Z990,Z990⟩,⟨Z1786,Z6090,Z1786,Z1786⟩,⟨Z2889,Z7089,Z2889,Z2889⟩⟩,⟨⟨(R u68 Z385 68),Z4168,(R u68 Z385 68),(R u68 Z385 68)⟩,⟨(R u85 Z1186 85),Z5113,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2134,Z6368,Z2134,Z2134⟩,⟨(R u57 Z3118 57),(R (R Z7365 u47 47) u111 111),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z666 u69 69),(R Z4476 u100 100),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1379 91),Z5326,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2377,(R Z6599 u128 128),Z2377,Z2377⟩,⟨Z3386,(R (R Z7507 u47 47) u111 111),Z3386,Z3386⟩⟩,⟨⟨Z810,(R (R Z4741 u8 8) u100 100),Z810,Z810⟩,⟨(R u94 Z1546 94),Z5641,(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R u116 Z2688 116),(R Z6945 u128 128),(R u116 Z2688 116),(R u116 Z2688 116)⟩,⟨Z3639,Z7756,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3877,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u116 (R u68 Z1034 68) 116),(R Z4962 u56 56),(R u116 (R u68 Z1034 68) 116),(R u116 (R u68 Z1034 68) 116)⟩,⟨(R u37 Z1881 37),(R (R Z6150 u47 47) u111 111),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u121 Z2940 121),Z7134,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u10 Z466 10),Z4260,(R u10 Z466 10),(R u10 Z466 10)⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z5144 u56 56),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R (R Z2195 u44 44) u47 47),Z6460,(R (R Z2195 u44 44) u47 47),(R (R Z2195 u44 44) u47 47)⟩,⟨(R Z3181 u30 30),Z7399,(R Z3181 u30 30),(R Z3181 u30 30)⟩⟩,⟨⟨(R u94 Z700 94),Z4548,(R u94 Z700 94),(R u94 Z700 94)⟩,⟨(R u27 Z1397 27),(R Z5439 u56 56),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u121 Z2523 121),(R (R Z6627 u104 104) u128 128),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3449,(R (R (R Z7541 u47 47) u104 104) u111 111),Z3449,Z3449⟩⟩,⟨⟨Z826,(R Z4771 u8 8),Z826,Z826⟩,⟨(R u27 Z1572 27),(R Z5773 u100 100),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u101 Z2732 101),Z6992,(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3692,(R Z7786 u128 128),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R Z4004 u8 8),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u85 Z1125 85),Z5060,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u101 Z1938 101),Z6269,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u121 Z2973 121),(R Z7162 u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u91 Z544 91),(R Z4332 u100 100),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1245,Z5181,Z1245,Z1245⟩,⟨(R u108 (R Z2273 u100 100) 108),Z6548,(R u108 (R Z2273 u100 100) 108),(R u108 (R Z2273 u100 100) 108)⟩,⟨(R (R Z3260 u111 111) u128 128),Z7444,(R (R Z3260 u111 111) u128 128),(R (R Z3260 u111 111) u128 128)⟩⟩,⟨⟨(R Z749 u47 47),Z4612,(R Z749 u47 47),(R Z749 u47 47)⟩,⟨Z1446,Z5479,Z1446,Z1446⟩,⟨Z2574,Z6702,Z2574,Z2574⟩,⟨Z3538,Z7646,Z3538,Z3538⟩⟩,⟨⟨Z896,(R Z4810 u8 8),Z896,Z896⟩,⟨(R Z1629 u30 30),Z5850,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R (R Z2779 u38 38) u56 56),(R (R Z7015 u104 104) u128 128),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,⟨Z3743,(R (R Z7817 u104 104) u128 128),Z3743,Z3743⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3816,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z935,(R Z4874 u8 8),Z935,Z935⟩,⟨(R Z1734 u38 38),Z6067,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2837,Z7072,Z2837,Z2837⟩⟩,⟨⟨Z334,Z4100,Z334,Z334⟩,⟨Z1156,Z5095,Z1156,Z1156⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R Z6329 u47 47) u111 111),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R Z3074 u52 52),Z7334,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z622,Z4428,Z622,Z622⟩,⟨Z1322,Z5244,Z1322,Z1322⟩,⟨Z2345,(R (R Z6581 u47 47) u111 111),Z2345,Z2345⟩,⟨Z3339,Z7477,Z3339,Z3339⟩⟩,⟨⟨Z789,Z4688,Z789,Z789⟩,⟨(R u94 Z1534 94),Z5570,(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨(R u116 Z2626 116),(R (R Z6927 u47 47) u111 111),(R u116 Z2626 116),(R u116 Z2626 116)⟩,⟨Z3595,(R Z7686 u128 128),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3859,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R (R Z1013 u4 4) u52 52),Z4914,(R (R Z1013 u4 4) u52 52),(R (R Z1013 u4 4) u52 52)⟩,⟨(R Z1812 u100 100),Z6112,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u57 Z2915 57),(R Z7094 u128 128),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z393,Z4188,Z393,Z393⟩,⟨(R u85 Z1190 85),Z5121,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R Z2138 u44 44),Z6377,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u121 Z3137 121),(R Z7371 u104 104),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z671,(R Z4500 u56 56),Z671,Z671⟩,⟨(R u91 Z1383 91),Z5357,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2381,(R Z6607 u104 104),Z2381,Z2381⟩,⟨Z3413,(R Z7523 u104 104),Z3413,Z3413⟩⟩,⟨⟨Z814,(R Z4753 u8 8),Z814,Z814⟩,⟨(R u94 Z1550 94),(R Z5671 u100 100),(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨(R u116 (R Z2696 u100 100) 116),(R Z6951 u104 104),(R u116 (R Z2696 u100 100) 116),(R u116 (R Z2696 u100 100) 116)⟩,⟨Z3652,(R (R Z7761 u47 47) u111 111),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3882,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z4993,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u101 Z1890 101),Z6233,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u121 Z2945 121),(R (R Z7140 u47 47) u111 111),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u10 Z475 10),(R Z4276 u100 100),(R u10 Z475 10),(R u10 Z475 10)⟩,⟨Z1231,Z5158,Z1231,Z1231⟩,⟨(R u108 Z2250 108),Z6469,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u94 Z3194 94),Z7405,(R u94 Z3194 94),(R u94 Z3194 94)⟩⟩,⟨⟨(R u94 Z707 94),(R Z4564 u100 100),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u27 Z1401 27),Z5451,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2548,(R (R Z6655 u47 47) u111 111),Z2548,Z2548⟩,⟨Z3465,(R (R Z7552 u47 47) u111 111),Z3465,Z3465⟩⟩,⟨⟨(R u65 Z859 65),(R Z4781 u8 8),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1586 91),(R (R Z5785 u56 56) u100 100),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u101 Z2740 101),Z6998,(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3708,Z7794,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),(R Z4024 u8 8),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u94 (R u85 Z1129 85) 94),(R Z5069 u56 56),(R u94 (R u85 Z1129 85) 94),(R u94 (R u85 Z1129 85) 94)⟩,⟨(R Z1957 u104 104),(R (R Z6276 u47 47) u111 111),(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨(R u121 Z2977 121),Z7170,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u91 Z555 91),Z4352,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1249,(R Z5189 u56 56),Z1249,Z1249⟩,⟨(R u37 Z2281 37),(R (R Z6552 u47 47) u111 111),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z3268,Z7450,Z3268,Z3268⟩⟩,⟨⟨Z755,Z4628,Z755,Z755⟩,⟨(R Z1470 u30 30),Z5492,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u116 Z2580 116),Z6889,(R u116 Z2580 116),(R u116 Z2580 116)⟩,⟨Z3550,(R Z7652 u104 104),Z3550,Z3550⟩⟩,⟨⟨Z903,(R (R Z4834 u8 8) u56 56),Z903,Z903⟩,⟨(R u94 Z1643 94),(R Z5869 u56 56),(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨Z2794,(R Z7026 u128 128),Z2794,Z2794⟩,⟨Z3749,Z7840,Z3749,Z3749⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3780,(R (R (R Z7848 u47 47) u111 111) u128 128),(R u1 Z5 1)⟩,⟨Z908,(R (R Z4855 u8 8) u56 56),Z908,Z908⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5906,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2802,(R Z7035 u128 128),Z2802,Z2802⟩⟩,⟨⟨Z289,(R Z4048 u8 8),Z289,Z289⟩,⟨Z1134,Z5079,Z1134,Z1134⟩,⟨(R u37 Z1970 37),Z6295,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z2982 121),(R Z7299 u104 104),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u10 Z566 10),Z4368,(R u10 Z566 10),(R u10 Z566 10)⟩,⟨Z1254,Z5201,Z1254,Z1254⟩,⟨(R u101 Z2310 101),(R Z6566 u128 128),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3277,(R (R Z7456 u47 47) u111 111),Z3277,Z3277⟩⟩,⟨⟨(R Z772 u111 111),Z4652,(R Z772 u111 111),(R Z772 u111 111)⟩,⟨(R u94 (R u85 Z1482 85) 94),(R Z5504 u56 56),(R u94 (R u85 Z1482 85) 94),(R u94 (R u85 Z1482 85) 94)⟩,⟨Z2586,(R (R Z6896 u47 47) u111 111),Z2586,Z2586⟩,⟨Z3570,(R Z7661 u104 104),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3824,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z967 91),(R (R Z4885 u8 8) u56 56),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1760 u100 100),Z6078,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2853,Z7079,Z2853,Z2853⟩⟩,⟨⟨(R Z349 u69 69),Z4128,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R Z1170 u21 21),Z5102,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u121 Z2100 121),(R Z6348 u128 128),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z3105,Z7356,Z3105,Z3105⟩⟩,⟨⟨Z642,Z4448,Z642,Z642⟩,⟨(R u27 Z1362 27),(R Z5294 u56 56),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R Z2354 u38 38),Z6590,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3375,Z7486,Z3375,Z3375⟩⟩,⟨⟨(R Z801 u8 8),Z4708,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u94 Z1539 94),Z5593,(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R u116 Z2675 116),Z6936,(R u116 Z2675 116),(R u116 Z2675 116)⟩,⟨Z3616,(R Z7740 u128 128),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3864,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u116 Z1022 116),Z4924,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1819,Z6132,Z1819,Z1819⟩,⟨(R u121 Z2930 121),(R (R Z7113 u47 47) u111 111),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z4228,(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨Z1202,Z5132,Z1202,Z1202⟩,⟨(R u108 Z2155 108),(R (R Z6384 u47 47) u111 111),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨Z3155,(R (R Z7383 u47 47) u111 111),Z3155,Z3155⟩⟩,⟨⟨(R u10 Z678 10),Z4520,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u91 Z1389 91),Z5397,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2455,(R (R (R Z6612 u47 47) u104 104) u111 111),Z2455,Z2455⟩,⟨Z3434,(R Z7530 u128 128),Z3434,Z3434⟩⟩,⟨⟨Z819,(R Z4762 u8 8),Z819,Z819⟩,⟨(R u27 Z1558 27),(R Z5734 u56 56),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u37 Z2703 37),Z6972,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3663,(R (R (R Z7771 u47 47) u104 104) u111 111),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u68 Z184 68),(R Z3979 u8 8),(R u68 Z184 68),(R u68 Z184 68)⟩,⟨Z1107,Z4999,Z1107,Z1107⟩,⟨(R u101 Z1896 101),Z6256,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u57 Z2950 57),(R (R (R Z7147 u47 47) u104 104) u111 111),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u10 Z484 10),Z4296,(R u10 Z484 10),(R u10 Z484 10)⟩,⟨Z1236,Z5173,Z1236,Z1236⟩,⟨(R u108 Z2259 108),Z6534,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R Z3205 u128 128),Z7424,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R Z719 u74 74),(R Z4584 u100 100),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u91 Z1422 91),(R Z5470 u100 100),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2561,(R Z6672 u128 128),Z2561,Z2561⟩,⟨Z3489,(R (R Z7559 u47 47) u111 111),Z3489,Z3489⟩⟩,⟨⟨Z883,(R Z4801 u8 8),Z883,Z883⟩,⟨(R u91 Z1597 91),Z5805,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2758,(R (R Z7004 u47 47) u111 111),Z2758,Z2758⟩,⟨Z3719,(R Z7806 u104 104),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3789,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z924,(R (R Z4865 u8 8) u100 100),Z924,Z924⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6044,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2806,Z7056,Z2806,Z2806⟩⟩,⟨⟨(R Z297 u69 69),Z4068,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u94 Z1138 94),(R Z5084 u56 56),(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨(R u101 Z1997 101),Z6313,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7308,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u108 (R u68 Z600 68) 108),Z4396,(R u108 (R u68 Z600 68) 108),(R u108 (R u68 Z600 68) 108)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5216,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2329,(R Z6570 u104 104),Z2329,Z2329⟩,⟨(R Z3288 u56 56),(R Z7462 u104 104),(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩,⟨⟨Z777,(R Z4660 u56 56),Z777,Z777⟩,⟨(R u94 Z1527 94),Z5518,(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨Z2606,Z6917,Z2606,Z2606⟩,⟨Z3577,(R (R Z7673 u47 47) u111 111),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3835,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u91 Z980 91),(R (R Z4894 u8 8) u56 56),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1771,(R (R Z6082 u47 47) u111 111),Z1771,Z1771⟩,⟨Z2857,Z7085,Z2857,Z2857⟩⟩,⟨⟨Z381,(R Z4152 u100 100),Z381,Z381⟩,⟨(R u85 Z1177 85),Z5110,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z2122,Z6364,Z2122,Z2122⟩,⟨(R u57 Z3112 57),(R Z7361 u128 128),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z656,Z4464,Z656,Z656⟩,⟨(R u27 Z1369 27),Z5321,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨Z2371,Z6596,Z2371,Z2371⟩,⟨Z3382,Z7503,Z3382,Z3382⟩⟩,⟨⟨Z805,Z4724,Z805,Z805⟩,⟨(R u94 Z1543 94),(R Z5616 u100 100),(R u94 Z1543 94),(R u94 Z1543 94)⟩,⟨(R u116 Z2682 116),(R (R Z6941 u47 47) u111 111),(R u116 Z2682 116),(R u116 Z2682 116)⟩,⟨Z3633,(R Z7746 u104 104),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R Z113 u4 4),Z3874,(R Z113 u4 4),(R Z113 u4 4)⟩,⟨(R u116 Z1030 116),Z4934,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R (R (R Z1844 u4 4) u44 44) u52 52),(R Z6140 u104 104),(R (R (R Z1844 u4 4) u44 44) u52 52),(R (R (R Z1844 u4 4) u44 44) u52 52)⟩,⟨(R u121 Z2936 121),(R Z7129 u104 104),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z450 65),Z4248,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1222 u8 8),Z5136,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2170,(R Z6399 u128 128),Z2170,Z2170⟩,⟨Z3172,(R (R Z7389 u47 47) u111 111),Z3172,Z3172⟩⟩,⟨⟨Z686,Z4536,Z686,Z686⟩,⟨Z1394,Z5415,Z1394,Z1394⟩,⟨(R u57 Z2493 57),(R Z6624 u104 104),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3443,Z7536,Z3443,Z3443⟩⟩,⟨⟨Z823,(R Z4767 u8 8),Z823,Z823⟩,⟨(R u27 Z1565 27),(R Z5755 u100 100),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u37 Z2714 37),(R (R Z6977 u47 47) u111 111),(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3689,(R (R Z7782 u47 47) u111 111),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R (R u68 Z191 68) u100 100),(R Z3992 u8 8),(R (R u68 Z191 68) u100 100),(R (R u68 Z191 68) u100 100)⟩,⟨(R u85 Z1122 85),Z5040,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u101 (R Z1904 u69 69) 101),(R Z6262 u104 104),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R u57 Z2954 57),(R (R Z7158 u47 47) u111 111),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u27 Z520 27),Z4312,(R u27 Z520 27),(R u27 Z520 27)⟩,⟨Z1242,Z5177,Z1242,Z1242⟩,⟨(R u108 Z2268 108),Z6545,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨Z3252,(R (R Z7429 u47 47) u111 111),Z3252,Z3252⟩⟩,⟨⟨Z729,Z4600,Z729,Z729⟩,⟨(R u91 Z1426 91),Z5474,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u116 Z2568 116),(R (R (R Z6685 u47 47) u111 111) u128 128),(R u116 Z2568 116),(R u116 Z2568 116)⟩,⟨Z3509,(R Z7566 u128 128),Z3509,Z3509⟩⟩,⟨⟨Z890,(R Z4806 u8 8),Z890,Z890⟩,⟨Z1624,Z5840,Z1624,Z1624⟩,⟨(R (R Z2776 u38 38) u56 56),(R Z7010 u104 104),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,⟨Z3735,(R (R (R (R Z7811 u47 47) u104 104) u111 111) u128 128),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3810,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z932,(R Z4870 u8 8),Z932,Z932⟩,⟨Z1712,Z6064,Z1712,Z1712⟩,⟨(R Z2830 u56 56),(R Z7067 u128 128),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R Z322 u8 8),(R Z4084 u100 100),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1148,Z5088,Z1148,Z1148⟩,⟨(R (R Z2032 u38 38) u56 56),(R Z6319 u104 104),(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7314,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u108 (R u68 Z611 68) 108),Z4412,(R u108 (R u68 Z611 68) 108),(R u108 (R u68 Z611 68) 108)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5221,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2339,Z6578,Z2339,Z2339⟩,⟨Z3322,(R (R Z7467 u104 104) u128 128),Z3322,Z3322⟩⟩,⟨⟨Z783,Z4676,Z783,Z783⟩,⟨(R u94 Z1531 94),(R Z5550 u100 100),(R u94 Z1531 94),(R u94 Z1531 94)⟩,⟨(R Z2619 u52 52),Z6923,(R Z2619 u52 52),(R Z2619 u52 52)⟩,⟨Z3591,(R (R Z7680 u47 47) u111 111),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3841,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1000,Z4907,Z1000,Z1000⟩,⟨Z1787,Z6094,Z1787,Z1787⟩,⟨(R u116 Z2892 116),(R (R Z7090 u47 47) u111 111),(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨Z387,(R Z4176 u56 56),Z387,Z387⟩,⟨(R u85 Z1187 85),Z5114,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u10 Z2135 10),(R Z6369 u104 104),(R u10 Z2135 10),(R u10 Z2135 10)⟩,⟨(R u57 Z3124 57),Z7367,(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨(R Z668 u69 69),Z4480,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1380 91),Z5340,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2378,(R Z6600 u128 128),Z2378,Z2378⟩,⟨Z3388,Z7509,Z3388,Z3388⟩⟩,⟨⟨Z811,(R (R Z4747 u8 8) u56 56),Z811,Z811⟩,⟨(R u94 Z1547 94),Z5644,(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨(R u116 Z2691 116),Z6947,(R u116 Z2691 116),(R u116 Z2691 116)⟩,⟨Z3641,Z7757,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3879,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u116 (R u68 Z1035 68) 116),Z4979,(R u116 (R u68 Z1035 68) 116),(R u116 (R u68 Z1035 68) 116)⟩,⟨(R u37 Z1885 37),(R (R Z6152 u47 47) u111 111),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u121 Z2941 121),Z7135,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u10 Z469 10),Z4264,(R u10 Z469 10),(R u10 Z469 10)⟩,⟨(R (R Z1226 u8 8) u56 56),(R (R Z5153 u56 56) u100 100),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u108 Z2198 108),(R Z6461 u104 104),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R Z3183 u30 30),Z7401,(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨Z701,Z4552,Z701,Z701⟩,⟨(R u27 Z1398 27),Z5445,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2537,(R (R Z6628 u104 104) u128 128),Z2537,Z2537⟩,⟨Z3456,(R Z7543 u104 104),Z3456,Z3456⟩⟩,⟨⟨Z828,(R Z4777 u8 8),Z828,Z828⟩,⟨(R u91 Z1580 91),(R Z5778 u100 100),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u101 Z2734 101),(R Z6993 u104 104),(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3694,(R (R Z7788 u47 47) u111 111),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R Z4008 u8 8),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u94 (R u85 Z1126 85) 94),Z5061,(R u94 (R u85 Z1126 85) 94),(R u94 (R u85 Z1126 85) 94)⟩,⟨(R u101 Z1939 101),Z6270,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u121 Z2974 121),(R (R Z7164 u47 47) u111 111),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u91 Z546 91),Z4336,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1246,Z5184,Z1246,Z1246⟩,⟨(R u108 (R Z2274 u100 100) 108),(R (R Z6549 u47 47) u111 111),(R u108 (R Z2274 u100 100) 108),(R u108 (R Z2274 u100 100) 108)⟩,⟨(R (R Z3262 u111 111) u128 128),(R Z7445 u104 104),(R (R Z3262 u111 111) u128 128),(R (R Z3262 u111 111) u128 128)⟩⟩,⟨⟨Z751,Z4616,Z751,Z751⟩,⟨Z1447,Z5480,Z1447,Z1447⟩,⟨Z2577,Z6885,Z2577,Z2577⟩,⟨Z3539,(R (R Z7647 u47 47) u111 111),Z3539,Z3539⟩⟩,⟨⟨Z898,(R Z4811 u8 8),Z898,Z898⟩,⟨(R u94 Z1634 94),Z5860,(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨Z2781,(R (R Z7022 u47 47) u111 111),Z2781,Z2781⟩,⟨Z3745,(R (R Z7834 u47 47) u111 111),Z3745,Z3745⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3817,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z936,(R Z4876 u8 8),Z936,Z936⟩,⟨(R Z1735 u38 38),Z6068,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2839,Z7073,Z2839,Z2839⟩⟩,⟨⟨Z336,(R Z4108 u56 56),Z336,Z336⟩,⟨Z1157,(R Z5098 u56 56),Z1157,Z1157⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R Z6330 u47 47) u111 111),(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨(R (R Z3076 u44 44) u52 52),(R Z7335 u104 104),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨Z630,(R Z4432 u100 100),Z630,Z630⟩,⟨(R Z1329 u30 30),Z5245,(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨Z2348,(R (R Z6582 u47 47) u111 111),Z2348,Z2348⟩,⟨Z3340,(R Z7478 u128 128),Z3340,Z3340⟩⟩,⟨⟨Z793,Z4692,Z793,Z793⟩,⟨(R u94 Z1535 94),Z5575,(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R u116 Z2627 116),Z6929,(R u116 Z2627 116),(R u116 Z2627 116)⟩,⟨Z3596,(R Z7733 u104 104),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3860,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1014 u4 4) u52 52),Z4916,(R (R Z1014 u4 4) u52 52),(R (R Z1014 u4 4) u52 52)⟩,⟨(R Z1813 u100 100),Z6124,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u57 Z2916 57),Z7108,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z396 68),Z4192,(R u68 Z396 68),(R u68 Z396 68)⟩,⟨Z1193,Z5122,Z1193,Z1193⟩,⟨(R u108 Z2144 108),Z6378,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 Z3138 121),(R (R (R Z7372 u47 47) u104 104) u111 111),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u10 Z672 10),Z4504,(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R u91 Z1384 91),Z5361,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2435,(R Z6608 u104 104),Z2435,Z2435⟩,⟨Z3415,Z7525,Z3415,Z3415⟩⟩,⟨⟨Z815,(R Z4756 u8 8),Z815,Z815⟩,⟨(R u94 Z1551 94),Z5695,(R u94 Z1551 94),(R u94 Z1551 94)⟩,⟨(R u116 (R Z2697 u100 100) 116),Z6953,(R u116 (R Z2697 u100 100) 116),(R u116 (R Z2697 u100 100) 116)⟩,⟨Z3653,(R (R (R Z7762 u47 47) u111 111) u128 128),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3883,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z4994,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u101 Z1891 101),Z6237,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2946,Z7142,Z2946,Z2946⟩⟩,⟨⟨(R u10 Z478 10),Z4280,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨Z1232,Z5159,Z1232,Z1232⟩,⟨(R u108 Z2252 108),Z6472,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨Z3201,(R (R Z7406 u47 47) u111 111),Z3201,Z3201⟩⟩,⟨⟨(R u94 Z711 94),(R Z4568 u100 100),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u27 Z1402 27),Z5452,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2551,(R (R Z6656 u47 47) u111 111),Z2551,Z2551⟩,⟨Z3470,Z7554,Z3470,Z3470⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R Z4782 u8 8),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u91 Z1590 91),(R Z5786 u100 100),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u101 (R u85 Z2742 85) 101),Z6999,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨Z3713,(R Z7795 u128 128),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),(R Z4028 u8 8),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u94 (R u85 Z1130 85) 94),Z5073,(R u94 (R u85 Z1130 85) 94),(R u94 (R u85 Z1130 85) 94)⟩,⟨Z1958,Z6282,Z1958,Z1958⟩,⟨(R u121 Z2978 121),(R Z7171 u128 128),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u91 Z557 91),(R Z4355 u56 56),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1250,Z5190,Z1250,Z1250⟩,⟨(R u37 Z2284 37),Z6558,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z3270,Z7451,Z3270,Z3270⟩⟩,⟨⟨Z758,(R Z4636 u56 56),Z758,Z758⟩,⟨(R (R Z1472 u21 21) u30 30),Z5496,(R (R Z1472 u21 21) u30 30),(R (R Z1472 u21 21) u30 30)⟩,⟨(R u116 Z2581 116),Z6891,(R u116 Z2581 116),(R u116 Z2581 116)⟩,⟨Z3551,Z7654,Z3551,Z3551⟩⟩,⟨⟨Z904,(R Z4842 u8 8),Z904,Z904⟩,⟨(R u94 Z1644 94),(R Z5870 u56 56),(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨Z2795,(R (R Z7028 u47 47) u111 111),Z2795,Z2795⟩,⟨Z3756,(R Z7841 u128 128),Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3783,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z909,(R (R Z4859 u8 8) u100 100),Z909,Z909⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6030,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2803,(R Z7036 u128 128),Z2803,Z2803⟩⟩,⟨⟨(R Z294 u69 69),Z4052,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u94 Z1135 94),Z5081,(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨(R u37 Z1971 37),Z6304,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2998,Z7301,Z2998,Z2998⟩⟩,⟨⟨(R u10 Z577 10),Z4380,(R u10 Z577 10),(R u10 Z577 10)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5209,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z2311 101),(R Z6567 u128 128),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3280,Z7458,Z3280,Z3280⟩⟩,⟨⟨(R Z773 u111 111),Z4656,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨(R u94 Z1483 94),(R Z5505 u56 56),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2587,Z6898,Z2587,Z2587⟩,⟨Z3572,(R (R (R Z7662 u47 47) u104 104) u111 111),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3825,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z971 91),(R Z4887 u8 8),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1761 u100 100),Z6079,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2854,Z7080,Z2854,Z2854⟩⟩,⟨⟨(R Z350 u69 69),Z4132,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1173,Z5103,Z1173,Z1173⟩,⟨(R u121 Z2106 121),Z6354,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z3106 57),(R (R Z7357 u47 47) u111 111),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z643,Z4452,Z643,Z643⟩,⟨(R u27 Z1363 27),(R Z5308 u56 56),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R Z2355 u38 38),Z6591,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3376,(R Z7487 u128 128),Z3376,Z3376⟩⟩,⟨⟨(R Z802 u8 8),(R Z4712 u56 56),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u94 Z1540 94),Z5595,(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨(R u116 Z2677 116),Z6937,(R u116 Z2677 116),(R u116 Z2677 116)⟩,⟨Z3619,(R Z7742 u104 104),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3866,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u116 (R u68 Z1025 68) 116),Z4925,(R u116 (R u68 Z1025 68) 116),(R u116 (R u68 Z1025 68) 116)⟩,⟨(R (R Z1839 u44 44) u52 52),Z6134,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u121 Z2931 121),Z7115,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u1 Z417 1),Z4232,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1203,Z5133,Z1203,Z1203⟩,⟨(R u108 Z2157 108),Z6390,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨Z3158,Z7385,Z3158,Z3158⟩⟩,⟨⟨Z680,Z4524,Z680,Z680⟩,⟨(R u91 Z1391 91),(R Z5399 u56 56),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2474 108),(R Z6618 u104 104),(R u108 Z2474 108),(R u108 Z2474 108)⟩,⟨Z3437,(R Z7531 u104 104),Z3437,Z3437⟩⟩,⟨⟨Z820,(R (R Z4764 u8 8) u56 56),Z820,Z820⟩,⟨(R u27 Z1559 27),(R Z5747 u56 56),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u37 Z2706 37),Z6973,(R u37 Z2706 37),(R u37 Z2706 37)⟩,⟨Z3665,(R Z7773 u104 104),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u68 Z188 68),(R Z3980 u8 8),(R u68 Z188 68),(R u68 Z188 68)⟩,⟨Z1108,Z5000,Z1108,Z1108⟩,⟨(R u101 Z1898 101),Z6258,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u57 Z2951 57),(R Z7149 u104 104),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u10 Z485 10),(R Z4300 u56 56),(R u10 Z485 10),(R u10 Z485 10)⟩,⟨Z1237,(R Z5174 u56 56),Z1237,Z1237⟩,⟨(R u108 Z2261 108),Z6536,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨Z3211,Z7425,Z3211,Z3211⟩⟩,⟨⟨Z724,(R Z4588 u100 100),Z724,Z724⟩,⟨(R u91 Z1423 91),(R Z5471 u100 100),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2562 u52 52),(R (R Z6678 u47 47) u111 111),(R Z2562 u52 52),(R Z2562 u52 52)⟩,⟨Z3495,(R (R (R Z7560 u47 47) u111 111) u128 128),Z3495,Z3495⟩⟩,⟨⟨Z885,(R (R Z4803 u8 8) u100 100),Z885,Z885⟩,⟨(R u91 Z1598 91),(R Z5812 u56 56),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2760,Z7006,Z2760,Z2760⟩,⟨Z3721,(R (R Z7807 u104 104) u128 128),Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3792,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z929,(R (R Z4866 u8 8) u100 100),Z929,Z929⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6048,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2824,Z7058,Z2824,Z2824⟩⟩,⟨⟨(R Z298 u69 69),Z4072,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u94 Z1139 94),Z5085,(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨(R u101 Z2000 101),Z6316,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7310,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u68 Z608 68),Z4400,(R u68 Z608 68),(R u68 Z608 68)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5218 u56 56),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2332,(R Z6571 u104 104),Z2332,Z2332⟩,⟨Z3317,(R (R (R Z7463 u47 47) u104 104) u111 111),Z3317,Z3317⟩⟩,⟨⟨Z778,Z4664,Z778,Z778⟩,⟨(R u94 Z1528 94),Z5526,(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨Z2613,Z6918,Z2613,Z2613⟩,⟨Z3578,Z7675,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3837,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z985,(R (R Z4899 u8 8) u56 56),Z985,Z985⟩,⟨Z1773,(R (R Z6083 u47 47) u111 111),Z1773,Z1773⟩,⟨Z2858,Z7086,Z2858,Z2858⟩⟩,⟨⟨Z382,Z4156,Z382,Z382⟩,⟨(R u85 Z1178 85),(R Z5111 u56 56),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u10 Z2124 10),Z6365,(R u10 Z2124 10),(R u10 Z2124 10)⟩,⟨(R u57 Z3116 57),(R Z7362 u104 104),(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩,⟨⟨Z660,Z4468,Z660,Z660⟩,⟨(R u27 Z1377 27),(R Z5323 u56 56),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2374,(R Z6597 u128 128),Z2374,Z2374⟩,⟨Z3384,(R Z7504 u104 104),Z3384,Z3384⟩⟩,⟨⟨Z807,Z4728,Z807,Z807⟩,⟨(R u94 Z1544 94),Z5636,(R u94 Z1544 94),(R u94 Z1544 94)⟩,⟨(R u116 Z2684 116),Z6943,(R u116 Z2684 116),(R u116 Z2684 116)⟩,⟨Z3635,(R (R Z7747 u104 104) u128 128),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3875,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u116 (R u68 Z1031 68) 116),Z4935,(R u116 (R u68 Z1031 68) 116),(R u116 (R u68 Z1031 68) 116)⟩,⟨(R u37 Z1879 37),Z6145,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u121 Z2937 121),Z7131,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z455 u74 74),Z4252,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R Z1223 u56 56),Z5137,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R (R Z2193 u44 44) u47 47),Z6454,(R (R Z2193 u44 44) u47 47),(R (R Z2193 u44 44) u47 47)⟩,⟨Z3175,(R (R Z7390 u47 47) u111 111),Z3175,Z3175⟩⟩,⟨⟨(R u10 Z689 10),(R Z4540 u56 56),(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u27 Z1395 27),Z5417,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u57 Z2499 57),(R (R Z6625 u104 104) u128 128),(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3445,(R Z7538 u128 128),Z3445,Z3445⟩⟩,⟨⟨Z824,(R Z4768 u8 8),Z824,Z824⟩,⟨(R u27 Z1566 27),(R Z5760 u100 100),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2722 u21 21),Z6979,(R Z2722 u21 21),(R Z2722 u21 21)⟩,⟨Z3690,Z7784,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R (R u68 Z192 68) u100 100),(R Z3996 u8 8),(R (R u68 Z192 68) u100 100),(R (R u68 Z192 68) u100 100)⟩,⟨(R u94 (R u85 Z1123 85) 94),(R Z5052 u56 56),(R u94 (R u85 Z1123 85) 94),(R u94 (R u85 Z1123 85) 94)⟩,⟨(R u101 Z1936 101),(R Z6263 u104 104),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u57 Z2955 57),Z7160,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u27 Z522 27),Z4320,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1243,Z5178,Z1243,Z1243⟩,⟨(R u108 (R Z2271 u100 100) 108),Z6546,(R u108 (R Z2271 u100 100) 108),(R u108 (R Z2271 u100 100) 108)⟩,⟨(R (R Z3258 u111 111) u128 128),Z7431,(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩⟩,⟨⟨Z735,Z4604,Z735,Z735⟩,⟨(R u91 Z1427 91),Z5475,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u116 Z2570 116),(R (R (R Z6687 u47 47) u111 111) u128 128),(R u116 Z2570 116),(R u116 Z2570 116)⟩,⟨Z3512,Z7643,Z3512,Z3512⟩⟩,⟨⟨Z892,(R Z4807 u8 8),Z892,Z892⟩,⟨Z1626,Z5841,Z1626,Z1626⟩,⟨(R (R Z2777 u38 38) u56 56),(R (R (R Z7011 u47 47) u104 104) u111 111),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,⟨Z3739,(R Z7815 u104 104),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3811,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z933,(R (R Z4872 u8 8) u56 56),Z933,Z933⟩,⟨Z1726,Z6065,Z1726,Z1726⟩,⟨(R Z2831 u56 56),Z7068,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R Z323 u8 8),Z4088,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1154,Z5090,Z1154,Z1154⟩,⟨(R (R Z2033 u8 8) u38 38),(R Z6320 u104 104),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7315 u47 47) u111 111),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z618,Z4416,Z618,Z618⟩,⟨Z1307,Z5235,Z1307,Z1307⟩,⟨Z2341,Z6579,Z2341,Z2341⟩,⟨Z3327,(R (R Z7474 u47 47) u111 111),Z3327,Z3327⟩⟩,⟨⟨Z784,(R Z4680 u56 56),Z784,Z784⟩,⟨(R u94 Z1532 94),Z5557,(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R u116 Z2621 116),(R Z6924 u104 104),(R u116 Z2621 116),(R u116 Z2621 116)⟩,⟨Z3593,(R (R (R Z7681 u47 47) u111 111) u128 128),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3854,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1011 u52 52),Z4908,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1788,(R Z6098 u128 128),Z1788,Z1788⟩,⟨(R u116 Z2898 116),Z7092,(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨(R u68 Z390 68),Z4180,(R u68 Z390 68),(R u68 Z390 68)⟩,⟨(R u85 Z1188 85),Z5115,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u10 Z2136 10),(R Z6370 u104 104),(R u10 Z2136 10),(R u10 Z2136 10)⟩,⟨(R u121 Z3132 121),Z7368,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R Z669 u69 69),Z4488,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1381 91),(R Z5342 u100 100),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2379,(R Z6605 u104 104),Z2379,Z2379⟩,⟨Z3390,Z7510,Z3390,Z3390⟩⟩,⟨⟨Z812,(R Z4751 u8 8),Z812,Z812⟩,⟨(R u94 Z1548 94),(R Z5648 u56 56),(R u94 Z1548 94),(R u94 Z1548 94)⟩,⟨(R u116 (R Z2694 u100 100) 116),Z6949,(R u116 (R Z2694 u100 100) 116),(R u116 (R Z2694 u100 100) 116)⟩,⟨Z3642,(R Z7758 u128 128),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3880,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u85 Z1070 85),Z4989,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R (R u37 Z1888 37) u38 38),Z6162,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u121 Z2942 121),(R Z7136 u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u10 Z471 10),Z4268,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z5154 u100 100),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u108 Z2205 108),(R Z6462 u104 104),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨Z3192,Z7402,Z3192,Z3192⟩⟩,⟨⟨(R u94 Z705 94),(R Z4556 u100 100),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u27 Z1399 27),Z5448,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2541,(R (R Z6653 u47 47) u111 111),Z2541,Z2541⟩,⟨Z3462,(R Z7544 u104 104),Z3462,Z3462⟩⟩,⟨⟨Z829,(R Z4778 u8 8),Z829,Z829⟩,⟨(R u91 Z1584 91),(R Z5782 u100 100),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u101 (R u85 Z2736 85) 101),Z6995,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨Z3696,(R (R Z7789 u47 47) u111 111),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R (R Z4012 u8 8) u100 100),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u85 Z1127 85),Z5066,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u101 Z1940 101),(R (R Z6273 u47 47) u111 111),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u121 Z2975 121),(R (R Z7165 u47 47) u111 111),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4344,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1247,(R Z5187 u56 56),Z1247,Z1247⟩,⟨(R u108 (R Z2275 u100 100) 108),(R (R Z6550 u47 47) u111 111),(R u108 (R Z2275 u100 100) 108),(R u108 (R Z2275 u100 100) 108)⟩,⟨Z3265,Z7447,Z3265,Z3265⟩⟩,⟨⟨Z752,Z4620,Z752,Z752⟩,⟨(R (R Z1468 u21 21) u30 30),Z5485,(R (R Z1468 u21 21) u30 30),(R (R Z1468 u21 21) u30 30)⟩,⟨(R u116 Z2578 116),Z6886,(R u116 Z2578 116),(R u116 Z2578 116)⟩,⟨Z3540,Z7649,Z3540,Z3540⟩⟩,⟨⟨Z899,(R Z4812 u8 8),Z899,Z899⟩,⟨(R u94 Z1635 94),Z5861,(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨Z2790,Z7024,Z2790,Z2790⟩,⟨Z3746,(R (R Z7835 u47 47) u111 111),Z3746,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3818,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u27 Z941 27),(R (R Z4879 u8 8) u56 56),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R Z1737 u38 38),(R Z6070 u104 104),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2840,(R Z7074 u104 104),Z2840,Z2840⟩⟩,⟨⟨Z346,Z4112,Z346,Z346⟩,⟨Z1158,Z5099,Z1158,Z1158⟩,⟨(R u57 Z2067 57),(R (R Z6332 u47 47) u111 111),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R (R Z3077 u44 44) u52 52),Z7337,(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨Z634,Z4436,Z634,Z634⟩,⟨(R u94 Z1344 94),Z5261,(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨(R Z2350 u38 38),(R (R Z6583 u47 47) u111 111),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3341,(R (R Z7480 u47 47) u111 111),Z3341,Z3341⟩⟩,⟨⟨Z796,(R Z4696 u56 56),Z796,Z796⟩,⟨(R u94 Z1536 94),Z5584,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u116 Z2630 116),Z6930,(R u116 Z2630 116),(R u116 Z2630 116)⟩,⟨Z3613,Z7735,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3861,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1015 u4 4) u52 52),(R Z4917 u56 56),(R (R Z1015 u4 4) u52 52),(R (R Z1015 u4 4) u52 52)⟩,⟨(R Z1814 u100 100),Z6129,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u57 Z2924 57),Z7109,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R Z403 u104 104),Z4196,(R Z403 u104 104),(R Z403 u104 104)⟩,⟨Z1194,Z5124,Z1194,Z1194⟩,⟨(R u108 Z2145 108),Z6380,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z3142 121),(R Z7374 u104 104),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z673,Z4508,Z673,Z673⟩,⟨(R u91 Z1385 91),(R Z5381 u100 100),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2449,(R (R (R Z6609 u47 47) u104 104) u111 111),Z2449,Z2449⟩,⟨Z3417,(R (R Z7526 u47 47) u111 111),Z3417,Z3417⟩⟩,⟨⟨Z816,(R (R Z4758 u8 8) u100 100),Z816,Z816⟩,⟨(R u94 Z1552 94),Z5696,(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨(R u116 (R Z2698 u100 100) 116),(R (R Z6954 u47 47) u111 111),(R u116 (R Z2698 u100 100) 116),(R u116 (R Z2698 u100 100) 116)⟩,⟨Z3656,Z7766,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3891,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z4995,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u101 Z1892 101),Z6238,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u57 Z2947 57),Z7143,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u10 Z480 10),Z4284,(R u10 Z480 10),(R u10 Z480 10)⟩,⟨Z1233,(R Z5161 u56 56),Z1233,Z1233⟩,⟨(R u108 Z2253 108),(R (R Z6473 u47 47) u111 111),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u94 Z3202 94),Z7408,(R u94 Z3202 94),(R u94 Z3202 94)⟩⟩,⟨⟨Z712,(R Z4572 u100 100),Z712,Z712⟩,⟨(R u27 Z1403 27),Z5453,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2558,Z6662,Z2558,Z2558⟩,⟨Z3471,Z7555,Z3471,Z3471⟩⟩,⟨⟨(R u65 Z866 65),(R Z4784 u8 8),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1591 91),(R Z5788 u100 100),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R Z7000 u128 128),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨Z3715,(R Z7796 u128 128),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),(R (R Z4036 u8 8) u56 56),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u85 Z1131 85),Z5074,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u37 Z1959 37),Z6286,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u121 Z2979 121),(R Z7172 u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u91 Z558 91),(R Z4356 u56 56),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1251,Z5191,Z1251,Z1251⟩,⟨(R u37 Z2285 37),Z6560,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3271,(R Z7452 u128 128),Z3271,Z3271⟩⟩,⟨⟨Z761,Z4640,Z761,Z761⟩,⟨(R u94 (R u85 Z1475 85) 94),Z5497,(R u94 (R u85 Z1475 85) 94),(R u94 (R u85 Z1475 85) 94)⟩,⟨(R u116 Z2582 116),Z6892,(R u116 Z2582 116),(R u116 Z2582 116)⟩,⟨Z3564,(R (R Z7655 u47 47) u111 111),Z3564,Z3564⟩⟩,⟨⟨Z905,(R Z4843 u8 8),Z905,Z905⟩,⟨(R u94 Z1646 94),(R Z5871 u56 56),(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨Z2797,(R (R Z7029 u47 47) u111 111),Z2797,Z2797⟩,⟨Z3763,(R Z7842 u128 128),Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3784,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z918,(R (R Z4861 u8 8) u100 100),Z918,Z918⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6032,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2804,Z7053,Z2804,Z2804⟩⟩,⟨⟨(R Z295 u69 69),Z4060,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u94 Z1136 94),Z5082,(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨(R u37 Z1974 37),Z6310,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7302 u47 47) u111 111),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R (R Z590 u4 4) u44 44),(R Z4384 u100 100),(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5213,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z2320 101),(R Z6568 u128 128),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3283,Z7459,Z3283,Z3283⟩⟩,⟨⟨(R Z774 u111 111),(R Z4657 u56 56),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨(R u85 Z1487 85),Z5506,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2592,Z6899,Z2592,Z2592⟩,⟨Z3574,(R Z7664 u104 104),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3830,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u91 Z973 91),(R Z4891 u8 8),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z1762 u100 100),Z6080,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2855,(R Z7081 u128 128),Z2855,Z2855⟩⟩,⟨⟨(R Z352 u69 69),Z4140,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u85 Z1175 85),Z5108,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2112,Z6356,Z2112,Z2112⟩,⟨(R u57 Z3110 57),Z7359,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z645,(R Z4456 u56 56),Z645,Z645⟩,⟨(R u27 Z1364 27),Z5315,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2367,Z6592,Z2367,Z2367⟩,⟨Z3378,(R Z7488 u128 128),Z3378,Z3378⟩⟩,⟨⟨(R Z803 u8 8),(R Z4716 u56 56),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u94 Z1541 94),Z5596,(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨(R u116 Z2678 116),(R Z6938 u104 104),(R u116 Z2678 116),(R u116 Z2678 116)⟩,⟨Z3620,(R (R (R Z7743 u47 47) u104 104) u111 111),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3868,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u68 Z1027 68),Z4930,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R (R (R Z1842 u4 4) u44 44) u52 52),(R Z6138 u104 104),(R (R (R Z1842 u4 4) u44 44) u52 52),(R (R (R Z1842 u4 4) u44 44) u52 52)⟩,⟨(R u121 Z2932 121),Z7116,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z443 65),(R Z4240 u56 56),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1206,(R Z5134 u56 56),Z1206,Z1206⟩,⟨Z2160,Z6394,Z2160,Z2160⟩,⟨Z3160,Z7386,Z3160,Z3160⟩⟩,⟨⟨(R u10 Z682 10),Z4528,(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R u91 Z1392 91),Z5401,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R (R (R Z2485 u104 104) u111 111) u128 128),(R Z6620 u104 104),(R (R (R Z2485 u104 104) u111 111) u128 128),(R (R (R Z2485 u104 104) u111 111) u128 128)⟩,⟨Z3439,Z7533,Z3439,Z3439⟩⟩,⟨⟨Z821,(R Z4765 u8 8),Z821,Z821⟩,⟨(R u27 Z1560 27),(R Z5748 u56 56),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u37 Z2708 37),(R Z6974 u104 104),(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3668,(R Z7774 u104 104),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R (R u68 Z189 68) u100 100),(R Z3984 u8 8),(R (R u68 Z189 68) u100 100),(R (R u68 Z189 68) u100 100)⟩,⟨Z1111,(R (R Z5017 u56 56) u100 100),Z1111,Z1111⟩,⟨(R u101 Z1899 101),Z6260,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u57 Z2952 57),(R Z7150 u104 104),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z512,Z4304,Z512,Z512⟩,⟨Z1240,Z5175,Z1240,Z1240⟩,⟨(R u108 Z2262 108),(R Z6538 u104 104),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨Z3220,(R Z7426 u104 104),Z3220,Z3220⟩⟩,⟨⟨Z726,Z4592,Z726,Z726⟩,⟨(R u91 Z1424 91),(R Z5472 u100 100),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2563 u52 52),(R (R Z6681 u47 47) u111 111),(R Z2563 u52 52),(R Z2563 u52 52)⟩,⟨Z3496,Z7564,Z3496,Z3496⟩⟩,⟨⟨Z887,(R Z4804 u8 8),Z887,Z887⟩,⟨Z1606,Z5814,Z1606,Z1606⟩,⟨Z2771,Z7007,Z2771,Z2771⟩,⟨Z3722,(R (R (R Z7809 u47 47) u104 104) u111 111),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3801,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z930,(R (R Z4867 u8 8) u100 100),Z930,Z930⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6056,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2827 u56 56),(R Z7060 u104 104),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z300,Z4076,Z300,Z300⟩,⟨Z1140,Z5086,Z1140,Z1140⟩,⟨(R (R Z2009 u104 104) u111 111),(R Z6317 u104 104),(R (R Z2009 u104 104) u111 111),(R (R Z2009 u104 104) u111 111)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7311,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u108 (R u68 Z609 68) 108),Z4404,(R u108 (R u68 Z609 68) 108),(R u108 (R u68 Z609 68) 108)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5219,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2335,(R Z6572 u104 104),Z2335,Z2335⟩,⟨Z3319,(R Z7465 u104 104),Z3319,Z3319⟩⟩,⟨⟨Z780,Z4668,Z780,Z780⟩,⟨(R u94 Z1529 94),Z5529,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R Z2616 u52 52),Z6920,(R Z2616 u52 52),(R Z2616 u52 52)⟩,⟨Z3579,Z7676,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3839,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨Z989,(R Z4901 u8 8),Z989,Z989⟩,⟨Z1775,(R (R Z6084 u47 47) u111 111),Z1775,Z1775⟩,⟨(R u116 Z2886 116),(R Z7087 u104 104),(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R u68 Z384 68),Z4164,(R u68 Z384 68),(R u68 Z384 68)⟩,⟨Z1183,Z5112,Z1183,Z1183⟩,⟨(R u10 Z2126 10),Z6366,(R u10 Z2126 10),(R u10 Z2126 10)⟩,⟨(R u57 Z3117 57),Z7364,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R Z665 u69 69),Z4472,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1378 91),Z5325,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2376,(R Z6598 u128 128),Z2376,Z2376⟩,⟨Z3385,Z7506,Z3385,Z3385⟩⟩,⟨⟨Z809,Z4732,Z809,Z809⟩,⟨(R u94 Z1545 94),Z5640,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u116 Z2686 116),Z6944,(R u116 Z2686 116),(R u116 Z2686 116)⟩,⟨Z3637,(R (R Z7754 u47 47) u111 111),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3876,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u116 Z1033 116),Z4940,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u37 Z1880 37),(R (R Z6149 u47 47) u111 111),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u121 Z2939 121),(R (R Z7132 u47 47) u111 111),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u10 Z462 10),Z4256,(R u10 Z462 10),(R u10 Z462 10)⟩,⟨(R (R Z1224 u8 8) u56 56),Z5141,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R Z2194 u44 44),Z6456,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R Z3180 u30 30),(R (R (R Z7391 u47 47) u111 111) u128 128),(R Z3180 u30 30),(R Z3180 u30 30)⟩⟩,⟨⟨(R Z695 u30 30),Z4544,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u27 Z1396 27),(R Z5427 u56 56),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u121 Z2516 121),(R (R Z6626 u104 104) u128 128),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3446,(R Z7540 u104 104),Z3446,Z3446⟩⟩,⟨⟨Z825,(R Z4769 u8 8),Z825,Z825⟩,⟨(R u27 Z1570 27),(R Z5767 u100 100),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u101 Z2729 101),Z6980,(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3691,Z7785,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R (R u68 Z193 68) u100 100),(R Z4000 u8 8),(R (R u68 Z193 68) u100 100),(R (R u68 Z193 68) u100 100)⟩,⟨(R u85 Z1124 85),Z5054,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u101 Z1937 101),(R Z6264 u104 104),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u57 Z2956 57),Z7161,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u27 Z531 27),Z4328,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1244,Z5180,Z1244,Z1244⟩,⟨(R u108 Z2272 108),Z6547,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R Z3259 u128 128),Z7432,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R Z747 u47 47),(R Z4608 u56 56),(R Z747 u47 47),(R Z747 u47 47)⟩,⟨(R u91 Z1428 91),Z5478,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u116 Z2571 116),(R (R (R Z6688 u47 47) u111 111) u128 128),(R u116 Z2571 116),(R u116 Z2571 116)⟩,⟨Z3515,(R Z7644 u104 104),Z3515,Z3515⟩⟩,⟨⟨Z894,(R (R Z4809 u8 8) u56 56),Z894,Z894⟩,⟨(R Z1627 u30 30),(R Z5848 u56 56),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R Z2778 u38 38),(R Z7013 u104 104),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3742,(R (R Z7816 u104 104) u128 128),Z3742,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3813,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z934,(R Z4873 u8 8),Z934,Z934⟩,⟨(R Z1733 u38 38),Z6066,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2834,Z7070,Z2834,Z2834⟩⟩,⟨⟨(R Z324 u8 8),Z4096,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1155,Z5093,Z1155,Z1155⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),Z6325,(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,⟨(R (R Z3073 u44 44) u52 52),Z7333,(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨Z621,Z4420,Z621,Z621⟩,⟨(R u10 Z1321 10),Z5240,(R u10 Z1321 10),(R u10 Z1321 10)⟩,⟨Z2342,Z6580,Z2342,Z2342⟩,⟨Z3337,Z7476,Z3337,Z3337⟩⟩,⟨⟨Z787,Z4684,Z787,Z787⟩,⟨(R u94 Z1533 94),Z5566,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R u116 Z2623 116),Z6926,(R u116 Z2623 116),(R u116 Z2623 116)⟩,⟨Z3594,Z7685,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3858,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R (R Z1012 u4 4) u52 52),Z4909,(R (R Z1012 u4 4) u52 52),(R (R Z1012 u4 4) u52 52)⟩,⟨Z1791,Z6110,Z1791,Z1791⟩,⟨(R (R Z2909 u104 104) u128 128),Z7093,(R (R Z2909 u104 104) u128 128),(R (R Z2909 u104 104) u128 128)⟩⟩,⟨⟨(R u68 Z391 68),Z4184,(R u68 Z391 68),(R u68 Z391 68)⟩,⟨(R u85 Z1189 85),Z5120,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u10 Z2137 10),(R Z6372 u104 104),(R u10 Z2137 10),(R u10 Z2137 10)⟩,⟨(R u121 Z3136 121),(R Z7369 u128 128),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R Z670 u69 69),Z4492,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1382 91),(R Z5353 u100 100),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2380,(R Z6606 u104 104),Z2380,Z2380⟩,⟨Z3412,Z7522,Z3412,Z3412⟩⟩,⟨⟨Z813,(R Z4752 u8 8),Z813,Z813⟩,⟨(R u94 Z1549 94),Z5650,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R u116 Z2695 116),Z6950,(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3645,(R (R Z7760 u47 47) u111 111),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3881,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z4992 u100 100),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u101 Z1889 101),(R Z6166 u128 128),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u121 Z2943 121),Z7139,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u10 Z472 10),Z4272,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨Z1229,(R Z5156 u100 100),Z1229,Z1229⟩,⟨(R Z2222 u111 111),(R Z6464 u104 104),(R Z2222 u111 111),(R Z2222 u111 111)⟩,⟨(R u94 Z3193 94),(R Z7403 u104 104),(R u94 Z3193 94),(R u94 Z3193 94)⟩⟩,⟨⟨Z706,(R Z4560 u100 100),Z706,Z706⟩,⟨(R u27 Z1400 27),(R Z5450 u56 56),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2547,(R (R Z6654 u47 47) u111 111),Z2547,Z2547⟩,⟨Z3463,(R (R Z7545 u104 104) u128 128),Z3463,Z3463⟩⟩,⟨⟨Z830,(R (R Z4780 u8 8) u56 56),Z830,Z830⟩,⟨(R u91 Z1585 91),(R (R Z5784 u56 56) u100 100),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u101 Z2738 101),(R (R Z6996 u47 47) u111 111),(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3707,(R (R (R Z7790 u47 47) u111 111) u128 128),Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z247,(R Z4016 u8 8),Z247,Z247⟩,⟨(R u85 Z1128 85),Z5068,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u101 Z1941 101),(R (R Z6274 u47 47) u111 111),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u121 Z2976 121),(R (R (R Z7166 u47 47) u111 111) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4348,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1248,(R Z5188 u56 56),Z1248,Z1248⟩,⟨Z2276,(R (R Z6551 u47 47) u111 111),Z2276,Z2276⟩,⟨Z3267,(R (R Z7448 u47 47) u111 111),Z3267,Z3267⟩⟩,⟨⟨Z753,Z4624,Z753,Z753⟩,⟨(R (R Z1469 u21 21) u30 30),(R Z5490 u56 56),(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,⟨(R u116 Z2579 116),Z6887,(R u116 Z2579 116),(R u116 Z2579 116)⟩,⟨Z3546,Z7650,Z3546,Z3546⟩⟩,⟨⟨Z901,(R (R Z4828 u8 8) u100 100),Z901,Z901⟩,⟨Z1640,Z5862,Z1640,Z1640⟩,⟨Z2792,Z7025,Z2792,Z2792⟩,⟨Z3747,(R (R (R Z7836 u47 47) u111 111) u128 128),Z3747,Z3747⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3820,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u27 Z945 27),(R Z4883 u8 8),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1755,(R Z6072 u104 104),Z1755,Z1755⟩,⟨Z2841,Z7076,Z2841,Z2841⟩⟩,⟨⟨(R Z347 u69 69),Z4116,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1168,Z5100,Z1168,Z1168⟩,⟨(R u57 Z2076 57),Z6340,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u116 (R u108 Z3092 108) 116),(R (R Z7338 u47 47) u111 111),(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩,⟨⟨Z639,Z4440,Z639,Z639⟩,⟨(R u94 Z1351 94),(R Z5264 u56 56),(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨(R Z2351 u38 38),(R (R Z6584 u47 47) u111 111),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3372,(R (R Z7481 u47 47) u111 111),Z3372,Z3372⟩⟩,⟨⟨(R Z798 u8 8),Z4700,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u94 Z1537 94),Z5591,(R u94 Z1537 94),(R u94 Z1537 94)⟩,⟨Z2646,(R Z6931 u128 128),Z2646,Z2646⟩,⟨Z3614,(R (R Z7736 u47 47) u111 111),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3862,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u68 Z1018 68),Z4918,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R Z1815 u100 100),Z6130,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u57 Z2926 57),(R Z7110 u104 104),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z406,Z4212,Z406,Z406⟩,⟨Z1199,Z5129,Z1199,Z1199⟩,⟨Z2148,(R (R Z6381 u47 47) u111 111),Z2148,Z2148⟩,⟨(R u121 Z3143 121),(R Z7375 u104 104),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z675,Z4512,Z675,Z675⟩,⟨(R u91 Z1387 91),Z5383,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2450,(R (R (R Z6610 u47 47) u104 104) u111 111),Z2450,Z2450⟩,⟨Z3432,Z7528,Z3432,Z3432⟩⟩,⟨⟨Z817,(R Z4759 u8 8),Z817,Z817⟩,⟨Z1553,(R Z5703 u56 56),Z1553,Z1553⟩,⟨(R u116 (R Z2699 u100 100) 116),Z6957,(R u116 (R Z2699 u100 100) 116),(R u116 (R Z2699 u100 100) 116)⟩,⟨Z3660,(R Z7768 u128 128),Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R u68 Z178 68),Z3930,(R u68 Z178 68),(R u68 Z178 68)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z4996,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u101 Z1894 101),Z6245,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u57 Z2948 57),(R Z7144 u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u10 Z481 10),Z4288,(R u10 Z481 10),(R u10 Z481 10)⟩,⟨Z1234,Z5162,Z1234,Z1234⟩,⟨(R u108 Z2255 108),(R (R Z6474 u47 47) u111 111),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u94 Z3203 94),Z7409,(R u94 Z3203 94),(R u94 Z3203 94)⟩⟩,⟨⟨(R u94 Z713 94),(R (R Z4576 u56 56) u100 100),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u27 Z1404 27),(R Z5460 u56 56),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2559,Z6664,Z2559,Z2559⟩,⟨Z3472,(R Z7556 u128 128),Z3472,Z3472⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R (R Z4789 u8 8) u100 100),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u91 Z1592 91),Z5796,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u101 (R u85 Z2746 85) 101),(R Z7001 u104 104),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨Z3716,(R (R (R Z7803 u47 47) u104 104) u111 111),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R Z272 u38 38),(R Z4040 u8 8),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u94 Z1132 94),Z5075,(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨(R u37 Z1961 37),(R Z6290 u128 128),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u121 Z2980 121),Z7293,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z560,Z4360,Z560,Z560⟩,⟨Z1252,Z5192,Z1252,Z1252⟩,⟨(R Z2299 u47 47),Z6562,(R Z2299 u47 47),(R Z2299 u47 47)⟩,⟨Z3274,(R Z7453 u104 104),Z3274,Z3274⟩⟩,⟨⟨Z764,Z4644,Z764,Z764⟩,⟨(R u94 Z1476 94),Z5498,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R u116 Z2583 116),(R Z6893 u104 104),(R u116 Z2583 116),(R u116 Z2583 116)⟩,⟨Z3568,Z7657,Z3568,Z3568⟩⟩,⟨⟨Z906,(R Z4846 u8 8),Z906,Z906⟩,⟨(R Z1657 u128 128),Z5890,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2800,(R (R (R Z7030 u47 47) u111 111) u128 128),Z2800,Z2800⟩,⟨Z3775,(R (R Z7846 u47 47) u111 111),Z3775,Z3775⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32451 ok32451)
