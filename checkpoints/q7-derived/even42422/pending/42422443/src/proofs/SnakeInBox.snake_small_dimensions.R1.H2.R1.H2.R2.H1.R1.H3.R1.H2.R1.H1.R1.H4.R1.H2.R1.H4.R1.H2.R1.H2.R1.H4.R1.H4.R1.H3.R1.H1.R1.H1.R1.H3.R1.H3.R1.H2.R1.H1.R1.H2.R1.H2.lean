import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s34630 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326217) (lf 57349) (lf 57349)) (node (lf 31339370061861) (lf 1116999922454822970) (lf 31339370061861) (lf 31339370061861)) (node (lf 17248559289) (lf 7084387489496965791790) (lf 17248559289) (lf 17248559289)) (node (lf 1108012517094375590) (lf 7674638242969750470664) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 106507) (lf 3162439) (lf 106507) (lf 106507)) (node (lf 26941189316623) (lf 1080949682676662296) (lf 26941189316623) (lf 26941189316623)) (node (lf 14027448463) (lf 9298276011418640646208) (lf 14027448463) (lf 14027448463)) (node (lf 9298240007367613317292) (lf 9445669791436188024844) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 14429659287) (lf 3383707) (lf 14429659287) (lf 14429659287)) (node (lf 1515699) (lf 8264952078723155656732) (lf 1515699) (lf 1515699)) (node (lf 1549304248956256280) (lf 9395658764) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 1040503) (lf 8117360116132747804708) (lf 1040503) (lf 1040503))) (node (node (lf 122608365592719) (lf 878304193193394216) (lf 122608365592719) (lf 122608365592719)) (node (lf 68723570810925) (lf 7084387486198430908456) (lf 68723570810925) (lf 68723570810925)) (node (lf 53332690051153) (lf 14765416540) (lf 53332690051153) (lf 53332690051153)) (node (lf 9445872513900345131196) (lf 140752253354076) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1204359) (lf 3162395) (lf 1204359) (lf 1204359)) (node (lf 128104984289445) (lf 123158725681248) (lf 128104984289445) (lf 128104984289445)) (node (lf 8486430125394151096454) (lf 7822257255745224917044) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 128108608430249) (lf 8560181037701221892104) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 9961593105864873598986) (lf 3342681) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 35737416622125) (lf 900818891721572376) (lf 35737416622125) (lf 35737416622125)) (node (lf 16174948557) (lf 138554572865660) (lf 16174948557) (lf 16174948557)) (node (lf 132506789224625) (lf 738668411596603406) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 85232590957989897477251082) (lf 878304192119652376) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 3825639465) (lf 1080980469271134236) (lf 3825639465) (lf 3825639465)) (node (lf 1810525) (lf 936847138313863182) (lf 1810525) (lf 1810525)) (node (lf 9445854497302812360888) (lf 936838889829171236) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1843393) (lf 1134999473395925003) (lf 1843393) (lf 1843393)) (node (lf 106115557138589) (lf 8265096200508301541416) (lf 106115557138589) (lf 106115557138589)) (node (lf 17248821469) (lf 1466478) (lf 17248821469) (lf 17248821469)) (node (lf 1148555360443547838) (lf 9445723872015111913552) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 11074117765) (lf 3440943) (lf 11074117765) (lf 11074117765)) (node (lf 128655344124076) (lf 1026938375871692886) (lf 128655344124076) (lf 128655344124076)) (node (lf 12175328519692063621130) (lf 9150620987438333214772) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 1925227) (lf 8707502790911056789516) (lf 1925227) (lf 1925227))) (node (node (lf 11879424137) (lf 3457383) (lf 11879424137) (lf 11879424137)) (node (lf 11879686313) (lf 8265096191712208519192) (lf 11879686313) (lf 11879686313)) (node (lf 696403) (lf 9372063005305799114848) (lf 696403) (lf 696403)) (node (lf 2023651) (lf 9445669792535699652622) (lf 2023651) (lf 2023651))) (node (node (lf 4093878285) (lf 878307490923020316) (lf 4093878285) (lf 4093878285)) (node (lf 16711622825) (lf 1144046257217454108) (lf 16711622825) (lf 16711622825)) (node (lf 139103053717709) (lf 16577232932) (lf 139103053717709) (lf 139103053717709)) (node (lf 16846119099) (lf 8191291214212866113584) (lf 16846119099) (lf 16846119099))) (node (node (lf 55528894341157) (lf 1116999921515298860) (lf 55528894341157) (lf 55528894341157)) (node (lf 4362592287) (lf 7084360466799689891884) (lf 4362592287) (lf 4362592287)) (node (lf 64328745918501) (lf 122057804071006) (lf 64328745918501) (lf 64328745918501)) (lf 141304359002353))) (node (node (node (lf 10134610055) (lf 3424567) (lf 10134610055) (lf 10134610055)) (node (lf 15906250925) (lf 1144039662764933220) (lf 15906250925) (lf 15906250925)) (node (lf 14832738445) (lf 954873085050912832) (lf 14832738445) (lf 14832738445)) (node (lf 1639378441399468076) (lf 8560081960708442816524) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 945853788618670227) (lf 3539315) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1532083) (lf 7084306414808068325404) (lf 1532083) (lf 1532083)) (node (lf 1108007568553951382) (lf 12013600776) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8389566549) (lf 122056126218266) (lf 8389566549) (lf 8389566549))) (node (node (lf 1302559) (lf 954870333990141982) (lf 1302559) (lf 1302559)) (node (lf 35738222026797) (lf 900814494748737576) (lf 35738222026797) (lf 35738222026797)) (node (lf 105785658228184424664186958) (lf 12617932860) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 141304224768221) (lf 120959567364166) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 8412526040113757855906) (lf 954870335466537012) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1581121) (lf 1080981569856520236) (lf 1581121) (lf 1581121)) (node (lf 1099005867797004452) (lf 8190993954647226564616) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 9482770506747171700960)))) (node (node (node (node (lf 548869) (lf 3260685) (lf 548869) (lf 548869)) (node (lf 57727112224777) (lf 954870336271843392) (lf 57727112224777) (lf 57727112224777)) (node (lf 581699) (lf 8486367060699206123566) (lf 581699) (lf 581699)) (node (lf 66527500754985) (lf 8707655911099364409352) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1206980094170578948) (lf 3342663) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 61026049777679) (lf 9150296712871999160344) (lf 61026049777679) (lf 61026049777679)) (node (lf 999913480378695822) (lf 131955624050772) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 13503584176538450182190) (lf 999876090472939532) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 1253401) (lf 3539327) (lf 1253401) (lf 1253401)) (node (lf 2023609) (lf 7084387479601361141788) (lf 2023609) (lf 2023609)) (node (lf 6376087635) (lf 1044933529236733964) (lf 6376087635) (lf 6376087635)) (node (lf 2089207) (lf 103365099356196) (lf 2089207) (lf 2089207))) (node (node (lf 1302681) (lf 109964250382376) (lf 1302681) (lf 1302681)) (node (lf 95509714830349899516968988) (lf 9371783751342576058408) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 70925010329681) (lf 14899634270) (lf 70925010329681) (lf 70925010329681)) (node (lf 9445872510601273245884) (lf 140752387571806) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 1597587) (lf 3490077) (lf 1597587) (lf 1597587)) (node (lf 6789194545579406164104) (lf 136352865214584) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 114912455614601) (lf 9297996781644673400884) (lf 114912455614601) (lf 114912455614601)) (node (lf 136904835899593) (lf 8560226073697495678984) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 927837191354310790) (lf 3162463) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 11215908654132681343016) (lf 7822257240352062128152) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 16175079633) (lf 9150548947436481200212) (lf 16175079633) (lf 16175079633)) (node (lf 1085497268139327664) (lf 103363622961166) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 837756402579759250) (lf 963877532842246168) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 8120705081) (lf 8486511165991677591580) (lf 8120705081) (lf 8120705081)) (node (lf 53332555767837) (lf 1153019920428040206) (lf 53332555767837) (lf 53332555767837)) (node (lf 2056315) (lf 1153011673151160356) (lf 2056315) (lf 2056315))) (node (node (lf 11208532131) (lf 878297596391964716) (lf 11208532131) (lf 11208532131)) (node (lf 103915996946589) (lf 9150593959243499175976) (lf 103915996946589) (lf 103915996946589)) (node (lf 6913024035) (lf 17181335680) (lf 6913024035) (lf 6913024035)) (node (lf 70927023841345) (lf 9445777915210640457808) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 1543577607) (lf 3211569) (lf 1543577607) (lf 1543577607)) (node (lf 33538393350181) (lf 1135024766928781398) (lf 33538393350181) (lf 33538393350181)) (node (lf 1925325) (lf 8265006138411358617658) (lf 1925325) (lf 1925325)) (node (lf 8255299691) (lf 7305604284502109274124) (lf 8255299691) (lf 8255299691))) (node (node (lf 14027202701) (lf 3178861) (lf 14027202701) (lf 14027202701)) (node (lf 16174686381) (lf 8486511163792654336024) (lf 16174686381) (lf 16174686381)) (node (lf 14765695186) (lf 9372063007504822370404) (lf 14765695186) (lf 14765695186)) (node (lf 2056403) (lf 90170288537626) (lf 2056403) (lf 2056403))) (node (node (lf 10478164998020038606860) (lf 1008913529384468508) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 11585104751533025091634) (lf 9297915704756752678942) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 9298167940976811344028) (lf 990890335318802468) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 68727732019293) (lf 8560289146082511536176) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 88255274414894044026257412) (lf 878307492130979886) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8523341883) (lf 7084387488397454164012) (lf 8523341883) (lf 8523341883)) (node (lf 13134604255219359170596) (lf 129754385465452) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 141304358969537))) (node (node (node (lf 13356032135) (lf 3391803) (lf 13356032135) (lf 13356032135)) (node (lf 12684992653) (lf 1144040762276560998) (lf 12684992653) (lf 12684992653)) (node (lf 5436465223) (lf 8412724209487914467392) (lf 5436465223) (lf 5436465223)) (node (lf 139104396091621) (lf 8117414146134136815628) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 5704687645) (lf 3424633) (lf 5704687645) (lf 5704687645)) (node (lf 4094074917) (lf 9150341751067296202780) (lf 4094074917) (lf 4094074917)) (node (lf 6510272597) (lf 999873890375589896) (lf 6510272597) (lf 6510272597)) (node (lf 16980582645) (lf 140747824168986) (lf 16980582645) (lf 16980582645))) (node (node (lf 52231030431759) (lf 131951999082526) (lf 52231030431759) (lf 52231030431759)) (node (lf 33539064504349) (lf 8264925063722461151272) (lf 33539064504349) (lf 33539064504349)) (node (lf 140202833862871) (lf 1112510066856788028) (lf 140202833862871) (lf 140202833862871)) (node (lf 139105067049149) (lf 13288456262) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 8412526040113757855876) (lf 1035935128759353396) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 70922862567473) (lf 9371954890327439704108) (lf 70922862567473) (lf 70922862567473)) (node (lf 57731273482311) (lf 7674539163777948139528) (lf 57731273482311) (lf 57731273482311)) (lf 9482770504547611443392)))) (node (node (node (node (lf 548871) (lf 3211535) (lf 548871) (lf 548871)) (node (lf 89464347826477860678582308) (lf 1035935129564659776) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1728707) (lf 1035937877135769646) (lf 1728707) (lf 1728707)) (node (lf 1621361843598311464) (lf 114358336749576) (lf 1621361843598311464) (lf 1621361843598311464))) (node (node (lf 11610988677) (lf 3178833) (lf 11610988677) (lf 11610988677)) (node (lf 11142328850567594819598) (lf 6641602569237720039448) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 22549241934) (lf 131956429357152) (lf 22549241934) (lf 22549241934)) (node (lf 141303419347177) (lf 84671925010446) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 204809) (lf 107213926793227) (lf 204809) (lf 204809)) (node (lf 1564839) (lf 9150422815860589019164) (lf 1564839) (lf 1564839)) (node (lf 14832853203) (lf 76973800800268) (lf 14832853203) (lf 14832853203)) (node (lf 8121131113) (lf 114360215797796) (lf 8121131113) (lf 8121131113))) (node (node (lf 1286297) (lf 1008913530189774888) (lf 1286297) (lf 1286297)) (node (lf 139101174472891) (lf 9371810772940340330536) (lf 139101174472891) (lf 139101174472891)) (node (lf 8657838161) (lf 15570722920) (lf 8657838161) (lf 8657838161)) (node (lf 115457138711704186634747966) (lf 15838593132) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 872488965) (lf 3457315) (lf 872488965) (lf 872488965)) (node (lf 8560118009301034123400) (lf 1008922877850550356) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 114362699792520) (lf 9150449850652492824628) (lf 114362699792520) (lf 114362699792520)) (node (lf 136905372803241) (lf 990866692194926600) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 14026924173) (lf 3342687) (lf 14026924173) (lf 14026924173)) (node (lf 1369129474381414440) (lf 9297996766251510611992) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 14430150867) (lf 9150593984532266614870) (lf 14430150867) (lf 14430150867)) (node (lf 958563) (lf 122055320911886) (lf 958563) (lf 958563))) (node (node (lf 981886983952621714) (lf 131954482806808) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12953526453) (lf 9371954881531346681884) (lf 12953526453) (lf 12953526453)) (node (lf 12839366271999406669852) (lf 16577151002) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 8523833403) (lf 114361021104176) (lf 8523833403) (lf 8523833403))) (node (node (lf 1859747) (lf 109964250415148) (lf 1859747) (lf 1859747)) (node (lf 7084401006900703232156) (lf 1144046258022760488) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15504007331) (lf 990906279244038224) (lf 15504007331) (lf 15504007331)) (node (lf 70926889590881) (lf 8560289170271767347292) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 2617368583) (lf 3326257) (lf 2617368583) (lf 2617368583)) (node (lf 59927477755949) (lf 131956429316192) (lf 59927477755949) (lf 59927477755949)) (node (lf 1794243) (lf 9371810782835944980538) (lf 1794243) (lf 1794243)) (node (lf 1925347) (lf 8707556834106585333772) (lf 1925347) (lf 1925347))) (node (node (lf 936845489046913160) (lf 3162479) (lf 936845489046913160) (lf 936845489046913160)) (node (lf 16174817457) (lf 9371954879332323426328) (lf 16174817457) (lf 16174817457)) (node (lf 16376365269) (lf 1144050660901109880) (lf 16376365269) (lf 16376365269)) (node (lf 1728691) (lf 8191147086930162090010) (lf 1728691) (lf 1728691))) (node (node (lf 103914386186381) (lf 131954482839580) (lf 103914386186381) (lf 103914386186381)) (node (lf 12685107355) (lf 9150395795362336374814) (lf 12685107355) (lf 12685107355)) (node (lf 1826911) (lf 12013928496) (lf 1826911) (lf 1826911)) (node (lf 70926889361469) (lf 114361826410556) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 99517413531813) (lf 1035935128356700206) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953575611) (lf 8412580083304722071596) (lf 12953575611) (lf 12953575611)) (node (lf 130307497681061) (lf 5239505895649074839560) (lf 130307497681061) (lf 130307497681061)) (lf 141304224751841))) (node (node (node (lf 9740061028098481635332) (lf 3309885) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 130304007577765) (lf 1135043458626453624) (lf 130304007577765) (lf 130304007577765)) (node (lf 6375989319) (lf 9298167925027583557696) (lf 6375989319) (lf 6375989319)) (node (lf 132507057627309) (lf 122055186694156) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10182981059645553131524) (lf 3187075) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 134702859460773) (lf 7084324429206577840156) (lf 134702859460773) (lf 134702859460773)) (node (lf 6510272537) (lf 1044909888327450632) (lf 6510272537) (lf 6510272537)) (node (lf 16980549861) (lf 8560226083593100328986) (lf 16980549861) (lf 16980549861))) (node (node (lf 10671579279) (lf 1144021518340046878) (lf 10671579279) (lf 10671579279)) (node (lf 68723570860061) (lf 6862999535715749363752) (lf 68723570860061) (lf 68723570860061)) (node (lf 9371954918371161194702) (lf 13289021510) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 141304224653533) (lf 127557308317776) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 11745435815) (lf 1144021519816441908) (lf 11745435815) (lf 11745435815)) (node (lf 11806492703664705568816) (lf 1117024660526923820) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 61029808136231) (lf 90169080578056) (lf 61029808136231) (lf 61029808136231)) (lf 3227907)))) (node (node (node (node (lf 1106053) (lf 3195157) (lf 1106053) (lf 1106053)) (node (lf 92919941079177) (lf 1135014321366990912) (lf 92919941079177) (lf 92919941079177)) (node (lf 12027664488512300269574) (lf 9298194936729743179822) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 136905372803303) (lf 129751499767816) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1171471) (lf 3293521) (lf 1171471) (lf 1171471)) (node (lf 12819226767) (lf 1080958478769815576) (lf 12819226767) (lf 12819226767)) (node (lf 14027448521) (lf 1117018065336205412) (lf 14027448521) (lf 14027448521)) (node (lf 141303419347121) (lf 90169483231246) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 101165338640520) (lf 878294296514854936) (lf 101165338640520) (lf 101165338640520)) (node (lf 2023591) (lf 1008916278163537948) (lf 2023591) (lf 2023591)) (node (lf 16846151899) (lf 9529876494) (lf 16846151899) (lf 16846151899)) (node (lf 141303956283625) (lf 129753378816036) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 15101075613) (lf 131954482937896) (lf 15101075613) (lf 15101075613)) (node (lf 103916399599773) (lf 131954818482216) (lf 103916399599773) (lf 103916399599773)) (node (lf 15101321425) (lf 15839158380) (lf 15101321425) (lf 15101321425)) (node (lf 1153061709118619870) (lf 8560280150977884684358) (lf 1153061709118619870) (lf 1153061709118619870)))) (node (node (node (lf 2483134469) (lf 3408169) (lf 2483134469) (lf 2483134469)) (node (lf 15772000419) (lf 1117009268907638868) (lf 15772000419) (lf 15772000419)) (node (lf 745551) (lf 1008916279774150708) (lf 745551) (lf 745551)) (node (lf 8855486620552901755048) (lf 78074720927756) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1450127) (lf 3457381) (lf 1450127) (lf 1450127)) (node (lf 132503030849705) (lf 1008916277895102488) (lf 132503030849705) (lf 132503030849705)) (node (lf 14430134419) (lf 1117024664016584800) (lf 14430134419) (lf 14430134419)) (node (lf 2056437) (lf 140747018862606) (lf 2056437) (lf 2056437))) (node (node (lf 6241361947) (lf 878294296783290396) (lf 6241361947) (lf 6241361947)) (node (lf 12953526441) (lf 9150620974244193681436) (lf 12953526441) (lf 12953526441)) (node (lf 139103322218709) (lf 806241101328810020) (lf 139103322218709) (lf 139103322218709)) (node (lf 16980598971) (lf 129754184122416) (lf 16980598971) (lf 16980598971))) (node (node (lf 29140078370853) (lf 1035935128222482476) (lf 29140078370853) (lf 29140078370853)) (node (lf 9298010295745849426076) (lf 900815594528817196) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 59930162520101) (lf 1153035865829670992) (lf 59930162520101) (lf 59930162520101)) (lf 14167680482238421467232))) (node (node (node (lf 9597689991) (lf 3473717) (lf 9597689991) (lf 9597689991)) (node (lf 59926403915789) (lf 1035953271707844708) (lf 59926403915789) (lf 59926403915789)) (node (lf 14832771277) (lf 9298167921729048674362) (lf 14832771277) (lf 14832771277)) (node (lf 68726792429613) (lf 8191093036038052151308) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 679955) (lf 3342703) (lf 679955) (lf 679955)) (node (lf 483379) (lf 9150296715071022415900) (lf 483379) (lf 483379)) (node (lf 52232641372183) (lf 738665109102297096) (lf 52232641372183) (lf 52232641372183)) (node (lf 8121131109) (lf 846761399723458586) (lf 8121131109) (lf 8121131109))) (node (node (lf 14832345229) (lf 878294296917508126) (lf 14832345229) (lf 14832345229)) (node (lf 16845856923) (lf 9150593953745941037086) (lf 16845856923) (lf 16845856923)) (node (lf 69825498701855) (lf 990890336124108848) (lf 69825498701855) (lf 69825498701855)) (node (lf 114852675792889672658419772) (lf 129754989428796) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 125905424130181) (lf 1144021519413788718) (lf 125905424130181) (lf 125905424130181)) (node (lf 17114325179) (lf 131954818514988) (lf 17114325179) (lf 17114325179)) (node (lf 134706081079461) (lf 8707493781512778776584) (lf 134706081079461) (lf 134706081079461)) (lf 141304224555201))) (node (node (node (lf 11342651529) (lf 3440961) (lf 11342651529) (lf 11342651529)) (node (lf 130303739076749) (lf 7084252369413516525592) (lf 130303739076749) (lf 130303739076749)) (node (lf 6375989263) (lf 9371981922920320254016) (lf 6375989263) (lf 6375989263)) (node (lf 9298240007368016167084) (lf 140746884644876) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 2080563219) (lf 3416479) (lf 2080563219) (lf 2080563219)) (node (lf 1098979476296319140) (lf 9297933718055750565916) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 8120868889) (lf 806234502648332300) (lf 8120868889) (lf 8120868889)) (node (lf 16443547829) (lf 6936768495413189017636) (lf 16443547829) (lf 16443547829))) (node (node (lf 12819095695) (lf 878297596123529256) (lf 12819095695) (lf 12819095695)) (node (lf 35738221912093) (lf 1080962877890134056) (lf 35738221912093) (lf 35738221912093)) (node (lf 9371954918370892693662) (lf 13960110160) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 139104664527037) (lf 122060555403356) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 8486285992611741450374) (lf 1008913531397734458) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12953559225) (lf 7084360467899201519662) (lf 12953559225) (lf 12953559225)) (node (lf 128108608413863) (lf 8707601867903835865096) (lf 128108608413863) (lf 128108608413863)) (lf 3178761))))) (node (node (node (node (node (lf 90117) (lf 3178765) (lf 90117) (lf 90117)) (node (lf 26940786647049) (lf 1135014320964337722) (lf 26940786647049) (lf 26940786647049)) (node (lf 17248559281) (lf 9150422825756193669166) (lf 17248559281) (lf 17248559281)) (node (lf 1908841) (lf 8117360100739585015816) (lf 1908841) (lf 1908841))) (node (node (lf 122891) (lf 3211591) (lf 122891) (lf 122891)) (node (lf 61026184060967) (lf 9150287705672744402968) (lf 61026184060967) (lf 61026184060967)) (node (lf 14966972615) (lf 9372062987713613070400) (lf 14966972615) (lf 14966972615)) (node (lf 69826438324327) (lf 8191345237617185357836) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 14429642899) (lf 3408255) (lf 14429642899) (lf 14429642899)) (node (lf 1564857) (lf 8486313007608072929308) (lf 1564857) (lf 1564857)) (node (lf 1794139) (lf 12013633548) (lf 1794139) (lf 1794139)) (node (lf 974951) (lf 8191147092427720228900) (lf 974951) (lf 974951))) (node (node (lf 8191210140077751713934) (lf 864783491727163403) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 68723570810909) (lf 8264979106917989695528) (lf 68723570810909) (lf 68723570810909)) (node (lf 70925010329693) (lf 14764925020) (lf 70925010329693) (lf 70925010329693)) (node (lf 9445872513900345000124) (lf 127558247841886) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1335431) (lf 3195163) (lf 1335431) (lf 1335431)) (node (lf 101716168319113) (lf 125357748936804) (lf 101716168319113) (lf 101716168319113)) (node (lf 8486466154191170060422) (lf 8264979113515059462196) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136905372803301) (lf 891787500392595464) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 11745222791) (lf 3195229) (lf 11745222791) (lf 11745222791)) (node (lf 35737416622121) (lf 8486313005409049673752) (lf 35737416622121) (lf 35737416622121)) (node (lf 132506252353737) (lf 139654084493438) (lf 132506252353737) (lf 132506252353737)) (node (lf 141303419117745) (lf 96766553096206) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 85232590957988797898440714) (lf 878307490654584856) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 8120639541) (lf 8265105201110486532124) (lf 8120639541) (lf 8120639541)) (node (lf 53332555816989) (lf 1044933529370951694) (lf 53332555816989) (lf 53332555816989)) (node (lf 1153058410315284664) (lf 990882085357715492) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1008911880251736216) (lf 1134999473396146216) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 139101174472885) (lf 1080980470076440616) (lf 139101174472885) (lf 139101174472885)) (node (lf 17248821457) (lf 974958) (lf 17248821457) (lf 17248821457)) (node (lf 2105473) (lf 8560289163674697580624) (lf 2105473) (lf 2105473)))) (node (node (node (lf 90169349832837) (lf 3457327) (lf 90169349832837) (lf 90169349832837)) (node (lf 128655344107682) (lf 1035945575126450262) (lf 128655344107682) (lf 128655344107682)) (node (lf 1695949) (lf 1135039059573309492) (lf 1695949) (lf 1695949)) (node (lf 7449976939) (lf 639588120282644492) (lf 7449976939) (lf 7449976939))) (node (node (lf 14026907785) (lf 3539303) (lf 14026907785) (lf 14026907785)) (node (lf 132503030833321) (lf 9150539907251877609496) (lf 132503030833321) (lf 132503030833321)) (node (lf 6241820755) (lf 9372081019704308629600) (lf 6241820755) (lf 6241820755)) (node (lf 2023635) (lf 999877189984567310) (lf 2023635) (lf 2023635))) (node (node (lf 6241361933) (lf 109964250284060) (lf 6241361933) (lf 6241361933)) (node (lf 16711622809) (lf 9298275991627431346204) (lf 16711622809) (lf 16711622809)) (node (lf 139103053717661) (lf 936838887815667748) (lf 139103053717661) (lf 139103053717661)) (node (lf 9372081034554964132026) (lf 8560226095687728234544) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 88253503491431971867082756) (lf 1135014320024813612) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8523358271) (lf 8264952087519248678956) (lf 8523358271) (lf 8523358271)) (node (lf 13134604257418583777378) (lf 1062977067421630568) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 141304359002337))) (node (node (node (lf 11208351879) (lf 3473719) (lf 11208351879) (lf 11208351879)) (node (lf 12684992677) (lf 131956831969382) (lf 12684992677) (lf 12684992677)) (node (lf 15906480269) (lf 1008916280579457088) (lf 15906480269) (lf 15906480269)) (node (lf 139104396091627) (lf 8707655913298387664908) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 3557007385) (lf 3252619) (lf 3557007385) (lf 3557007385)) (node (lf 1466531) (lf 8412471988117571960860) (lf 1466531) (lf 1466531)) (node (lf 1108003719927611542) (lf 9127780360) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8389566517) (lf 127553684439066) (lf 8389566517) (lf 8389566517))) (node (node (lf 52228882915343) (lf 963877533244899358) (lf 52228882915343) (lf 52228882915343)) (node (lf 35738222026781) (lf 8264916056523206393896) (lf 35738222026781) (lf 35738222026781)) (node (lf 105784551419033653416149022) (lf 12617441340) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 141304224768189) (lf 122059079008326) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 8412490009117514285188) (lf 963877534721294388) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 35738356260913) (lf 1080987067414741036) (lf 35738356260913) (lf 35738356260913)) (node (lf 1099008066820260004) (lf 6051225685288554807304) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 9482770506747171700928)))) (node (node (node (node (lf 90119) (lf 3293453) (lf 90119) (lf 90119)) (node (lf 31339370061833) (lf 963877535526600768) (lf 31339370061833) (lf 31339370061833)) (node (lf 680003) (lf 1080969475362652206) (lf 680003) (lf 680003)) (node (lf 66527500738601) (lf 103363220307976) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1206988890263601156) (lf 3162443) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 61027123585039) (lf 9297870665461944008728) (lf 61027123585039) (lf 61027123585039)) (node (lf 1712209) (lf 1008923977697722454) (lf 1712209) (lf 1712209)) (node (lf 13503516619794991923246) (lf 9445777877827245113356) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 204823) (lf 3211649) (lf 204823) (lf 204823)) (node (lf 1564851) (lf 7822257242551085383708) (lf 1564851) (lf 1564851)) (node (lf 8255168603) (lf 1062947927746248716) (lf 8255168603) (lf 8255168603)) (node (lf 2023655) (lf 8707709969688055742500) (lf 2023655) (lf 2023655))) (node (node (lf 1581215) (lf 954855485616971816) (lf 1581215) (lf 1581215)) (node (lf 106115557187765) (lf 8265006128515753967656) (lf 106115557187765) (lf 106115557187765)) (node (lf 6510321745) (lf 14899142750) (lf 6510321745) (lf 6510321745)) (node (lf 2089087) (lf 129757942218856) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1597603) (lf 3440927) (lf 1597603) (lf 1597603)) (node (lf 8560118009301034123428) (lf 138551888470140) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 128106595147913) (lf 7822284277342989189172) (lf 128106595147913) (lf 128106595147913)) (node (lf 136904835899561) (lf 8707800026287440527368) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 9597722761) (lf 3211615) (lf 9597722761) (lf 9597722761)) (node (lf 1369121227842879528) (lf 8264979098121896673304) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 8855446076609906966728) (lf 1080987070099095636) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 1153054011597390000) (lf 108861181181966) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 981871590655615122) (lf 1008913529116033048) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 3825541145) (lf 1080987066340999196) (lf 3825541145) (lf 3825541145)) (node (lf 68725987057693) (lf 806241100657721370) (lf 68725987057693) (lf 68725987057693)) (node (lf 8523849851) (lf 103365904662576) (lf 8523849851) (lf 8523849851))) (node (node (lf 1351843) (lf 878300894926897196) (lf 1351843) (lf 1351843)) (node (lf 139100905971885) (lf 9298167911833444024360) (lf 139100905971885) (lf 139100905971885)) (node (lf 15504023779) (lf 17180917879) (lf 15504023779) (lf 15504023779)) (node (lf 70927023808609) (lf 1062963868651585616) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 2617319431) (lf 3244337) (lf 2617319431) (lf 2617319431)) (node (lf 26941055082509) (lf 1026943873429831776) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695939) (lf 1080969476167958586) (lf 1695939) (lf 1695939)) (node (lf 15906726115) (lf 7674539165976971395084) (lf 15906726115) (lf 15906726115))) (node (node (lf 1450121) (lf 3195245) (lf 1450121) (lf 1450121)) (node (lf 12953460905) (lf 1080987066072563736) (lf 12953460905) (lf 12953460905)) (node (lf 134155184283858) (lf 9372081021903331885156) (lf 134155184283858) (lf 134155184283858)) (node (lf 2056371) (lf 7674584209669826576410) (lf 2056371) (lf 2056371))) (node (node (lf 10537361549) (lf 1026927927893983260) (lf 10537361549) (lf 10537361549)) (node (lf 94905178124558541550665754) (lf 1080958479172468766) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9298167940976811278492) (lf 1062947929356861476) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 70926889558125) (lf 999895881682239536) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 88255274414894044227608580) (lf 109964250431534) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 4228243487) (lf 1080966176693501996) (lf 4228243487) (lf 4228243487)) (node (lf 13134604257418583777316) (lf 135805524623468) (lf 13134604257418583777316) (lf 13134604257418583777316)) (lf 141304358904033))) (node (node (node (lf 7305658333200028598407) (lf 3440955) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15906349229) (lf 136355549569144) (lf 15906349229) (lf 15906349229)) (node (lf 6376005711) (lf 8486511185782886891584) (lf 6376005711) (lf 6376005711)) (node (lf 132507057823949) (lf 108861046964236) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10182836931263069306884) (lf 3449251) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 93091568025198314593337380) (lf 9297915703657241051164) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8120885333) (lf 999873892053663752) (lf 8120885333) (lf 8120885333)) (node (lf 16712114405) (lf 7674737332057157451802) (lf 16712114405) (lf 16712114405))) (node (node (lf 10551960982613777399830) (lf 131954482855966) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 68723570860085) (lf 8412499016312405999656) (lf 68723570860085) (lf 68723570860085)) (node (lf 140202833862815) (lf 1044938479656304700) (lf 140202833862815) (lf 140202833862815)) (node (lf 141304224719085) (lf 140750776959046) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 3154452519) (lf 131954483036212) (lf 3154452519) (lf 3154452519)) (node (lf 96718788228421268288241712) (lf 8486529189186280128556) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 61029942616135) (lf 8559982879317617229832) (lf 61029942616135) (lf 61029942616135)) (lf 9482761497348356702400)))) (node (node (node (node (lf 548883) (lf 3244303) (lf 548883) (lf 548883)) (node (lf 89464347826474012186542088) (lf 131954280783936) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 1859779) (lf 1117002670428586030) (lf 1859779) (lf 1859779)) (node (lf 1621361843598295080) (lf 120955406614536) (lf 1621361843598295080) (lf 1621361843598295080))) (node (node (lf 11611119757) (lf 3211601) (lf 11611119757) (lf 11611119757)) (node (lf 12819243183) (lf 900814493674995736) (lf 12819243183) (lf 12819243183)) (node (lf 184724396580942) (lf 1117015866312949856) (lf 184724396580942) (lf 184724396580942)) (node (lf 132507057856721) (lf 7674539167076483022862) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 3825410057) (lf 107215269134347) (lf 3825410057) (lf 3825410057)) (node (lf 1564823) (lf 7822284264148849655836) (lf 1564823) (lf 1564823)) (node (lf 16846135515) (lf 1153019920293822476) (lf 16846135515) (lf 16846135515)) (node (lf 8658034793) (lf 120957285662756) (lf 8658034793) (lf 8658034793))) (node (node (lf 12953297049) (lf 1026927928699289640) (lf 12953297049) (lf 12953297049)) (node (lf 103916399665325) (lf 1008916278968844328) (lf 103916399665325) (lf 103916399665325)) (node (lf 123710025212113) (lf 15570231400) (lf 123710025212113) (lf 123710025212113)) (node (lf 115457138711704186634616894) (lf 140753327095916) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 73733) (lf 3195173) (lf 73733) (lf 73733)) (node (lf 8560118009301034107016) (lf 1026937276360065108) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1044949476249747592) (lf 9298023803242437673012) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 132506789159081) (lf 8560289124092278980616) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1171593) (lf 3514795) (lf 1171593) (lf 1171593)) (node (lf 132503030849709) (lf 900825488791437336) (lf 132503030849709) (lf 132503030849709)) (node (lf 14698586323) (lf 9150612004428334268512) (lf 14698586323) (lf 14698586323)) (node (lf 1007715) (lf 127552879132686) (lf 1007715) (lf 1007715))) (node (node (lf 1286173) (lf 1116999920173121560) (lf 1286173) (lf 1286173)) (node (lf 12416622761) (lf 8486529180390187106332) (lf 12416622761) (lf 12416622761)) (node (lf 12839492374438441861148) (lf 98416626352154) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 17114833147) (lf 120958090969136) (lf 17114833147) (lf 17114833147))) (node (node (lf 1351717) (lf 954870334929666092) (lf 1351717) (lf 1351717)) (node (lf 9298023808194401697964) (lf 9298275998224501112872) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 8634112179769926238370) (lf 1044949474772582480) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 70926889590849) (lf 9445732885811436437596) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 4764852231) (lf 3375413) (lf 4764852231) (lf 4764852231)) (node (lf 59926672416781) (lf 1117015865977405536) (lf 59926672416781) (lf 59926672416781)) (node (lf 1925315) (lf 1008916280176803898) (lf 1925315) (lf 1925315)) (node (lf 2056427) (lf 9445426597056309575692) (lf 2056427) (lf 2056427))) (node (node (lf 1204243) (lf 3211631) (lf 1204243) (lf 1204243)) (node (lf 8855301943827497320616) (lf 9298194924635115274264) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1761367) (lf 1144052859924365436) (lf 1761367) (lf 1761367)) (node (lf 9224480056518695862450) (lf 8560081968405024210970) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 121506572230797) (lf 1116999920441557020) (lf 121506572230797) (lf 121506572230797)) (node (lf 16845873339) (lf 131954818400286) (lf 16845873339) (lf 16845873339)) (node (lf 53332690034719) (lf 11812134960) (lf 53332690034719) (lf 53332690034719)) (node (lf 68727329366109) (lf 120958896275516) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 95119098552453) (lf 131954482987054) (lf 95119098552453) (lf 95119098552453)) (node (lf 12953575599) (lf 1080969475228434476) (lf 12953575599) (lf 12953575599)) (node (lf 134706081112293) (lf 6493884492663606050824) (lf 134706081112293) (lf 134706081112293)) (lf 141304224751809))) (node (node (node (lf 1188963496369373188) (lf 3350935) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 130304812916909) (lf 1144050657881211000) (lf 130304812916909) (lf 130304812916909)) (node (lf 7449731143) (lf 9371954901322555981888) (lf 7449731143) (lf 7449731143)) (node (lf 139104127590605) (lf 127552744914956) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10182981059645553180676) (lf 3219847) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 846777897163571364) (lf 7822194192156302082076) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 8120885273) (lf 1112516660436992008) (lf 8120885273) (lf 8120885273)) (node (lf 16980549845) (lf 936833392271032346) (lf 16980549845) (lf 16980549845))) (node (node (lf 12819095707) (lf 774711497837576203) (lf 12819095707) (lf 12819095707)) (node (lf 35738221977645) (lf 7084360464600666636328) (lf 35738221977645) (lf 35738221977645)) (node (lf 8265145767599913156766) (lf 13288529990) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 141304224653501) (lf 129756331606096) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 15503532199) (lf 878307492936286266) (lf 15503532199) (lf 15503532199)) (node (lf 11806492703664571351088) (lf 1135039059036438572) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 108203214782563847118798886) (lf 7674584199774221926408) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3318163)))) (node (node (node (node (lf 1204357) (lf 3227925) (lf 1204357) (lf 1204357)) (node (lf 128104447402149) (lf 1144021520621748288) (lf 128104447402149) (lf 128104447402149)) (node (lf 12027736546106338197510) (lf 1144046258425413678) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 132506789404873) (lf 9127706632) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9961448981879698046982) (lf 3342673) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 855780697969049742) (lf 9150359763266782461976) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 16174948559) (lf 131956832010342) (lf 16174948559) (lf 16174948559)) (node (lf 132507057660081) (lf 8117306060842591354894) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 32437673631771) (lf 878296495538143256) (lf 32437673631771) (lf 32437673631771)) (node (lf 9076653869361316282518) (lf 131954818383900) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14967070875) (lf 12013649934) (lf 14967070875) (lf 14967070875)) (node (lf 141303956283577) (lf 11006754852) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1581209) (lf 1116985074618007563) (lf 1581209) (lf 1581209)) (node (lf 139100906021037) (lf 1117002670025932840) (lf 139100906021037) (lf 139100906021037)) (node (lf 17248821471) (lf 15838666860) (lf 17248821471) (lf 17248821471)) (node (lf 1153061709118619838) (lf 9445777909713082318918) (lf 1153061709118619838) (lf 1153061709118619838)))) (node (node (node (lf 303109) (lf 3424553) (lf 303109) (lf 303109)) (node (lf 15772115119) (lf 1135023667417153620) (lf 15772115119) (lf 15772115119)) (node (lf 876623) (lf 1080987067951611956) (lf 876623) (lf 876623)) (node (lf 9150634525732254580904) (lf 7305550241306580729868) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1712271) (lf 3539301) (lf 1712271) (lf 1712271)) (node (lf 12953460911) (lf 131954818351128) (lf 12953460911) (lf 12953460911)) (node (lf 14698569875) (lf 1135039062526099552) (lf 14698569875) (lf 14698569875)) (node (lf 2007267) (lf 8117459183229922230286) (lf 2007267) (lf 2007267))) (node (node (lf 33537051025421) (lf 878296495806578716) (lf 33537051025421) (lf 33537051025421)) (node (lf 12953526425) (lf 9298194926834138529820) (lf 12953526425) (lf 12953526425)) (node (lf 123709890928797) (lf 11006271524) (lf 123709890928797) (lf 123709890928797)) (node (lf 17114816747) (lf 11812061232) (lf 17114816747) (lf 17114816747))) (node (node (lf 55528357437477) (lf 131952938418187) (lf 55528357437477) (lf 55528357437477)) (node (lf 9298023808193998979228) (lf 8412499018511429255212) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 64328745951333) (lf 1153035862407045200) (lf 64328745951333) (lf 64328745951333)) (lf 14167680482238421270592))) (node (node (node (lf 10134560903) (lf 3522869) (lf 10134560903) (lf 10134560903)) (node (lf 59927477723149) (lf 131956697751652) (lf 59927477723149) (lf 59927477723149)) (node (lf 15906513101) (lf 9298185936127558189114) (lf 15906513101) (lf 15906513101)) (node (lf 1639378441399517284) (lf 8707601870102859120652) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 10403111059) (lf 3482023) (lf 10403111059) (lf 10403111059)) (node (lf 417827) (lf 6346436651858344083484) (lf 417827) (lf 417827)) (node (lf 122609976631495) (lf 806234502379896840) (lf 122609976631495) (lf 122609976631495)) (node (lf 8121131093) (lf 108861986488346) (lf 8121131093) (lf 8121131093))) (node (node (lf 14832607389) (lf 878300893987373086) (lf 14832607389) (lf 14832607389)) (node (lf 9224227824150620029082) (lf 6641602578033813061672) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 69825364451415) (lf 1062947930162167856) (lf 69825364451415) (lf 69825364451415)) (node (lf 114852675792889672658288700) (lf 12617367612) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 125906229502117) (lf 878304193998700596) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819226783) (lf 8265096202707324796972) (lf 12819226783) (lf 12819226783)) (node (lf 1099008067021611234) (lf 630578722004631560) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 141303956250849))) (node (node (node (lf 13490135177) (lf 3473729) (lf 13490135177) (lf 13490135177)) (node (lf 130304812884109) (lf 7822122132363240767512) (lf 130304812884109) (lf 130304812884109)) (node (lf 7449731087) (lf 1117024661869101120) (lf 7449731087) (lf 7449731087)) (node (lf 8855504637150434525356) (lf 8117459182130410602508) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 2080563207) (lf 3473789) (lf 2080563207) (lf 2080563207)) (node (lf 1098981675319574692) (lf 6862999529118679597084) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 8120967193) (lf 792710503654096908) (lf 8120967193) (lf 8120967193)) (node (lf 16443416757) (lf 96768029491236) (lf 16443416757) (lf 16443416757))) (node (node (lf 14966579343) (lf 878300894658461736) (lf 14966579343) (lf 14966579343)) (node (lf 68723839311917) (lf 9150395800859894513704) (lf 68723839311917) (lf 68723839311917)) (node (lf 9371950412022486253726) (lf 13959618640) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 139104664395965) (lf 127558113624156) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1384489) (lf 1026927929907249210) (lf 1384489) (lf 1384489)) (node (lf 12953559217) (lf 8486313017503677579310) (lf 12953559217) (lf 12953559217)) (node (lf 1108013067185963206) (lf 738665113061720072) (lf 1108013067185963206) (lf 1108013067185963206)) (lf 3211529))))) (node (node (node (node (node (lf 155653) (lf 3195149) (lf 155653) (lf 155653)) (node (lf 57727649128485) (lf 1144021520219095098) (lf 57727649128485) (lf 57727649128485)) (node (lf 9445602264933595545776) (lf 9297996778346138517550) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 66527500755045) (lf 8191147077034557440008) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 221195) (lf 3227975) (lf 221195) (lf 221195)) (node (lf 34637904994319) (lf 9371648634557661675544) (lf 34637904994319) (lf 34637904994319)) (node (lf 13893165199) (lf 9372081002112122585152) (lf 13893165199) (lf 13893165199)) (node (lf 69826438291503) (lf 990868891218182156) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 14429708439) (lf 3441023) (lf 14429708439) (lf 14429708439)) (node (lf 1515687) (lf 1080962877084827676) (lf 1515687) (lf 1515687)) (node (lf 6376104027) (lf 16577036300) (lf 6376104027) (lf 6376104027)) (node (lf 974935) (lf 8707655926492527198244) (lf 974935) (lf 974935))) (node (node (lf 1302685) (lf 864783491928686632) (lf 1302685) (lf 1302685)) (node (lf 68723570745373) (lf 9150422822457658785832) (lf 68723570745373) (lf 68723570745373)) (node (lf 6510338129) (lf 16577691740) (lf 6510338129) (lf 6510338129)) (node (lf 9445872513899808129212) (lf 129757271130206) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1597575) (lf 3244315) (lf 1597575) (lf 1597575)) (node (lf 128105521160357) (lf 126457260564582) (lf 128105521160357) (lf 128105521160357)) (node (lf 8486466157489704943750) (lf 1080966177230372916) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 132506789388489) (lf 8117504215927661133832) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 11745353871) (lf 3277149) (lf 11745353871) (lf 11745353871)) (node (lf 35737416605737) (lf 9297969744653746339864) (lf 35737416605737) (lf 35737416605737)) (node (lf 15101206729) (lf 1144050658216755320) (lf 15101206729) (lf 15101206729)) (node (lf 1153054011597586640) (lf 8191147080333092323342) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 85232590957989897410068490) (lf 109964250251288) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4362543145) (lf 1080981568782778396) (lf 4362543145) (lf 4362543145)) (node (lf 68725718605853) (lf 1062947927880466446) (lf 68725718605853) (lf 68725718605853)) (node (lf 1121531563521933496) (lf 999889284612472868) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1335331) (lf 1135014319756378152) (lf 1335331) (lf 1335331)) (node (lf 106115557073053) (lf 8486511172588747358248) (lf 106115557073053) (lf 106115557073053)) (node (lf 1153045214564942032) (lf 2023534) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 70927023841401) (lf 8707863116264642429008) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 1105927) (lf 3506479) (lf 1105927) (lf 1105927)) (node (lf 128655344124066) (lf 131955758227542) (lf 128655344124066) (lf 128655344124066)) (node (lf 1679555) (lf 1144046258828066868) (lf 1679555) (lf 1679555)) (node (lf 8255283307) (lf 6936669403027247153164) (lf 8255283307) (lf 8255283307))) (node (node (lf 1450125) (lf 3228009) (lf 1450125) (lf 1450125)) (node (lf 12953460909) (lf 8265105198911463276568) (lf 12953460909) (lf 12953460909)) (node (lf 761941) (lf 1144046262049292388) (lf 761941) (lf 761941)) (node (lf 2023603) (lf 9445777878926756741134) (lf 2023603) (lf 2023603))) (node (node (lf 6241624093) (lf 954870333855924252) (lf 6241624093) (lf 6241624093)) (node (lf 9150449853405299277976) (lf 9372062967922403770396) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 9298167940976811344076) (lf 936847139790258212) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 2072701) (lf 8707800048277673082928) (lf 2072701) (lf 2072701))) (node (node (lf 88255274414894044227608610) (lf 1144021519279570988) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4228341807) (lf 1080962878158569516) (lf 4228341807) (lf 4228341807)) (node (lf 107598678076773038304280612) (lf 127555362209896) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 141304359002305))) (node (node (node (lf 13355835527) (lf 3522871) (lf 13355835527) (lf 13355835527)) (node (lf 11611185293) (lf 1117019164512288870) (lf 11611185293) (lf 11611185293)) (node (lf 1062970472298815628) (lf 131954818678848) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 132507057873069) (lf 792710507613519884) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 5704491033) (lf 3375481) (lf 5704491033) (lf 5704491033)) (node (lf 1466515) (lf 8486258964412544385052) (lf 1466515) (lf 1466515)) (node (lf 1108007568553853078) (lf 16577003528) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 7852564565) (lf 129752707727386) (lf 7852564565) (lf 7852564565))) (node (node (lf 52231030431771) (lf 1008913529518686238) (lf 52231030431771) (lf 52231030431771)) (node (lf 68723839311931) (lf 6641611585233067819048) (lf 68723839311931) (lf 68723839311931)) (node (lf 105785658228184424664121374) (lf 16577429564) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 139105067180253) (lf 127556637229126) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 8412526037914533249156) (lf 1008913530995081268) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 70922862583857) (lf 9150593961442522431532) (lf 70922862583857) (lf 70922862583857)) (node (lf 1099008067021611172) (lf 6936669400828223897608) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 9482770506747171569856)))) (node (node (node (node (lf 155655) (lf 3326221) (lf 155655) (lf 155655)) (node (lf 57727649128457) (lf 1008913531800387648) (lf 57727649128457) (lf 57727649128457)) (node (lf 811075) (lf 9298023799943902789678) (lf 811075) (lf 811075)) (node (lf 1621361843598311524) (lf 8560136001704948105224) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 1206988891270258698) (lf 3195211) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 11142112670088899641358) (lf 6641584554839210524696) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 184724396580942) (lf 131955758268502) (lf 184724396580942) (lf 184724396580942)) (node (lf 13503584176538449985582) (lf 1062926485256241164) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1677910025) (lf 3277185) (lf 1677910025) (lf 1677910025)) (node (lf 1466535) (lf 8264979100320919928860) (lf 1466535) (lf 1466535)) (node (lf 6376087579) (lf 76973196337164) (lf 6376087579) (lf 6376087579)) (node (lf 2023639) (lf 846766897281597476) (lf 2023639) (lf 2023639))) (node (node (lf 1843359) (lf 954870334661230632) (lf 1843359) (lf 1843359)) (node (lf 106115557187757) (lf 9150449844055423057960) (lf 106115557187757) (lf 106115557187757)) (node (lf 8657838173) (lf 16577708126) (lf 8657838173) (lf 8657838173)) (node (lf 70927023825007) (lf 15570157672) (lf 70927023825007) (lf 70927023825007)))) (node (node (node (lf 873787397950718084) (lf 3490079) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8560081976655523119240) (lf 139651400097918) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 128107132035209) (lf 8265006135112823734324) (lf 128107132035209) (lf 128107132035209)) (node (lf 128108474212521) (lf 936823496666382344) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1171597) (lf 3277151) (lf 1171597) (lf 1171597)) (node (lf 1369129474381430828) (lf 8486340027006813945880) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 6107603027) (lf 9150593983432754987092) (lf 6107603027) (lf 6107603027)) (node (lf 1153054011328954544) (lf 114358739402766) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 981886983952629915) (lf 1026927927625547800) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 8120639529) (lf 9150593952646429409308) (lf 8120639529) (lf 8120639529)) (node (lf 68725718556701) (lf 846775146571595802) (lf 68725718556701) (lf 68725718556701)) (node (lf 8389615675) (lf 8707709976285125509168) (lf 8389615675) (lf 8389615675))) (node (node (lf 15235063971) (lf 878304193461829676) (lf 15235063971) (lf 15235063971)) (node (lf 139100905971869) (lf 1080989266169593896) (lf 139100905971869) (lf 139100905971869)) (node (lf 15369789603) (lf 17181892736) (lf 15369789603) (lf 15369789603)) (node (lf 70927023808577) (lf 9445795929609149972560) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 4764803079) (lf 3260721) (lf 4764803079) (lf 4764803079)) (node (lf 59926672416805) (lf 1035951072684589152) (lf 59926672416805) (lf 59926672416805)) (node (lf 1794255) (lf 9150449853951027707962) (lf 1794255) (lf 1794255)) (node (lf 16846266603) (lf 8117261023746805940236) (lf 16846266603) (lf 16846266603))) (node (node (lf 1712265) (lf 3309933) (lf 1712265) (lf 1712265)) (node (lf 132504104607913) (lf 9150593950447406153752) (lf 132504104607913) (lf 132504104607913)) (node (lf 16376307922) (lf 1144046262183510118) (lf 16376307922) (lf 16376307922)) (node (lf 1859795) (lf 96767358402586) (lf 1859795) (lf 1859795))) (node (node (lf 12684861595) (lf 1035935127148740636) (lf 12684861595) (lf 12684861595)) (node (lf 11585104750433446281242) (lf 8264952079822667284510) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 9298154428528259072156) (lf 98417297440804) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 70926889492573) (lf 8707908134668730171440) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 95119098552483) (lf 1008913530592428078) (lf 95119098552483) (lf 95119098552483)) (node (lf 8523341871) (lf 9297996777246626889772) (lf 8523341871) (lf 8523341871)) (node (lf 130307766132963) (lf 1153051258992459884) (lf 130307766132963) (lf 130307766132963)) (lf 141304358904001))) (node (node (node (lf 1122313) (lf 3506491) (lf 1122313) (lf 1122313)) (node (lf 15906218125) (lf 138554572824700) (lf 15906218125) (lf 15906218125)) (node (lf 7449747535) (lf 1080987068756918336) (lf 7449747535) (lf 7449747535)) (node (lf 132507057823917) (lf 114358605185036) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10182981046451145162756) (lf 3473785) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 103916265447589) (lf 6641602571436743295004) (lf 103916265447589) (lf 103916265447589)) (node (lf 5839167513) (lf 1044909887320383496) (lf 5839167513) (lf 5839167513)) (node (lf 16712114389) (lf 8117504225823265783834) (lf 16712114389) (lf 16712114389))) (node (node (lf 10551960982613777367054) (lf 1116999920575774750) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 33539064438813) (lf 9150368779262130241576) (lf 33539064438813) (lf 33539064438813)) (node (lf 140202699579599) (lf 103366106398780) (lf 140202699579599) (lf 140202699579599)) (node (lf 141304224719069) (lf 120960238452816) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 6912548903) (lf 1116999922052169780) (lf 6912548903) (lf 6912548903)) (node (lf 11806492703664705601592) (lf 9150611975841031946284) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 57731273252903) (lf 6493992579054663139336) (lf 57731273252903) (lf 57731273252903)) (lf 3162371)))) (node (node (node (node (lf 548899) (lf 3293455) (lf 548899) (lf 548899)) (node (lf 89464347826477860678565896) (lf 131954483134528) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1630279) (lf 8486511175887282241582) (lf 1630279) (lf 1630279)) (node (lf 132506789404901) (lf 122054918258696) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 13758734477) (lf 3244369) (lf 13758734477) (lf 13758734477)) (node (lf 11879702671) (lf 7822194189957278826520) (lf 11879702671) (lf 11879702671)) (node (lf 184724396580942) (lf 1035953272043389028) (lf 184724396580942) (lf 184724396580942)) (node (lf 132507057856689) (lf 6493992582353198022670) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10268893321) (lf 123158389325835) (lf 10268893321) (lf 10268893321)) (node (lf 2023615) (lf 1080969474154692636) (lf 2023615) (lf 2023615)) (node (lf 14832853147) (lf 806234502782550030) (lf 14832853147) (lf 14832853147)) (node (lf 8121032761) (lf 122056797306916) (lf 8121032761) (lf 8121032761))) (node (node (lf 1581213) (lf 1035935127954047016) (lf 1581213) (lf 1581213)) (node (lf 103916399665309) (lf 1026930677478359080) (lf 103916399665309) (lf 103916399665309)) (node (lf 141302345490653) (lf 16577790056) (lf 141302345490653) (lf 141302345490653)) (node (lf 141304358985951) (lf 17180917870) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 2483101701) (lf 3309861) (lf 2483101701) (lf 2483101701)) (node (lf 12550791341) (lf 1035944475614822484) (lf 12550791341) (lf 12550791341)) (node (lf 127556839325832) (lf 9371810779537410097204) (lf 127556839325832) (lf 127556839325832)) (node (lf 136904835670185) (lf 8707908112678497615880) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 11879440521) (lf 3375461) (lf 11879440521) (lf 11879440521)) (node (lf 106114751783081) (lf 7822284261949826400280) (lf 106114751783081) (lf 106114751783081)) (node (lf 14295916691) (lf 9298185957018279116896) (lf 14295916691) (lf 14295916691)) (node (lf 111830139851395718072385586) (lf 129751902421006) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1946378253) (lf 1135014318682636312) (lf 1946378253) (lf 1946378253)) (node (lf 12416622745) (lf 9150611967044938924060) (lf 12416622745) (lf 12416622745)) (node (lf 12839492372788973043740) (lf 135800021696538) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 16980599019) (lf 122057602613296) (lf 16980599019) (lf 16980599019))) (node (node (lf 24741763391523) (lf 1008913530458210348) (lf 24741763391523) (lf 24741763391523)) (node (lf 9298023808194401697948) (lf 9372062974519473537064) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1876069) (lf 1062963873282097232) (lf 1876069) (lf 1876069)) (node (lf 70926889394241) (lf 9445777921807710224476) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 4764917767) (lf 3391797) (lf 4764917767) (lf 4764917767)) (node (lf 33538124849165) (lf 1135030264486920288) (lf 33538124849165) (lf 33538124849165)) (node (lf 1925339) (lf 8486511182484352008250) (lf 1925339) (lf 1925339)) (node (lf 1941613) (lf 90169349013516) (lf 1941613) (lf 1941613))) (node (node (lf 188435) (lf 3285391) (lf 188435) (lf 188435)) (node (lf 1466419) (lf 1144046256949018648) (lf 1466419) (lf 1466419)) (node (lf 5839151175) (lf 98418102820912) (lf 5839151175) (lf 5839151175)) (node (lf 2007157) (lf 103364428267546) (lf 2007157) (lf 2007157))) (node (node (lf 121508719730843) (lf 1135014318951071772) (lf 121508719730843) (lf 121508719730843)) (node (lf 138001394393243) (lf 8265105202209998159902) (lf 138001394393243) (lf 138001394393243)) (node (lf 69825498701911) (lf 16577331248) (lf 69825498701911) (lf 69825498701911)) (node (lf 68726792364093) (lf 122058407919676) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 125905692598437) (lf 1116999921649516590) (lf 125905692598437) (lf 125905692598437)) (node (lf 17114341567) (lf 9298023798844391161900) (lf 17114341567) (lf 17114341567)) (node (lf 130307766132901) (lf 76974940848136) (lf 130307766132901) (lf 130307766132901)) (lf 141304224686305))) (node (node (node (lf 1188972292462395396) (lf 3375425) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 103915460010125) (lf 1144052856904466556) (lf 103915460010125) (lf 103915460010125)) (node (lf 5302181903) (lf 9298185939426093072448) (lf 5302181903) (lf 5302181903)) (node (lf 139104127590573) (lf 129751768203276) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 2080579607) (lf 3375485) (lf 2080579607) (lf 2080579607)) (node (lf 9002857885867424759972) (lf 8264916049926136627228) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8120967253) (lf 98415418392584) (lf 8120967253) (lf 8120967253)) (node (lf 16980549813) (lf 8191345245313766752282) (lf 16980549813) (lf 16980549813))) (node (node (lf 14966579355) (lf 774711499381112872) (lf 14966579355) (lf 14966579355)) (node (lf 35738221977629) (lf 8264952085320225423400) (lf 35738221977629) (lf 35738221977629)) (node (lf 9371954918371161194654) (lf 16577511494) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 141304224522429) (lf 13959544912) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 15503515811) (lf 109964250529850) (lf 15503515811) (lf 15503515811)) (node (lf 12953575613) (lf 1144046258291195948) (lf 12953575613) (lf 12953575613)) (node (lf 108203214755541699262988326) (lf 8117306057544056471560) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3547567)))) (node (node (node (node (lf 1335429) (lf 3277077) (lf 1335429) (lf 1335429)) (node (lf 101716705222821) (lf 116561655914580) (lf 101716705222821) (lf 101716705222821)) (node (lf 8486466157489772093634) (lf 9298276001523035996206) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 132506789404841) (lf 140746616209416) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 9961593097067773902854) (lf 3227987) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1450033) (lf 6862999526919656341528) (lf 1450033) (lf 1450033)) (node (lf 14027432137) (lf 1117019164847833190) (lf 14027432137) (lf 14027432137)) (node (lf 141303419314385) (lf 8191093037137563779086) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 50031738724379) (lf 878297595049787416) (lf 50031738724379) (lf 50031738724379)) (node (lf 1515577) (lf 1117002669220626460) (lf 1515577) (lf 1515577)) (node (lf 14698569883) (lf 9530433550) (lf 14698569883) (lf 14698569883)) (node (lf 141303956185273) (lf 140748495257636) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1843353) (lf 1116985074618228776) (lf 1843353) (lf 1843353)) (node (lf 139100906021021) (lf 1135017068535447592) (lf 139100906021021) (lf 139100906021021)) (node (lf 141302345474257) (lf 16577822828) (lf 141302345474257) (lf 141302345474257)) (node (lf 9445881521099733975230) (lf 8191345275000580702288) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 9463472261) (lf 3457321) (lf 9463472261) (lf 9463472261)) (node (lf 102266259734690) (lf 1144030866671910996) (lf 102266259734690) (lf 102266259734690)) (node (lf 647179) (lf 9298167918430513791028) (lf 647179) (lf 647179)) (node (lf 9150666052579047833768) (lf 8190993956846249820172) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 14027202703) (lf 3359079) (lf 14027202703) (lf 14027202703)) (node (lf 132504104607919) (lf 1117002668952191000) (lf 132504104607919) (lf 132504104607919)) (node (lf 8043744303020015894674) (lf 1144046261780856928) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2007251) (lf 891790798927478798) (lf 2007251) (lf 2007251))) (node (node (lf 51129237069837) (lf 878300893853155356) (lf 51129237069837) (lf 51129237069837)) (node (lf 16711688377) (lf 1117024659453181980) (lf 16711688377) (lf 16711688377)) (node (lf 139103322218701) (lf 12013830180) (lf 139103322218701) (lf 139103322218701)) (node (lf 17114816731) (lf 140749300564016) (lf 17114816731) (lf 17114816731))) (node (node (lf 55528894308389) (lf 131952938606636) (lf 55528894308389) (lf 55528894308389)) (node (lf 4362592315) (lf 1080959579623637036) (lf 4362592315) (lf 4362592315)) (node (lf 59930430971941) (lf 1044956071842349148) (lf 59930430971941) (lf 59930430971941)) (lf 14167680481138641207360))) (node (node (node (lf 11208302727) (lf 3359031) (lf 11208302727) (lf 11208302727)) (node (lf 11879686309) (lf 1117018065000661092) (lf 11879686309) (lf 11879686309)) (node (lf 14027432077) (lf 9150620990736868098106) (lf 14027432077) (lf 14027432077)) (node (lf 1639370194860933164) (lf 96766418878476) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 14161207443) (lf 3359091) (lf 14161207443) (lf 14161207443)) (node (lf 417811) (lf 6641584557038233780252) (lf 417811) (lf 417811)) (node (lf 122609976533143) (lf 738665113665699848) (lf 122609976533143) (lf 122609976533143)) (node (lf 8121131061) (lf 114359544709146) (lf 8121131061) (lf 8121131061))) (node (node (lf 121508719730829) (lf 878307491057238046) (lf 121508719730829) (lf 121508719730829)) (node (lf 1548349) (lf 6862963506918730334248) (lf 1548349) (lf 1548349)) (node (lf 69825364451359) (lf 98418102747184) (lf 69825364451359) (lf 69825364451359)) (node (lf 114852565098911132447113276) (lf 140750105870396) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 125906229436549) (lf 878307492533633076) (lf 125906229436549) (lf 125906229436549)) (node (lf 17114325167) (lf 9150539918246993887276) (lf 17114325167) (lf 17114325167)) (node (lf 9003074085041039229092) (lf 78074452492296) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 141303956250817))) (node (node (node (lf 13490266249) (lf 3522881) (lf 13490266249) (lf 13490266249)) (node (lf 8707709976289488437388) (lf 7895909108658213191704) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14027448519) (lf 1135039060378615872) (lf 14027448519) (lf 14027448519)) (node (lf 9298240007368015970476) (lf 8117504218126684389388) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 5838725143) (lf 3539325) (lf 5838725143) (lf 5838725143)) (node (lf 516153) (lf 7084360458003596869660) (lf 516153) (lf 516153)) (node (lf 12691900407449786155032) (lf 806241099718197260) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 9298276040562678857908) (lf 7305703376888051138596) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 14966841503) (lf 837761893560287243) (lf 14966841503) (lf 14966841503)) (node (lf 68723839311901) (lf 9297969753449839362088) (lf 68723839311901) (lf 68723839311901)) (node (lf 1843297) (lf 16577593424) (lf 1843297) (lf 1843297)) (node (lf 139104127525053) (lf 129757136912476) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 26940786663433) (lf 1035935129162006586) (lf 26940786663433) (lf 26940786663433)) (node (lf 17248559293) (lf 9150395804158429397038) (lf 17248559293) (lf 17248559293)) (node (lf 1108013067185963174) (lf 9445471630853560107016) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 3227913))))) (node (node (node (node (node (lf 286725) (lf 3244301) (lf 286725) (lf 286725)) (node (lf 57728185999397) (lf 109964250579008) (lf 57728185999397) (lf 57728185999397)) (node (lf 1597507) (lf 8265006131814288850990) (lf 1597507) (lf 1597507)) (node (lf 57731273498665) (lf 8560081958509419560968) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1155085) (lf 3260743) (lf 1155085) (lf 1155085)) (node (lf 61026184060943) (lf 8264852997332330070040) (lf 61026184060943) (lf 61026184060943)) (node (lf 14966972559) (lf 1008922878186094676) (lf 14966972559) (lf 14966972559)) (node (lf 13503584176538450182222) (lf 9445723834631716569100) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 14429642887) (lf 3473791) (lf 14429642887) (lf 14429642887)) (node (lf 1515671) (lf 9150395794262824747036) (lf 1515671) (lf 1515671)) (node (lf 6241869851) (lf 936847138179645452) (lf 6241869851) (lf 6241869851)) (node (lf 2040055) (lf 792723701753053220) (lf 2040055) (lf 2040055))) (node (node (lf 12953313437) (lf 878307491728326696) (lf 12953313437) (lf 12953313437)) (node (lf 95509714830349899919622172) (lf 9297996775047603634216) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 8657838175) (lf 14898937907) (lf 8657838175) (lf 8657838175)) (node (lf 9335178535360133824700) (lf 14899069022) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1335443) (lf 3277083) (lf 1335443) (lf 1335443)) (node (lf 128104447385737) (lf 16107765955) (lf 128104447385737) (lf 128104447385737)) (node (lf 128107132035271) (lf 9150422829054728552500) (lf 128107132035271) (lf 128107132035271)) (node (lf 132506789388457) (lf 8191291192222633558024) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 13892968591) (lf 3342685) (lf 13892968591) (lf 13892968591)) (node (lf 11215908654132681343016) (lf 900822190256504856) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 16174948553) (lf 8265105231896812109908) (lf 16174948553) (lf 16174948553)) (node (lf 1153054011597586608) (lf 792711607125147662) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 102814874558611) (lf 954870333587488792) (lf 102814874558611) (lf 102814874558611)) (node (lf 4362543129) (lf 9150548916650155622428) (lf 4362543129) (lf 4362543129)) (node (lf 68725987057749) (lf 98415821045774) (lf 68725987057749) (lf 68725987057749)) (node (lf 1153058410315186360) (lf 1062939679395774500) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10699552943005363372067) (lf 1144021519011135528) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 139101174472877) (lf 1080987067146305576) (lf 139101174472877) (lf 139101174472877)) (node (lf 6913040483) (lf 17180917811) (lf 6913040483) (lf 6913040483)) (node (lf 70927023841377) (lf 9445732879214366670928) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 1006706695) (lf 3178801) (lf 1006706695) (lf 1006706695)) (node (lf 1417261) (lf 1117010368419266646) (lf 1417261) (lf 1417261)) (node (lf 1794253) (lf 9298276004821570879540) (lf 1794253) (lf 1794253)) (node (lf 7449960547) (lf 84671790792716) (lf 7449960547) (lf 7449960547))) (node (node (lf 1712269) (lf 3309929) (lf 1712269) (lf 1712269)) (node (lf 132504104607917) (lf 9150548914451132366872) (lf 132504104607917) (lf 132504104607917)) (node (lf 134155184283858) (lf 9298276031209849946212) (lf 134155184283858) (lf 134155184283858)) (node (lf 2056419) (lf 6493992588950267789338) (lf 2056419) (lf 2056419))) (node (node (lf 51131384569869) (lf 963877533110681628) (lf 51131384569869) (lf 51131384569869)) (node (lf 1531963) (lf 9372080982320913285148) (lf 1531963) (lf 1531963)) (node (lf 8265136760400524181660) (lf 936838890433151012) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 70926889607277) (lf 990888682427482160) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 88255274414891845003001860) (lf 878300895061114926) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4228341791) (lf 9297969755648862617644) (lf 4228341791) (lf 4228341791)) (node (lf 13134568226422340206628) (lf 1153049059969204328) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 141304358969585))) (node (node (node (lf 13355901063) (lf 3359035) (lf 13355901063) (lf 13355901063)) (node (lf 15906218149) (lf 1135033563021803622) (lf 15906218149) (lf 15906218149)) (node (lf 1695823) (lf 1117002671636545600) (lf 1695823) (lf 1695823)) (node (lf 139104127639781) (lf 103363488743436) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 5704687641) (lf 3408249) (lf 5704687641) (lf 5704687641)) (node (lf 1482805) (lf 1080956280014962716) (lf 1482805) (lf 1482805)) (node (lf 9076798001593970114710) (lf 936847137911209992) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7852564533) (lf 10335666202) (lf 7852564533) (lf 7852564533))) (node (node (lf 52228882882575) (lf 1035935127282958366) (lf 52228882882575) (lf 52228882882575)) (node (lf 33539064504365) (lf 7084333443002902364200) (lf 33539064504365) (lf 33539064504365)) (node (lf 105785658228184424395685918) (lf 990895284127760444) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 139105067180221) (lf 129755660517446) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 8412526040113556504708) (lf 1026927929504596020) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 35738222010417) (lf 9298167914032467279916) (lf 35738222010417) (lf 35738222010417)) (node (lf 1892455) (lf 84671522357256) (lf 1892455) (lf 1892455)) (lf 9482770506746634698944)))) (node (node (node (node (lf 286727) (lf 3162383) (lf 286727) (lf 286727)) (node (lf 89462576903014139050622984) (lf 1026927930309902400) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1630403) (lf 1026930677881012270) (lf 1630403) (lf 1630403)) (node (lf 1621353597059760168) (lf 108860778528776) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 9887652997285959254020) (lf 3342667) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 11142328850567662002214) (lf 6862945483724127797272) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 184724396580942) (lf 1117010368754810966) (lf 184724396580942) (lf 184724396580942)) (node (lf 13503584176538181550126) (lf 6936669404126758780942) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 3825410057) (lf 3309953) (lf 3825410057) (lf 3825410057)) (node (lf 1466519) (lf 1080966175619760156) (lf 1466519) (lf 1466519)) (node (lf 14967087323) (lf 98415686828044) (lf 14967087323) (lf 14967087323)) (node (lf 2039929) (lf 108862657576996) (lf 2039929) (lf 2039929))) (node (node (lf 15101075615) (lf 963877533915988008) (lf 15101075615) (lf 15101075615)) (node (lf 106115557187741) (lf 9298023796645367906344) (lf 106115557187741) (lf 106115557187741)) (node (lf 70925010313297) (lf 15570108467) (lf 70925010313297) (lf 70925010313297)) (node (lf 70927023726687) (lf 140753058660456) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 1089541) (lf 3391779) (lf 1089541) (lf 1089541)) (node (lf 8560118005452542083208) (lf 963886881576763476) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 127557309112518) (lf 1080969475765305396) (lf 127557309112518) (lf 127557309112518)) (node (lf 136905372803273) (lf 9445669789237164769288) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 11879440525) (lf 3318163) (lf 11879440525) (lf 11879440525)) (node (lf 1369129474381430824) (lf 9150422813661565763608) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 102157552558725185994768402) (lf 1080987070233313366) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 9445818463007429755056) (lf 120955809267726) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 981886983818403986) (lf 1035935126880305176) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 8120639513) (lf 9298167905236374257692) (lf 8120639513) (lf 8120639513)) (node (lf 12839492374438441861204) (lf 12013748250) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 8523833435) (lf 108863462883376) (lf 8523833435) (lf 8523833435))) (node (node (lf 1368227) (lf 878307491996762156) (lf 1368227) (lf 1368227)) (node (lf 139100905906333) (lf 1117024660258488360) (lf 139100905906333) (lf 139100905906333)) (node (lf 15772475619) (lf 1062958375723958342) (lf 15772475619) (lf 15772475619)) (node (lf 70927023611969) (lf 1153035862406971472) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 1543626759) (lf 3309873) (lf 1543626759) (lf 1543626759)) (node (lf 33538393350157) (lf 131956428505155) (lf 33538393350157) (lf 33538393350157)) (node (lf 1925327) (lf 9298023806540972556346) (lf 1925327) (lf 1925327)) (node (lf 1941739) (lf 8191048000041778364428) (lf 1941739) (lf 1941739))) (node (node (lf 1712305) (lf 3342701) (lf 1712305) (lf 1712305)) (node (lf 16174686377) (lf 9298167903037351002136) (lf 16174686377) (lf 16174686377)) (node (lf 134155184283858) (lf 1135043461646352504) (lf 134155184283858) (lf 134155184283858)) (node (lf 1859763) (lf 7674638252865355120666) (lf 1859763) (lf 1859763))) (node (node (lf 14832345243) (lf 131951864864796) (lf 14832345243) (lf 14832345243)) (node (lf 12819341499) (lf 8486313008707584557086) (lf 12819341499) (lf 12819341499)) (node (lf 9298167940976408625308) (lf 11811577904) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 70926889492541) (lf 108864268189756) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 125905424130211) (lf 1026927929101942830) (lf 125905424130211) (lf 125905424130211)) (node (lf 8523341855) (lf 8265006130714777223212) (lf 8523341855) (lf 8523341855)) (node (lf 128108474425509) (lf 140749501890670) (lf 128108474425509) (lf 128108474425509)) (lf 141304224751857))) (node (node (node (lf 22541666164743) (lf 3522875) (lf 22541666164743) (lf 22541666164743)) (node (lf 103915728511141) (lf 139654084452478) (lf 103915728511141) (lf 103915728511141)) (node (lf 5436465167) (lf 9150593972437638709312) (lf 5436465167) (lf 5436465167)) (node (lf 139104396091565) (lf 120955675049996) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10182981059645553180690) (lf 3539321) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 134702591025317) (lf 6862963500321660567580) (lf 134702591025317) (lf 134702591025317)) (node (lf 8120967255) (lf 1044933528968298504) (lf 8120967255) (lf 8120967255)) (node (lf 16712114357) (lf 8191291202118238208026) (lf 16712114357) (lf 16712114357))) (node (node (lf 10671579287) (lf 1135014319085289502) (lf 10671579287) (lf 10671579287)) (node (lf 68723570860077) (lf 9297942731852075089960) (lf 68723570860077) (lf 68723570860077)) (node (lf 140202699579551) (lf 13288128563) (lf 140202699579551) (lf 140202699579551)) (node (lf 141304224719037) (lf 122059750096976) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 6912598055) (lf 1135014320561684532) (lf 6912598055) (lf 6912598055)) (node (lf 11806492703664705601584) (lf 9371972904725949218860) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 61029808365639) (lf 6936714436824497684488) (lf 61029808365639) (lf 61029808365639)) (lf 3195139)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326223) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 97318121824421) (lf 1116999922857476160) (lf 97318121824421) (lf 97318121824421)) (node (lf 12027736550504854511682) (lf 9150620984139798331438) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 128108608659657) (lf 127552476479496) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 918828892453707908) (lf 3260753) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 11745419407) (lf 8264916047727113371672) (lf 11745419407) (lf 11745419407)) (node (lf 22549364817) (lf 131956697792612) (lf 22549364817) (lf 22549364817)) (node (lf 141303419347153) (lf 6936714440123032567822) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 12416393353) (lf 878287699444989976) (lf 12416393353) (lf 12416393353)) (node (lf 1368215) (lf 963880281889751068) (lf 1368215) (lf 1368215)) (node (lf 14967070931) (lf 846775145766289422) (lf 14967070931) (lf 14967070931)) (node (lf 113643749955258445950943288) (lf 127554355527716) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1843357) (lf 131952670171176) (lf 1843357) (lf 1843357)) (node (lf 139100906021045) (lf 1035937876733116456) (lf 139100906021045) (lf 139100906021045)) (node (lf 15101321437) (lf 15838576691) (lf 15101321437) (lf 15101321437)) (node (lf 141304358756543) (lf 8117504250012521594950) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 106501) (lf 3375401) (lf 106501) (lf 106501)) (node (lf 15772016813) (lf 131955624009812) (lf 15772016813) (lf 15772016813)) (node (lf 127557309112456) (lf 954873084245606452) (lf 127557309112456) (lf 127557309112456)) (node (lf 9150666052579048063144) (lf 6493893502061884063756) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 14026924169) (lf 3391845) (lf 14026924169) (lf 14026924169)) (node (lf 11879702697) (lf 963880281621315608) (lf 11879702697) (lf 11879702697)) (node (lf 14698602707) (lf 9150621011627589025888) (lf 14698602707) (lf 14698602707)) (node (lf 2023669) (lf 9530359822) (lf 2023669) (lf 2023669))) (node (node (lf 4093878299) (lf 1144021517937393688) (lf 4093878299) (lf 4093878299)) (node (lf 16711622837) (lf 1080990364875931676) (lf 16711622837) (lf 16711622837)) (node (lf 139103322218715) (lf 1153006175593095194) (lf 139103322218715) (lf 139103322218715)) (node (lf 16980599003) (lf 127555160834096) (lf 16980599003) (lf 16980599003))) (node (node (lf 55528088969251) (lf 1026927928967725100) (lf 55528088969251) (lf 55528088969251)) (node (lf 9298023808194401632412) (lf 9372080988917983051816) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 59930430972003) (lf 1153035862406725683) (lf 59930430972003) (lf 59930430972003)) (node (lf 70926620958785) (lf 9445777922907221852254) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 4765048839) (lf 3424565) (lf 4765048839) (lf 4765048839)) (node (lf 59927477723173) (lf 1144037463741677664) (lf 59927477723173) (lf 59927477723173)) (node (lf 1053962173398220994) (lf 9150593969139103825978) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 68726792478821) (lf 7674584201973245181964) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 221203) (lf 3309935) (lf 221203) (lf 221203)) (node (lf 434227) (lf 1080950782456741916) (lf 434227) (lf 434227)) (node (lf 6376054855) (lf 806221308240166920) (lf 6376054855) (lf 6376054855)) (node (lf 8389599349) (lf 8117414153830718210074) (lf 8389599349) (lf 8389599349))) (node (node (lf 12684861581) (lf 1144021518205829148) (lf 12684861581) (lf 12684861581)) (node (lf 12819325083) (lf 8486511167091189219358) (lf 12819325083) (lf 12819325083)) (node (lf 53332690001951) (lf 936847140595564592) (lf 53332690001951) (lf 53332690001951)) (node (lf 114852675792889672658419804) (lf 127555966140476) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 125906229469349) (lf 1135014320159031342) (lf 125906229469349) (lf 125906229469349)) (node (lf 12819325103) (lf 954873083708735532) (lf 12819325103) (lf 12819325103)) (node (lf 134705812644005) (lf 8559919828922833928200) (lf 134705812644005) (lf 134705812644005)) (lf 141304224686273))) (node (node (node (lf 1188972293469052932) (lf 3408193) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 130304812884133) (lf 6862891440528599253016) (lf 130304812884133) (lf 130304812884133)) (node (lf 7449862223) (lf 9298194946625347829824) (lf 7449862223) (lf 7449862223)) (node (lf 9298240007368016167116) (lf 9396142092) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 5838675991) (lf 3391869) (lf 5838675991) (lf 5838675991)) (node (lf 1098981675520925874) (lf 1080958479038251036) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 6510256153) (lf 806222408020246540) (lf 6510256153) (lf 6510256153)) (node (lf 16443547861) (lf 9445723842328297963546) (lf 16443547861) (lf 16443547861))) (node (node (lf 10671546511) (lf 878296496611885096) (lf 10671546511) (lf 10671546511)) (node (lf 68723839311925) (lf 8486313014205142695976) (lf 68723839311925) (lf 68723839311925)) (node (lf 9371954918371161129118) (lf 13959299123) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 139104664527069) (lf 140751448047696) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 15503581351) (lf 954870335869190202) (lf 15503581351) (lf 15503581351)) (node (lf 17248559295) (lf 6862999539014284247086) (lf 17248559295) (lf 17248559295)) (node (lf 128108608643271) (lf 8191093033839028895752) (lf 128108608643271) (lf 128108608643271)) (lf 3383707)))) (node (node (node (node (lf 1597573) (lf 3326229) (lf 1597573) (lf 1597573)) (node (lf 97318121808009) (lf 117661167542358) (lf 97318121808009) (lf 97318121808009)) (node (lf 7896134315035445444742) (lf 7084387492795500675124) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136904835915977) (lf 7674737322161552801800) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 9961593105863866925062) (lf 3227993) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 26941189365801) (lf 7084360455804573614104) (lf 26941189365801) (lf 26941189365801)) (node (lf 15101206733) (lf 136355549610104) (lf 15101206733) (lf 15101206733)) (node (lf 141303419314353) (lf 8707601871202370748430) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 85232590831888008332066826) (lf 878300893584719896) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4362543157) (lf 8265096193911231774748) (lf 4362543157) (lf 4362543157)) (node (lf 16846119067) (lf 16577052686) (lf 16846119067) (lf 16846119067)) (node (lf 1153058410315284712) (lf 8117504231320823922724) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 15101075609) (lf 1116999921246863400) (lf 15101075609) (lf 15101075609)) (node (lf 106115557138605) (lf 1144024267790204968) (lf 106115557138605) (lf 106115557138605)) (node (lf 15101305041) (lf 901171) (lf 15101305041) (lf 15101305041)) (node (lf 1153061708849987774) (lf 8560280156475442823248) (lf 1153061708849987774) (lf 1153061708849987774)))) (node (node (node (lf 11074084997) (lf 3522857) (lf 11074084997) (lf 11074084997)) (node (lf 128654538801314) (lf 1008923977362178134) (lf 128654538801314) (lf 128654538801314)) (node (lf 876635) (lf 9298185932829023305780) (lf 876635) (lf 876635)) (node (lf 9150666052578913616040) (lf 8559928838321111941132) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1155209) (lf 3408231) (lf 1155209) (lf 1155209)) (node (lf 16174686383) (lf 7896161310237346398232) (lf 16174686383) (lf 16174686383)) (node (lf 1744981) (lf 9298276029010826690656) (lf 1744981) (lf 1744981)) (node (lf 2007219) (lf 936826795201265678) (lf 2007219) (lf 2007219))) (node (node (lf 51131384569883) (lf 878304192388087836) (lf 51131384569883) (lf 51131384569883)) (node (lf 12416524441) (lf 1135039057962696732) (lf 12416524441) (lf 12416524441)) (node (lf 139103322218653) (lf 11006828580) (lf 139103322218653) (lf 139103322218653)) (node (lf 17114816699) (lf 8560181059691454447664) (lf 17114816699) (lf 17114816699))) (node (node (lf 55528088969221) (lf 131954482970668) (lf 55528088969221) (lf 55528088969221)) (node (lf 4362592303) (lf 6862999537914772619308) (lf 4362592303) (lf 4362592303)) (node (lf 64328477483045) (lf 120958292443228) (lf 64328477483045) (lf 64328477483045)) (lf 141304359002361))) (node (node (node (lf 13355786375) (lf 3408183) (lf 13355786375) (lf 13355786375)) (node (lf 12685025453) (lf 1135032463510175844) (lf 12685025453) (lf 12685025453)) (node (lf 15906611405) (lf 1135039059975962682) (lf 15906611405) (lf 15906611405)) (node (lf 1639378441399517228) (lf 8191147079233580695564) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 14161240211) (lf 3391859) (lf 14161240211) (lf 14161240211)) (node (lf 1482931) (lf 6862945485923151052828) (lf 1482931) (lf 1482931)) (node (lf 1108007568553951430) (lf 9127223304) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8389566565) (lf 120956614574106) (lf 8389566565) (lf 8389566565))) (node (node (lf 990895282651873420) (lf 109964250300446) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 35738222026805) (lf 7084324435803647606824) (lf 35738222026805) (lf 35738222026805)) (node (lf 69825364418591) (lf 12616958003) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304224768237) (lf 114362497499206) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 6641602578041397330052) (lf 109964250480692) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 17114325151) (lf 9298113870836938735660) (lf 17114325151) (lf 17114325151)) (node (lf 1062977070778040484) (lf 7674485120582419595272) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 141303419248833))) (node (node (node (lf 7379454317793297612932) (lf 3547567) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1433647) (lf 8264843990133075312664) (lf 1433647) (lf 1433647)) (node (lf 14966989007) (lf 1144046259633373248) (lf 14966989007) (lf 14966989007)) (node (lf 9298226494919463764140) (lf 8191291194421656813580) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10268893331) (lf 3359103) (lf 10268893331) (lf 10268893331)) (node (lf 93696104730989123072213014) (lf 900818891990007836) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1549304248285167640) (lf 792710508217499660) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 991351) (lf 7674638258362913259556) (lf 991351) (lf 991351))) (node (node (lf 122606218076303) (lf 837761894164414504) (lf 122606218076303) (lf 122606218076303)) (node (lf 33538661785629) (lf 9371756729744811786280) (lf 33538661785629) (lf 33538661785629)) (node (lf 6510338141) (lf 14764703795) (lf 6510338141) (lf 6510338141)) (node (lf 9445872513900345131228) (lf 14764851292) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 57727112241161) (lf 131954483085370) (lf 57727112241161) (lf 57727112241161)) (node (lf 12953526449) (lf 9297969756748374245422) (lf 12953526449) (lf 12953526449)) (node (lf 9076843046387410583718) (lf 96766150443016) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3260681))))))
set_option maxRecDepth 524288 in
private def p34630 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x432c85f8eaa9037238c40d50d7841a43560888077806601da865c0bb2195434e0d581e4a1a3104c3288456a19f194436950cd8d3a12aa83bc50f20ed41663869058a1973da42368f5ea193083403a50c78052115a862c3470485430e28d812ca18306c412250bf88f63da2855c041215542f620986d2a177099480b50b9835608f285bc1ab03bd42d65c3835f16f942ce2c18532a1630ce420250af803604ba854c041035642a2856c873101942ae1328096914723cc45150a984ca077a853c50f0aed429628785950aed428e3798780a11b00c44104fb38b22125a466c0310115213e24b82b1104f423c44c48218876426a3b7c70d0e1215ea35ec70d0e1215c20c0c18107ba02a227fc1ab0059119618686cf0bf903e62c880f908da3e5221ec03100e910e61a8812c81f303e4234820b88da3da2090c8d5104d03e6849846d08de15f4223844301f215cc0bd8eb681f311b42378eb709161dbc043908d08ca424c26e870d09fe11ac236846f087a10ec21c857d088e110c0328fb30aee02a43cb827f1f22367c6d18da11eb6096c05c80b31e76386c018808b1016200c45788f1119a213c410865f0cba0aac15685b503f6080c0fe820b07c20f8c1b2837d1e360a5c18d80f91dce053c3c481a3025a006c19a823503d103e6090812301f21af40b64fb382f6424a3b7c46d1f66118473b44ff88da11bc27f8eb68ec71d8c3b786d2a1431bb480a48a1840a3fea27fc0650b16021c1ae90930f464234236843b0afa122c22384431f2211946d1877507fa05ec0ad85730152068c2a484d3017202cc13f8109097e3cec70d825300623fe4045880b101a22bc43988cd109e228432f865d055613fc36c820304161c5c47688e711b623e445c88f70b921acc3ad509f84c642760d581e2a137425404550998eaa096c0a3865f1f9602321fbc3f708020c6a84bc2e505c600b284acfcb0cbd3fe6018820d1ff1424e235846d1f0d42460fd82b0a11f22bc427508d88be3ece236858b1efd3e9e0bd85729f43226c453848f087214c27cecf9d1f4216142c58fb29f433e747d0857f1f4d3e762c385910b1a3e72845c01b2113118c04b4fef88be3fba843c17702f20c6a842c1ed03a5420e01b808f1f9619722bcc8af119915d62bc844d0ae9420622784550ae541fe08184e0a0571c241ec902a8f3b1c243ce507d87361ce43c0507b85be0cd417b507980e6203e40788f10ff141de2cb854a911f223c2205075811641ce2479071901a21cc44d506f87aa1012189c707062541b603a87fd91c61ff2393c707067a18bc393503f8e0e1c9a47fd03f11fd41ae47988ca9fbf1c1c7ef506986863f7a833c63120c10d2e16c811b0695419616c834aa0c721d4480c90111fd418638383410e41417e2868163023d417608f905b9f9e200a189c6350625416625884e2a0af22144718812a0ab22a4478889090fb21f443f88fc90af23ac42b48679202219a829c61d20a307cc2ff504f8b9a1b4a814c707068240a2826c7070c561c82825c7072051412616c83c702361bfc19780f51c99411e38383410dd218c439050458c4e079a166c33907aa0b342024fd984220bfc7ec8836a0871bd417c4e4d82d61af617f86bd1055216e0a28e4c8feb1fd442d50418e121ccc3cc503f9202239241ec8db107940f643c88e991d623a281dc6f10f050bee16f82faa073129c35750378e661e0281ac83d11b623b2819c2df06620bda42ac85511cd40c616486aea05f1bd43c1502d8fea21f2460c8db1181237638386ef066e1c823fbc7f711ba1ad242ac8f910a940ae39f879c90bb1fdc42e82fe907723ac41d48bd920222f2814c6e90e41409e37c82f8a04b1c241ee879ea04704e4723502185c21c2439f86d285eb0b7c17a42f985be0be280fc72d06930b641a4501d8376084280dc7330f3540663279017835608fa07fc0ff02312a6e54d84f5152907e60d481f8903b235440e5015896213323c4c51502550bce16f82f28f0b1e2435c878495c32b845b983691701404e194832316e54046386810109621382800c3bf07e20bfc7ec88748bcb1c1c80045b18e1607d42d885fc8bbf177c35d85e4999f31ec66787a919a1231e37b85da8fe71fcc463500f867208c4806c3110809402e19e8726a0130bfc803c8410d7b23ac4304421881e1082268c70706270d04393423384660c4c3cf44c989921af426850058d721b242634ac7920e210e46d884284671c2427086c90f3108b6116830504652b0e1a0872495832b045618ac709d22b32801c3430e4d40061a1872495832afc56284eb15812afe27784f5157d3ffe0fb85ab0bf93ff6375871e9ff700e41258ff981163fde1558ff5900a23cc4244ff39012229646a88a49fe300d410480749fdf193c22b4fed84da19ea41ac8af10693fae28b86d29fd3014c7f3c2871fb9022e040808a9fcb1a4c33d4fe384063f8602680749fbf1ba43914fdd8106027a7edc8f911bd220647888809fb3240442e4fd780a6027a7e4c3df0e663f227eac8031fa723c44074fd1822a0c6a7e7c8f110413f3641188f310213f2e46688af10151b8629386e10eb53f26384856b0f861e727e3c3d90e7e0d6a7e2c1cf03b200b27e1c7091f8307dc3004fbf83e617f27dec2c11f77024c13e4fb9863e0b5c0e0837305d5074e2d385f2839b114c0e681d30059) (ReplayFast.packedGroup 6 0x46be06b8135118946b60d885e0a357077c0f185d905ed46a634c91a78ee219f28d2d10b0da6193422b51a38cf619fc3b886aca343147c1ac812ea33f11e4841519d84c219ea8cdd141101e01c28bcc47922f146662ea845f0d2a09c411086810c7e07843bb8771232f0cdc3915195804e078a8c9c24b040645ee8bd910ca3230cdc17b51898496080c8c4518f84ce078a8c6c5130a2a0d6a87fc8cd21fe10f288ad1151199462e3278261047d46264669187900e46163fe90d4a30705c40544805808e20128c0c51d0da545fe22f867721f71ddc3b2910b21f61b4a8a1c135228545f602688058062050c0888805011145ee87f88cca2f3058c04e48ab9156158a8bbcd69011d45d63b586d2a2e7117c3b88676a2e31e843f3516f9006023a8b6c7eb0fd21ccc3d0516b830a02a28b4c3d90e7e1e82827c5d3209d459e2d585fca2cb230417f5163896213828a0c47b228141b68368812852b0a5480c4fd18a0e048a08bc1171fa145262829148a2c342b4044515f8d2a175433d515d84fe40628adc3d706b545663798782a2af22043fc5155896a03828a9c0d70272047a8a8cfd30139453e3a68660a29b080c01a914b808e044403851498afe14c28a3c05f00594316070802c8fe31d3432f41a581ae141c04187f104fe3f744088823002e44d40d290c48fe308fc12081a5068e1fc44128122a28b00d41018074a287035c08f5141808e3f9a89fc3ed10d221da89ec48500ca09fc054513ba05a1ad289cc143011944de4188904a26b141c899c0d7024544c62f5841aa25f1e2c3435113808e00c48895111a2223f5a896c031011144ae28688dea23b011c04e511984a62332846c25320b942160238072a107011c7ee507f890a0194054505f9ad2417601b808a957f022c0008fdc921f014c486c4d70831069e0d382fe91f30a1c7eb48f782c62314006809c91e7190c143868c91e3014c20c48eb808e200c7e98fdc89ff017c20784fe91c700c488e48e18102420a46fc03720b9236e234911891ab11a424848d184a64232462c08520bd22ce381908490ff1bec26642338e1208ca439c4fb157d074e38181d28beb1c0c2fa45f38e0617ca38bc6ff0e2d1e4e38087928f231c043c8434d85b20d32092c0850249048e0428122882f102420b441b8812106a08fc085023d028604180a085d70b5c175409b8106026a04ec08301391066204841881130204044408d81020232047c081011d21be43f886e907f21fc41f483191d620c240fc873103d205e4398816888323cc220401791e6005a419c8f3106520a64598828834f236c0d348b991b622e245bc8f911bd1fbe47c87ee915f23e447b48a991f222da434c8f910d1227e457890e90e322bc438489d91aa2432257c8e3095d1fc647187f0911b238c462488b91c6227a442c8e31109217e478885e8fdb23c43f6486391e22342430c8f111511ad647086b4895f22742574441911a110242fc88b08810bfe43182fe9063218417f482f90be0bfa0d3c831034d1fbe41781a6802f1fbc00b47f18fe2005a3f6c7ed002d3f5e23a80831fad41a638390688e4f1f7439350518e164142829c70b20a5413625c907ea0371c2480d501386824132166c7cd0599402e1969012a0071c1c8014ffd8e0e3ff27ffc70720152b0e3838ac29f831c2c7ff4425881e109220ec40f08391e6638487988f431c243d0479b8e121e6a25ec41109791c9638387248e431c1c390471f8e0e1c7a3cfc7090f3d038617280e08e471c1c39142f785be0bda2ffc70b0bfd3efe3858fc08c031c2c30045fb8e1617ea7dcc6e71f711b163858fbe8bfb1c2c2fe4423881e108a20fc40f083d16ce20985b289bf1c3426f44e78e1a139a270c70d09c1139638684e488cb1b1423250478f9e411a80cc267203122b646a88aca0bb020409a80d720ba023a894c25d202d449e12e81e2a1df022c402c80511e643ba885c513221513fe01f84fea24b0d643695123888611342a348d7915e235a890c25d03c13e9e3c7868c81ef121c28785971f4d027e029808308121fec408888300e601d404e809f083203dc1e581eb2239017639c824280b7016c02e51198102446202ec05d0635447e321868ca23b10f4039832b1fb118362f5860c90830bfc43088eb10820a3a88dc033222544660189118900321cc40051198112203640688731136124288bc14f0f11445640288f30ff6444e0888072a22309fc11f510f8eaa14ca886c04d08793f6e17f86b51fb6217a0f4c225063507860f4801d03c1442e28886d2a2130d0c3f4486585fe21fc432482391e6208a860c6512181441e18d8063052e02a2882c7190fd5440e01f822703d144061068076a1ff1fec6b4c8f31009359e6b38d69063543f60ea822ca1f7104422b50f99ea61d347ae4fc7848a3bd61708fc69d07143c2a34e4f9dea3a0c09f8e4e9deb04ec0a38ef4a1ef1d5432f50f5806208340458ff5056143ce7fa82aca1e30a6418d50ef8ff601ca876c977135e0a8c4d4435b85c20d6a271c70d09c543ae32986d2a1d30994873c1ab048543960a081451cf921464398850a1c712c436948df91be1ad2870c02303bd20b6459882ca00f0bfc8038290a1bb434436950bfa1ba42fa86fc5b50cb9437623984691ee9436e2628530a1b314c4865c8a31125232e46588f3112520664798818a17f)) (q (ReplayFast.packedGroup 6 0x106a978c25301154bbe1298820a5db04cc04452eb883e1386258810509c145862ea8678914f14cc8b088a6a5d3146c26d80df0979485e2878595242d475601892d680cf019c8ea5071806e022483888d4a5cf06242b952e585d2092457644958b221252858c2cb21614b8e09d88f6a5c3226c2494be597ca13e45ed52dfa1a609f2589c897091d2ad615d823e94f32c4c53c80e5156930ae8398088956b038c6154a9f808e446a53cca79153e03a455a52dd80ca121420f52db8202138a96cc8a911cd431e863812ea5af011c2379229a45201ca96ac04710f54b4e20d92d1a42a1242967c02703c94b36319822ca597134c964c47511e12c4e53c8afd01ce2c4a963c16322394b160a092c384aa023a960c56b07be1e7a95fce991d6a16f475952bd88c2057404b51ff89c647fc27052bb86f20dfc1b68c1e95df2bbc7858aed06be2bc2785caef06c60da45e04bc9808e454403a4bbf81ae00dc785812295df2bbc5df837517914ac617082df25614ae672d8e62a20b1db488250ef82b60eda5e6d0ef17aa2f1c1af8bcca1df43bc5e4836b178143be1b28377177d21ee01890ee9087210c43d52b788de3f7283cc04720f23f7295ac301061e0462959c15b0eea1522958c15b07fa1dd41da52af840a2eb2956c5db04ce1782955c891092123de7e78fd308f223da090c121112d4aa6406808aa54f173488552a5a37e2b04408800522ed4a8e081802c9e5b013488d4f0b824220240474f058df60be277cc25b04b23be272dce5b1e5a09547824e5b849e092c7854c8f8492396a645c76d0dee152204dc04701352af6376872495731d6c4578902956f2adc6458ab909de2af2645c4f309e2324a55bcc8b156e13ec6475001854607ac80052a188de028294fc5ff17294a767b781631d594a6e2c2929988d612525a6cb4d01c62a1a8f7c6dd23dd2cde3048b36a52f219c47a529588aa111c04b801d04854a3694682aca52704ec046529188de1242947c06708414a3682f8848a517011c925520f8a221332658c2ad217e423c9074cad8b7a34f2654c0d71581329e06b8137158346fc462cfcd118921ce5608873194e13c42768cac994f32a427b8cb090e713e443984f3194d4a2602d807e992f2e6464b860b193d4a1e262927ca50b190c236885ea5070534933456782c2134c2b3521fa43e124a940c2530cbd49fe0b08572a4fb050c92d8ff30a6149ee282846b088149e6029841a8a931524223854ea4ef162c247527586ae0d643cd52738f1e159284ad095011d49c628d81750ae5454e2839152a4df09b4936c64f048545262629148a4d700c40239083013a10f403983cb01ea0a7c0f588e2a4d3202c40a808b00020272933c449088e0d44932c12f24c7009c1215261891e497e449925d9ad2496e01b8143011149660268418a4af0d44097525583be078c31188dc95871e7c3cc83030d721c8a340c635158519e633c84490d01494e0fb85fc8e6b1cd439b8456a4a318942ed524f879a1e42926c0190046079a905c0390b7a482a3e1c7330f861dfa64ec73120c932661e8835a992b1f041ee901a97371ea4361c3c307d90f061e083ec8d6f1adc36184cc972f0eb483d4b95992a2e6c5cb86051729325664c860b0c12325264ccc9d0c0e3262925c46f0922226c7ee479d8e661e72924c45b095542ce28290b2a48f00e412c808aa48b11b4248524391aa226c7eb5241809a48fe898923da42a235291dc25d0356115428a8513202e090c149835aa4730f7c3d052378b1e123291ac7450cf948ce42f88c90cbd420622790810ae20f7c3cd5231907a2162909c50f242548be22a867aa45b053c28a85469fb70c7c7ed522ba15a3e82914d219091d45468a887f8a44f1c1c31b51b58d0219ec39a91b4a3cf00dc09a80d70112200c4038881103610648f384f101d948963b885a10a96115433b52239ad2488c449848ea4470134401880711021ff420c84f100e5488608880ec9137205c44d521f90be224290ec8910919486e46a92199002226a90bc7710a8948564428894a427121c2b952118cba232c46a520f91321242906c031241719747e5808aa41300c4903c8d520e2022a902c2ab0142480e7e988468b5b103c2d685ab005a108c2108483209948062ca854aa3ff120c21051fd804201fa8f9c6f923e547ee0078074a3f316d43a2867ea3ef1ce41ad51e98a3247a28fac05308ea02728f9c1db05e947c614380a09fcf11ec7f351ef86461c5a8f5d1eb01d947b62a585470de61cd436951eb801a01ca3fac7f505d50f6639f83d90f3520764578758899712c426547ff81da20743ff8072a3d3194c22b48ab904622aa8f3c4e90831323626b8c8ca3cb117c33d51e38c8619728f0c50f1fdd477e23b885ea3bb207c453518f8356463a878c29721e1476e25c84e2a3b3003407651d7806e0222031c86f0d6901860308063063544c62399130a3ab01a418d4fd5813a3f5404451278356449a8e9c23f048607c48e8c3d70535472e23191caa39f08fc00e8096a39b118c13c8041012d472e1368096a39303b404491c7903a20228e2c24b011518f631e86690c75470e0d885b2a32f1bbc8cb48df82c6237a8e0c4d7237146fe23c8163014146f62d0854aa377179c21251b988e617ac20b51b78c9a46d632586d2a347117c8d151b38df60bd28d8c6f905f5) (ReplayFast.packedGroup 6 0x45568898f39008638640598eb5050e11b492280431c3202fc73a85a122263ce40598eb50856017c44988911ad23f4c86280a1157e3c640b0824f007e089c7ac807f256613fc21c811522a94af613492bca39305749a251c582a6025a0fccf731f223d9c0fc8eb508da014c8898f39050e3f748c2cfd311222352862c039238907e602180b31c31010e8898f3926a239d4018935f00863dcc0fc8f6711aa236c44981331ad2022c123824f26d61aac7ac8ee50eea14541a892670a961f7c1db443d88de011c106843c83f3010c7b991131e723e440fc8eb5210f45047e98b61912249120fcd3511cea444c79c8b61049e3d641258f19048e010c35586a926be00c40329087052e086c2fc81f8a10f1dd46cc8d9d07fa056c2d090ef077615241a882ed097e3b9484381a3026a035c08491c896c3010c7b98f9126a2209673a854f806208ee04582399ad2224c9224043a656444c79c93511cea4ca47c5820d00863d6412782ab1f220a1c05d8eb480874d4473a803122263ce49948f8b041a010c23e823880874ca49af911300861dd435340438952444c79c93511cea4ca47c5820d0062010c11ccf671fc23e42021d35f00862d84412933f04764ca422c840f08ae143c13f91131e723e442d88287048a3ad41cc80650a9e4bac054404396c2209499f823b04fe444c79c93291f1608349af845926a239d4018806d08a6115411c8f910d4e3f84143859d1ece3ad42a5854500ca0554054841f008612c408290c496c3444c79c93511cea209478c824b265201b4116933f1f1608345b04825847609fc8898f3926523e2c106935f08b24d4473a80310356098c11e823f08aa19447c886a71fc20a1c3ba859d1ece3ad42a5854500ca0e5446384a7104908ee8898f3926523e2c106935f08b24cac9a88e7500620abc15583e1048e092c78c81ab26da3ad42408f910d4e3f843ba859d1ece01949b9823b047e08f422a8651072a129c2a288c7104b0784362842084774d7c99591131e724d4473a93291f16083415783e10556091c1258f1926da3ad435387750b3a00c47c88fe11ece0194207848108b2209486884570a8a494c11d8425076612c49b84825a6a239d48898f3926564ca47c5820d05564d7c15783e1048e092c78c86a70eea16749b9813308aa140c9ac918510494dce22c854b0a9e0eec288937185e213329b6d36d1f214dbe3bd86d2a6db011c9a88e7522263ce49948f8b041a00c4836d06d22814ca68898f390d3a3e4c9b783e91eb24d7c0ad8f9101763ad48a088111ad211ec143804726a239d4018936d265219048e2808b01123c6412392f5266d4dbe7c891131e7202ec75a9141102235a423d8287008e1a747c9935f26564d4473a803126ca0ab478c824f1eb24dbc99492ed26d94dbe8898f3926a239d41278f59048e00c4320808925ea4dac772536d88b236646ce878b0f1e3e142c9850f08fe15c4868854b0a8e1dec3b490e2a6b7143c23f935aa6d74d4409a8e74887314540aa8438a6d3098c0f05367863643c41a7823ca6cb080c12582b0a6c749147c8535fa6a239d47be91131e72496c4018fd326be4cf475a53618b1e498286bc8070ffa435a9afcf9126a239d492d8d69112602ec9228f72a6bb0194016532ba6a239d44248d692656211c7e988491ad2444c79c93511cea00c40458089049e04cc7ac935d026a3b941a8812d1f2205c48a08eb4a6bb4d4473a8031109235a40448515266d4d6e2c98576a6b306ac97a82431dca0d1c8995357849e4d560a0808ea6a745041439348a5573f4c9555351a2263ce40568eb5267a011c9a7c813269b1ff488d52c788f24b1a9a5c03526394d2690182aaa68b01049a2534784d2025a9a2c275012d4d0e90c8496a637013498d533f9e32129c7b9933f1cea4d0c0568eb4a6374c6c46a5343a2263ce49a0c03504064c7299fd1131e723dcc01a82031ff64c648e2931d04fe3d9c6b48eb5090a019444980a9092211ac0bd8f84a67b45047c8530b80ca226498588d7087e1a1a994d3291fb94cee1ab823ca667014c8985113a2264cca865c46d0b1e1d4491b90cb0a65444e0678f7301723ad42378491112a1ff406591131c314ce62d086a4a66f04d477253358b1613146435333818a39d28a8d15100e54cc602380310922224c44888951ad23f4c3fe912d013a01cc099932f82c204240d1532d87aa121c3cf532ba4b63df2994c81511ae1a322d8c0230b621082993c47d08524c9602f84208b5716ac2fd5323804e04ba990d25f09214c7e019931d88de011c248931ba43201d221ec491243210f298cc8d52432443298bc131004e08f27f0c04d1fc2455c898525d9fee02320b7d25d1021036e06d816f02550bce19982f2a62b098c80b41a9843206a40ef5313827a047a988cff301194c3e13b864f25e94c362ec85d10da54c2e24288991122235c43085650ac2058426980a9084a09fc2f3868ea613063405452998b024a6207cc49101f2125a983c3fd07f61ab2917c447245d4c1621b847d08694c0e3aa86432129219616c83c710c94c060f692ff8b4e17d297ec46d0925431e1a8824086ab147c1aa90c691e311d447852fb88b61df42cf815b0cfe152c97cc5d90ba2442a97bc26721cd24164828792a4ff0bc436948f191023f4c02988f1013a134c93f52f583560d4412152f3809a))) (q (q (ReplayFast.packedGroup 6 0x167622c859d2199430612290c121d545be09a948f22dd52a613f8ffaa94f0ff43f354a5829e50f2a51c3fd029a068aa50c1ab04c6056c11f84490a95527e0a78515285d52760a1874d212950762868bbe88e311c4a0e549b841a3f82285c6490a16217aa4cc6f10bc53fde7fb92f0a90f11b4a43549782b61522a4ac1712911524e30e86a8a923203482e548f88ee5072a46c111027203b2a45c48702f602a2a44d2b306a2053422a812ca90f190c34553eb89a605849f554858b16513ca41c46d2439232e94d921512191236465848ca9031c343848574a8ff17ac307487d90fa0fb2a3ec7c5203551ee0b8911683d307a48695479912a4a6aa3bc3bb046a0ed2a3ac6f905ed51ce9d182f70dea1522a38d04d084951be0f8822aa8db232c330546b87a61012a34c64308e6217aa33c4d7143d519626f8a1ea8c70f543cf546189a649628fdc437084142ee8fd81c28b67112485d41ad835a16caa27c085289d48062879200a8bf1e3c3dd545d84a2516e3aa94598c86197a84ec04104ca4272a2bd3a128ab23044765453810a507aa28c3a903c9513e2839284a89b224494d544b86ee215281ad0350425512616f82e303c9511e2489445904e0aaaa21c2df05c61afc36785db03c9086611182190635510615282a116d150fe01381dea86305fc21c5267890a50c287bc25121ed48ce3219232a39f11840ae8269239d471623091c4a15f098c7a8421b835642ba0f4c21b03d1444e321889311a64bf4346878b222542be1a8826304790546134835102a2499c94a90af012d50f628a812ca83b0214a0e543b86a20eda84bc8631191016602c803f212d465600d9194a8730b7c17181e6a86f3efc21385fca86b0fec1dd5433888e115433e54318e161c340328424a85f05c4096542d88da1252711c46d08d2388aa15c3fb08063d72a14c2730efa19e28cec64f2339509e3858424a84b09cc9b551a588be4692a11c45f0cee11542a253fb88864feaa10c47324b1507e235941d8a1a217aa0dc69522c1506617282e1025d505e3278676a82b06ac8ad54138dee13328c0c51f2301456e121915b047d504609a8088a81f35a4a0453e98c9e4fa2094c02702515036327867ea817111c22a867ea813224c94c5407803e00ac0ef54058886113c33f54038df20bd2a00c6b90d8e17829ffc70d020a0c6a913c70b244d46b6327824325ee46b29ecc45f0efa056c83b53a790c622427d3c4771f4d33362f5878f19994e6e37885e0a6071ea49cd500184b64c0a360c325200116b636085aca62741049d347598dbe1d6255fc46f157d4aee09e93129e174aec78548df8a1a237a5dfc135177d489622f9224a4170964905539588da48da84cc08121312156191885482fb166c0be490f88ea243a949c25b25253be61298ef8a2bf09c48af47ef85b61fba257c40b095d4e4e13393d89fd309ac7f4538786464e520d4c03f03514de61e19386a4f311d493c530187924de297ac60726014ace13192f4a39316849594c9d8792327289ac139226922ce30388b28303121c0c0503388c247221d0c3a120650e8e1d19392a5ef193c97b51c38ca2470a782c3351e092e5e37a8b96a7fb040482c504d8e1a4132809c6eb20254fee227867c824b3f34092536b88be4daa9fcc2f703c14fde2078456a7eb120c20791e0a7e714540a7854aa7e30f4c14d53df8efa4f7a9f7c45f0efa4fb6327867ca7d714142b153e986a2498c09453e78df2176a9c5c03f27154f9628785970a8d44560189114a7c71f4483453e188d24bca9efc51502aa15329eec1750a3605340954fe98c9e0d3c12041f980a611d40fc8fe8a7b7193c80c83d725ed4f6601f822703564f5e2ea81e2a7ab0a1c7fd53d386861c8a9e8c46f24ed4f3e23e841ea79b00ac11f53cb8906115a9e4c53708ad479632791e4a78f09c4327915ea78b1fdc47a875aa787115c85ec41121793e8613c867e903f3e84400881f23d54f0601a820326354efe376871ea77b096411d53bba2624ee6444880122354ede3fe889524ed4ed6026890ca7674d3440353b1809a200c440890c9627229458953afa4324352915c58b24b6050c262922aa75b193c11f534b84124d2a9d5c47901394d3e023934f1fcd477e28291dea753120c2fd4855a72a21548f7490d88e224329d3c79f20560f541db539b8e564e6c5cd53a58e5a1d6a9d1c6fb20f51d661bd86590eb14e8636c860b273f0cb438b537587924dd20c1c10503054e76433901ea73721f43ac5399a05a0fb29cbc63109a14e5636e82eaa7270cc49c8c6f505e94e3e3e9833d1fbd4e360ad937aa717087c0f153898dd21c7a9c3c7a9270b1cac3c9538389a207929c0c75b115e239a9bfc89b237d4df62cb81a2a627141c989905b01194dee3ba854aa6f31cc43c953778df640529bac7310ab21e4a9b9c6ef26e520c6027805110614dce19b8724a6e30cdc37782f4a0671bec819536d8d321dcc33e536b8efa19f29afc40f08224b6a837c33d0f9241ba9acc6ed0bc9415e0fb829a82fb1e5c0be857683f3415c898404383f2010c0668e189163205c45853518142480e90182aca6570fa43a887baa2ab00fc176822303bd444e2be857683f33dcc0218e1922263e4435486ab08da07e48aa8f7d24ee224c6b4932aa67f0aac19282aca657496c994c0bf1ce94bae7ac824f1ce9) (ReplayFast.packedGroup 6 0x51440f14ef987ba1e6a72dcef91cb52ade2728ab6aba356fc02155cf898a39baae6c3d7048557266678cd32b91572e1ed829a99a71eb466955c98f4a31f2669c7b319a5571e3d287ab18e1571615a833928d5570e5e98bf30f522fd2821c30307ea0f5c82155c19cd6014c71c55bf84b2094c77d55bd808639741268e54a6934d247ee546f857251ba8a4d25b028645229dcc04d27724ed22d7c1f70b5d4a1e2828585250d450e09a9560a0b700dc8a1905b282156ee44a8a9f8ffa2a7aadcc585091e485448751bd8ee246f2adacd692b694f2e28d840f279556dea008676903f131440f55b591264a42471c8031fa6450447155b382ea445a0bfc17f0aed56c609e912cab5f11b493b55ad8062023a90bc45f242d132e37684caa8971f743118720a4631ecca254f0b85d648c41094e699cd2093c1258f089cd33cac12a8efa9613116c253867c95fb1b4435f84c695f713147a94aef95de3c2c5848afb06c22bf2584c37306ce2c22722ce690272391208cc317060a0462ad5cfe71137226c24b55a98e620d225a9cc9116a6156465155a7827a022225cc13b049e023a070c4b9020603829d5c047275556963768722a7c300e4a5a523da47a4f82ad1c3d10e85567e68d959f1a7a4a444488fd308de0974ad0821f04fe420c67055a185c60b8412e823cab3f560c12c8039296a346aacec03904b2482c21d92a8ab3701942428420ab073664ac1926f1a0556660ab91ccab073664abc9582ab2f11bc841559584e208842ea81e0ab2713342a2558984ee5622ac8c2031ff54d7617182e5081e4d72ac7c14f18b1563610282aa80df003c037558b8c9e5392ac4c2e105be1df40ad83b8ab0f0ba45ad5583ab06561682f8892ab0749146d05581912622446b48fd3157d55fe13b83b2aafb1e843f050f3a1e60232abdc2e30c9e0b84122830b061a0a6aabcc24724d955de135926d85c60b84936510384ee17548815575850e3682ab9c2031a7955c61ba8b70aadf0994ab6c30d06160b8c170829b047955ae106931aaad30a1c925526f85c60b84937556786ee0d946125565887e14d20e4c031255100ee01d81c8a28f00f48a3556385c60b84130926caa47097410fc21f2a45558601b8c2aa28f0b8c172840f228d557e9a68894a8331b8c9d2508984f6422262cc5152831312617082df1892557c62c835f1879557e17082df06ca0ddc6114c4985c20b7c6168c4906d631c28dac45f236a1ddc33c555d8ba64692aadc00b00224a12aacc7eb0fce1c743cb831aaaaf096ca7045af8b5e17f2aaac6f90da5554e1ec8576aaa31bdc80a42ef85de175c0f0554f8072481a953c5d3254d48463219210aa9b11342a647bd8f7a502644e8896a4f749eca04554ba3c655262bc8d34a8e70cd4a3955478ee2508a866c45f21995516026953ca8f351e49da553daa7a446aaa1c7710cf1550624391e0aa7f050c46d553da43249127f0c03504123f82a9dc74d0cb554e61968210aa6f1bd417d55359ad2224c94d48ab8a1a22ac8a15533828644e48a4cff3229154c609d92c380724b0aa97c897253132de2c88cb6a38351e48e051a9889e110c8d45479910a51e2a96c9ab037a26daa95c1bd10a954a612d82591e11072617481c8aa4f00dc01d8e54aa4b183c446c88d11294e6e209844508a619f49cd867aaa4700fca77552188da11ac744551f8cfa19e432585e09b9704d476b4dc99b92372c18d551d8d921ae4266536fa04e0eca866c77d21991da63b4936eaa37097c11f551986ee2be2851c44d0886448c851854a9937327c64d86091731545e06993dcaa2b11ec8a84217843a085c18d533b85264ceaa7dc8951f654f3e94194fb0cf510a602f8429279d544e06f812e80df070c006806f01d5544639f879aaa1f058421c50cf8a2a056c1a890ef025e1da43bd802701be433c12154fb8c9e53eaa86c13d11ed4fde02e915aa60b4c149fb8434a97b11fc2c994bcaa171ba43c1550984c219f2a83c7512165488e2349222aa0b11542a6550388da3b0aa80c1af048953fe324885ea9fb180431b54fb86a219f43bc91ac9d07164c74154f98856107a7f4c2931fd148be917851d209d53de3af86d2a9eb1df422f867ea9e709fc0fd82d2a4e711ec286816324e553c627492c8a9df0b7c17181dea6470d44863823d08aa4c8aa76cfdf0e461bb42a654eb884e12aaa10d4211102200aa74c7a510a9539ea478890a9cb0b8417182449ddb051c09d8eeca9c71d141d954e18e9e5162a6fd48711ae34d644c9244996b32d466387b718e934ce6998d350635410e1db90430761537623c885ea9b71d34a2c54d991ba0792a6bc26f05a553562f1863aa9a7229429a54d180be108a2e7c5cf19e5533e1cb824299e717dc8e14cef99e633bc18d54cd8b3e11642a5465b8c86196aa65c1411ea153260a08f5ca2a3011c8a854c78a0a14ba352c4a30d495316448889524d73f4c3fe926aa98711bc948889b0141530621f852ea97f097412154bd8a1e23c2a5dc6430e9e426aa5cc6c9099952de38387090fd152d623792a8a18705d40a683512185238e23d80471006201c7e987fd013a3f744718072a94309fca5054b38e8a52c63c587e6a95f460409854ad888615caa55c813110a243a800c1472001238e07a83cb0512238a875c25d05a51c0638087030d0d433628a81550a95)) (q (ReplayFast.packedGroup 6 0x2ba45d987df283214ac5d447318f460b7c5b98add0f9a1f743eb87df16fe2dec5be8b750e620f2436b852b06924a5c3ad411d8f460b8416f83e1023a2dc41de887516fa1cb41a48869120621dc1f6900b16f61f1c3ed8b7f16ea16149bc4875877a1e8c3ea87c10f9e2dd45bf8b7b06520fb443a852392021614980411d87c2180cac187a3063e25f41de83ed10f221d443b88e910ce240445791ef023a1d143e087cf0cbe266c4ce8bb511923274a0f9300823b560c3d1830d06160c0418782e105be0ed46b6846d0a46359ca0c8c591342268c5758d2d023a48ca291d01f1342268c5758bb324661f6c2918baa92fb0f84301830d06160c0418782e105be2d7456f8cd3170e0ed44bf8d6d1ace11b44be497f87c20b843018cd3170e0c7cac186550f4616845c1897f0f8e2e242c2937920c61b0a4bfc5a105c20b7c1da87a30d960c2c5c287e510aa1e840d9907708c209f24bec2e112fa25fc2958525243d334e18f87a30f821f3c5c48b8519a61b0aab8c2e105be59041b19570ac830b8416f8add06be2b7a9bac037212911d60298475050e4d225a4c7dd0f9e2e3a0c3c7a305c20b7c3e687d70fbe2edc5c38b7d17662eac1b491ef15d623940c3890126ea2d22b1fc2e105be2dcc1b58b8090970e0c42550b585c20b7c85a963d85c20b7c1b2837716e158ee35586552b0636e46ab830b06020b8416f957724da10147a8866f07d22dcc5c0836b171d31d6234949098b7577469e4c3f98ea30fc1af8c5a99b75724186830b06020c3c677820519b558e60209448a0ab04445ed456388d6162424990550ac558de23781c8ac6b33846818d79241235c2901cf511fae0fa49014cb3879603d442e4c6998d21ecc6594c5798ae046c5ac4b3f8826114c2f085e30d222cfaaf6c411088a152c267551faa3e177a9d2c6ad0baa1aaa59fc4450cfa178a590cb211656149c59f4feb8e7a3faa9c2ce47027239ba59cc03716712f7e241843297b711bcaf64af595ea2f6c5ef8be697b714b42958bda97bf14a45ef51c7888a114c33f4b398286496c8e380f286970f1c1a54b338ab20f3c9c24ae586e24e924a1c94300592b8e5718b3916692b8e5998ae30c0a2b92599c6090c162ccab19c32d03d6084a80ec32d20392d163d887a716894a7e301929eac6323fc980554d88865532727c1451ea12d1e7278f5496633d747aa85891ea12cbe3d58b46965b2cb459787a51661391605a8eb29b971114228854690b7216c72281431b95391642d8e44aa0b1124a8250b984ba42e2b17cee31eae04ec7394ccb8e0e1c243f0463f8baa18fa59ecb3d21f23d6259ec7510e9e3df259bcb3d166e2b9a664c7ab0f62332a42dc141026e216a59ccb390c0e2ba2663ccc9198e1e9c659562d8a5a14ac5184c998e723262ae5c14302823d4a975c61b0d512be6975825104a6399a57acaf515f2149c57940a583e20294ae5548d80661314a4651d78266475ab15c8d5242a4b2282dc50d20b5479e2349560a287479c8a1561180a6584489856298c9e099c97b81ab0cf619f42ec85d127ee1ce485e86d30a3a115ab13c5152c29589638f8ffd0dd219dab05c1d12c15588e39d879883971a440e5562183e20a6a804d0090519587e2d087710a91587619e94eca1771b748f7881d903a239a425c0351092212c41987fd217553de32782408397072c8db876b0ba619e20e5c67b0cfa174c2e694f6838b00d403840078396001c0e2561b8e82456ab0cc5bd1ef5585e19e8724ac2b103c23e8456a78706f478b46638eca198c3bb93c2ac27162c24b5483a50a520ab08d215252122ae0b188aaa35f35a4a084fcda35e3f3496351dd81ae141c01991dca4530134914560f8b26583623f84aaa82b1bcc80a4bd58c9e50525e3c027026112ce25a84b3025d2f065e38bc1070a0dfc6194bc1978e2f541c18bc0978f0de41be8375178d40760f5829f2039582e1999390ac130b7c199831aac0f0f1c80f43f383a24dc21f7c7bf20810bf61f982fd07dd307e3e38ef886df0e041b78c1eab8f12042554cd3a07a47ba614c36106f60dcc6144ccfab8e333c6698c7eac0b05648e6560380ca522a7f1c0351fc55726101820d1e2d571e3c595c8ab531eb4ae351bd88be46f2a0cc36b2831504601b941088e3102423853e984d64fa2a1bc1f7286d23ce23d88f2a8970cf4a2554bf879256a2177c22505dd506e0d594bea3b709c4a0d41038206476a6dad5831b69069609c81a4813f11d404f530b88ee4c2a97dc27725f547ae01991eaa3db11548f656018e76115a560c0d702722b028ecc8070ffa206c8ec8070a3bb131486d91dd2919436e2c590daabff35a44498496abfb00cc2c592d782224b5aa78c88129e156e623795b8a8d3190c23b868a96271024a344531962614c2afdc037296957e6130864f08be469aafbc24b2551223610288d50b7a2234a3f555d8b9a5572afac6992be71dc4a1991bcabe31184af7c159215557b62489219210957ae023953cabd3094ca5a55e79ad2224c07c522988d248a240fc0330b16044440f52818c864a02af2c2871141578e2278676a1230f8484855e183564fda8f8c47b23e139361e58e4ca1cf098c87355df828e4b0aaeec0390115576e2f5864308e61a2aaecc8812591575e1d2838f048549760a1925cabab131479955d39d9a3cd40b18ea2a8a3) (q (ReplayFast.packedGroup 6 0x1b3c35f85dd1a9a08142de8b6a8f0f343c9058d4d055216d432e88cf215a4172172c4a705c91cc604d84751a3633841068047039a368204dcd1b023a033404d47019b420a1c23d86430d16234c6b48c5b1a05026e670811d08ca1a74349806b013511d608e830d06160c0418784750e021a746e28d2319de0a1c23d9141008e4d244088cdb1ad22334ab78d088e0355ec08e847500d6346c670809b9b42011c14381cd01360ab41019141102220546b4906b11ae233438080c719f11c06380864311e61cc468990df2c711cc63d494588e03373468583e900823d6413a94ee8da3423c46b82ad0f5223ca04dc04706161b2c3cd830d06020c3c424884720d63f4c8a0809b1fba37246e78161087611e43f88dc126b636fa23ac06b023a11d46c886930d3a10b436786bf29aa1afc180872288eb0474036806b007e0aa4a77866d08ea510c0d9830d06160a6c36586bf06020b8416f869d0c4610143c086d10e022d9c5fc8c011812303419086e30e611c0617082df0f0e0c944348bff180a307460c835f0dba1c02434c32505c20b7c4348c1718062ff40f683650dc63c2a434c2e105be1ecc9188f5d06ca2fda3c3cb6516da48c45b746d18da20a8c85a8d6d050e345a368c30b0d961e6c17082df0da2320c61a8c8518a231e45c8832d0dae1cc61b5870183da3c2a368c6d10e0231dc64084a90d0a56a46e7470183d60b8416f87011862313419086e306d63c2a380c6d72c661e9441f88ef273d1b4617082df16e62e045c68b8f06d653a223ac06b007e098ca7742e598222ee4609866d0c0a303a035c11d03f601ac180830d04621b44993847480d71b4408e86cb0d7e0c341858301061e18c434e86930f361c040358dc91aba373c17284050f0235b41f4874f09523214ad48c8085cb098cab6406b9aa2047436886270c6218cc34e86930e020b7c035847d08424934022830b0d961e6c0fd8301039a12a413184051a52349436586bf0f02345c1f4874f189232143d58c80839b0a1c23d934880d704743688701044e0c34185829b061e01ac17182e105ca55b40e682448e030c341808229264e07ec23acd511b42346c23a8d708da31874232411d823a35e216ac66f0f4a286208ec11d2b06195435494930c4e18cc16a830d060208a40fd86d100820994a1c46d1ac6a566c3688cd7263e33da368c03720ba201c3fe823b19ea452c69342d583f6089c6d080bf0166354468d8d3d27aa340a08ecd511af2560c32a86ab0f4604746d080b32b060b545b08fd310c61b448a39245112622646b4906b211e4174a2c83c919ed1b4668d88f91ae1028623686431192218c38088cf10a23f4c14388f31fce0284156933f0786556c2ae88310e5e24121e4c46d0c861c047e9828711e63f9c05082ad267e1cac1e1955b0aba20c448242a9807e512208ecd791aa204741548ce11b42080cac1854f248a224c448906b1fa6478c8a085b519ee58e468a43c5a5ea0d362d388bf11521722154cd791aa2047415482fdaae63382154d5831b42064cb1c80410b6a4d749088d7083273384019823b1a05061e1f482ac823b0b8416f963b0f4604746ae8d572b06061c79592b107fa35640c983b507621d14a2c88cf215a09a489c8cfc83273cacac1864319aa0b540998157029a33f469585072272238401b8bbf10064254a2786df0e5a10342058985116e21dc17e4187823a355cac186550d52180c6ae963b0d961afc1ae834d032635643c38755030d064e0998d5702b221a467e411dac761b2c35f82df1af2560c32a86a90c0604741e2835d055206cc1e4827d02b21e1c85a81872c7e1f743ef819305d22dec5ba84fb1519061e85a8b49030e2e3a1e4c2e105be2d745ad835f06d62d7c5a481868553368409995830c860f243688d0306ba195436586bf02b21e1c85a82a9109241ac87b865d1a9216d4b1c46d185c60b8413f823d0126340a1e4d583011a202c2bc908f0cbe58f415843c58266560c17182e1078a0f2413f8d6102ae1b443988875047a098c67c4875826621a611c808c8e630b7c6878d4d11c216d49b446d19ac205340ab92b1078a04cc186830b06020c3c3688d0f1b7e34cc86285071012229486d46d188da06cc0a681572b061afc3688d811a06549c69784cf0a0e020486292612136200c293898b2509148ea71909a879335841e4958305c20b7c9588157029a0ff429182631b023684697897512e60ecc283846d0e8a48ca291cd4924ba33e21e4cd611ff6055c68143c5ab060b8c17086410c8635b40ab90e7048a343ca548d4c823b180cac182e305c20d3408e86410c8635b487382450486353413f82691ff6343a1a6c2e105be55c457087dd030e0d341b5837115b90d3617082df16e20e0c56f411d8c061e8c17082df023a0d345c08b7115be1f343ee87d70fbe2e245c28b8717061cac36e91ef0a564e021a6c11d0c06560c3d1873110d223d42918875078a0f1c1e482a9109241ac411865f069a2e343e68bb4869b1cb48f788e7115e0d348a9941891eb1e8c3a287d70f821f3c32f898513062e445c688c9193a47bca0f963090eb0474398886910ea407c5c748758f9a52fc80f8bb68a471e8c3ee87c70fb62e445c588750a4623d2434c6030f4621ac43788e911fa47bc43a8b8d0fae21a243ac7a30fba1f6c5a48b8b0b165062434c7a3171a) (ReplayFast.packedGroup 6 0x167c01b8bf90c9e2ff4b0a85111daa1df41358bd1292d2ff608890850ff23b6c9dc94bd1dc12fe609a8beb008e04447728ec910f7096443d4bf7826a3b725f5cbb5026a2fac76e4bef8e8a4a025c8c26b0c9e3fbc5c894f497db1a4c23e842724912fae05d8e90976b2ed45d94bd1a826502a5ddd32f01392ee6023924b29e64c725dbccc119861ecc6394bb5826a3b9c0a08135176a3b34af580b91d212ed67739189022200dc23692452552225412382530ffa3b54772864f29ea01dc76485d5041a3b8a5d9c13502863b7a5d5c7730d2219e25d4c45b1fc92e56333867308ad2e46288844d2ab9147628e930c971f0cc419c81e4971b114c01583d107a609125c4c7670cf92e1e3b3827b238d2e161ca824297071d9c13b91c697031bcc2634b7f8ebe1dac85e47678ece1de485e4b7d835e0a5c9d648fd84da118c327867f0082473497b81ab213a0e7447e4b7b840600d44474b7588c2025a5b9c3c720ca05ac5b8c82d10d92dbe0f582a304212db61f4824905592dae0a693e896cf1e3c7d3868f087e179c2b084d329a12d961cc940c96c3143c9c64b5f8256216a5aec64324152d6e12991e31192233c7e990ad1fce00049784b49abca3caa575c05f085601fa56fc26123523fba56ec24d1e552a369fb867c934746148fa49a18c9e118c22b499d8f921e6a1a5c72d0695266e19c81f10451262e23f84a108ad26160b192c70a1a04924c1c8c5258d23ae0f888eb046125fe106931c92fb0a1c92149758ca60d4c87349738b024982482c47f0a2e115a398c45b0d26174c398867c896f12dc98648fd83ce0ccc37a82f68d07193c97b901908c647342ea83d70d0619fa47ac7730d5923ae181829a917f09b49d6480f808e453440792b6916f1a448d34897a11e34d2447c04720d9218e14388c9119e15e4050886310a2226447982ad0f5e4bf243bc1412ac121d612c88cc8f0f011c7f847318ece1b4a380c08329b914f629e93c88ddf0cf439046e38dc60ddc17546cf8dda4f4a352c6ef23211a8e377833705f1041e08392a28bcb400c2f286e90fcd1a8625891fe8d070e748fb45ddac46410433e443b89ae10fc21d85850bba22b42b086832536485420b45dd912e4a6a291c46f08da390a171cd5105c617742918d792b3e35422eec0b91aa1148e0678d5088eb14e42634465858a1faa172c64308f6223a171c0c51a050aa62828581114d08f6018822fab4e201c40d805981ae523201ec23d1aa200f4123926d00b200f4117824d1a7908be117823d007a091c6da8d0b016255b2117c059007a094c12595791a95016601e824724da00f402c82530085016602c822f007a091c17182df05ca189c15481e685cb00f412382e305be077c154c0411a0508be11e803d048e0c341808231045d01660d98059007a091c01f94ef044e0b946e1825308ca342202cc03d048e49b41548603047a00f412386cf0d7e0c3418080591ab6096469c822f046200fc2ed943880b30aa4301823d007a091c186830105c60b84129824b00b2352a154c603047a00f4123830d06020b8c17082a905ca119467c8059aada090c117845300b208c2232c23d0d5200f411e8247061a0c040618231045e34f2172d57900790aa601e824724da010c11e803d049a354211ec03d048e0b8c1708730845f1b3c35f82df0bb6078210fc065090a47ea0c9c4870b2e05ec85340af890a019496e861b084901aeaa49458807b00f403580b51b42087c6bc80af0325087e01e80bd00d7368401e86cf0d961afc1858301045e08f4350869b0d4611943cd872100d6087c2ee80431b520aa45f58bef17da1a143d68bbb057a2f42035c23d007a1a6c6cc803d047a1afc351869b0d9601ac12f878080d700f411e86a10f0e08bc34d86bf0d9e177415486a308ca4c9c6d482c3058e0c04390830b0d961e6c18682e500d61a9494f825f1ad501ae65a806b18d10b9611e803d0d361a8435f86cf0f0e177416182c708ca0c04351872106161b2c3cd82e5195a2e542518c4900d636a2172c2e105be371c3a782a9187d08f601e822f08ea08f40608d06847b11d4117803d047a548c6a2423d9b4200f4ab18db50c860b8c17082df00720b947a8825f047a0af429142e580723684321803d241621dc84d422f88ea368401e8701045e34846738d0708f600c41728d452ac621d46da825f0c86426c9058f5110ef36cc3a7869f1b7121d617182e1047a09fc434c8eb11990b9623a8701045e341c673803d05c20b7c12e95a12ac6506c15c8db50c820b940f0478784ba00f2117c03d0d36010c3808da10c8608bc01e86a305c60b846708d031a3636a401888cd08f6011c401909b1fa61d3c7ee8d6104fe09bc11e422f861a00f43508301045e119435f86a30e421a6c36785dd1b22129c5ca4731857e08f2380c475007a03246bc4475807a031401e959f1a050b962da920c823b00c4a4d403d807a02ec08e42a9995a364204dc7a5143501ae6648cc6807b3544186830b0536047435f8301061e026c23a86031a3655d401e806b1b921a5c39082e480d700f408e809b08ea1cc49938d1b061a0c2c14d81f92b1636ba01ec11d00d6026c23a8731264e346caba803d0186195430186cf0d7e176c6b882a90bd61c0201ec6550c060c34185829b05c60b84434803d048a19043c3403d807a510a434c6550c06))))) (q (q (q (ReplayFast.packedGroup 6 0x7ac0c588650cca0fe4096806101a2128424d96010f3501863e683d50e1200f499680608ccb09ec1a5c0c70d5504b61ea80fb019a0b443e68c5b06ba0e941d381eb031621940d0819b0259052608d852b069621b44788829029104b61ea87cd025a0e941fc83a707aa1f3439186ab0cca19c42a594630f364014439856d08ad04b635c879a81eb046c5b9406180c202a204ac09505a20f543e68c5b01f60d741d283a703d6062c432819b28c61e6c36486b90e7603d44c586ab0ce24f6422b856d14fa131c2748a7a81eb0f543e6879b0e761ae4a31809505a2316c07d835d074a0e9c0f5818b10ca0fe44c586ab0ce2115c2b684fb09e21c8c593409585a20f543e68c5b01f60e940d0819b012a29fc58080e7163e54743cd409581ea07ac4a5811b05a20f543e68c5b01f60d741c683a5074e062c432812d0342066c567872d069621b44148a8311e202540a4896714ed2a0e3e683d50f36518c39d855108ae2dcc2b680fd158929de04a86711ca103d616887cd07aa316c07d835d074e07ac0d0894b01ea046c0718c3d0e5a2dcc2a8946292cf1d34729494b85a20f543e68c5b031606840cd8b4c8e4f0b441ea87cd18b603ec1ae83a5074e07ac0c588651df21cec393486583420f543e6819b28c61e6c35c87292bda2194495894901ca28c2432c55110ca0dc44b0892702362a1a432c91709ee25121b8c0e901ca247a18ec939127a06f44a541f593f213ec49041eb81f60e941c682d107aa1f3462d81f5063a0dc40f58c268e4f03ec3e682d128c6262c13586aa86e30c7416883d50f9a03ec1c68c5b03420dc43768727184613dc610472781f60e941c680e701c62c2a1b8c7cd065f0cf4391431d81f60e340cd81f5155e1c9c55341f587aa1f340cd879b01f60e3416883d50f9a316c0fa8323065e2a720fac1a101f60e3416887cd03ea0c74629807d0c664b3413b9038863b1ae436484fb09ea133455441f581f60e941c682d107aa1f3462d831d12ce1cec39e86c70d721b24384803d09f62ab462081f703ea430218ec72901f60e9c1d2838d06ba0b441ea87cd18b60c7443284fb151e2a7455886090dba1ec429593810e2d0c7607d83a5071a0b441ea87cd18b6259a07dc2d107aa1f3462d906f032a06840cd951117f61ccc07d831d06e2259e6118b0d01c62aaa1b8c37110cb13ec53b437189f62c0c54e431d984e2abc0f5c0e3162103ee0f58bfb05a20f543e68c5b059a06540cd818b2a22101418e81a120de03eca31873d025a1ccc39d87290aa20dc4a6680c71316216c4a943718e0604b435586ad0caa19b433886030a960dc45748ad9166a2c1c54181ed037a169c3738865117617121b8c37112ce2d6462b8acd150f03d45b9437186e20da462349679646046c5a880e3151103ee0f582d107aa1f341668c5b080a0c145fd873d0e761ccc39486c9032a066c0c583070342518c07d84a112cd03ee2a89511025a152c551849b0ada121c14d8ac915a62a947ae8f2b01f62a1c3d88a8a81f73d4408d8b731db23a3c59180fb2b552a961b8836915492c8e7ae8f510b1e3b5a569ca7d09de29fa564cac909f62b4a432c0f510c92b4e2798b2295932b2482484fb09e62d52564c1ed03de13ec5b44aa38ae6115c20784e283d70b441ea87cd18b641bc16681950342066c0c584052a220c145fd86c70e7a1cec6208c5503d61ccca31855118d219c463c8c7708ae121c14d8aa316762b247ae8cb71ea12a8e5a78aa316ed2b2659d8f5d16522b243d88ad2965313ec5ab8ba5182a31745944c79931631de5328a4d18e713ec4974c698d561a9c253863a98831e7c300840f0906115c4c589678ce21aaa0f5c2d107aa1f340cd9511080a0c140d0906f03d6315430a916683d719b45fd873b0e7a0b441ea87cd059a06540cd818b080a0c140d0906f28c61a9c35585510c2a02ec4c5829b14ca259c4ca81eb125d2fee1ea87cd0f352cee1b4836b16752c0e5818ab08baf175c5c74b038f620e0c7ae41eb83d613ec59441eba09207ac27d8c1495472fec6208b03154631760f5904898ab2ab462e84fb18a9316e198839f08093146312842e989b00e49624c49a3d2437261fc6970cf530d67be96191e251ac634895428b97075480b45c78b8e1ac42e5448d8b1e12348a74c31a6fe4a6260ec8eb2031306613b8678982f05ec0d14c138b16303a608d40f0115303e2379074981325d49864beb997232ec3d98c6c91e323c409a8beb1bcd2ffe2d0937a97ef46f43488bfe97d72fac5fb80cb17f9301683990c497fb2fe45fe8bb3026a00dc0a08c09180930362c28c00981316847728ed525e235a4449929b01f22d847704c059dca3ba49788d6911263eca601c2532551300683992f097ff4a9c9124bfd826a050476a8133026a2fac5d98bf904d64f6477095351a621954ac190c51d92193c4ba94f526d64c349d2851123792fe609a8ecc97d704d447880cd1bcd2f467e9864310be00447f34bb58c9e09ac9b548f1976604d40998141176a2fac76e859f022200dc5e88bf917fa3b6c9dc90851dc21fe4287847f11e11076386870b08392ff622c8ee51daa098c5ff94cd2c2a1d14320909b04a62ff25ffc4550a1e405c770827f08f241e25fec0cf1d992fe622c864f20324bdc5fe82e107ae58548c68d3125f52f465d98141026a2ed45f58edd08b2) (ReplayFast.packedGroup 6 0x90a1f7c6f713650c460a6817127d107761a8826b24c906a62ea8e72817b0c1417b81a8803317540ee803f086e0fbc33486750cce49b405e8773003219cc23e9615096e0c421f7c5d503ba00fc21a4311884a1c2cb1440bd8082175405e8e73017a0fbc2ea831102863dea188c1dd0baa02f41f784671b2200fc00f86670ce61d147bd8d951f1e496c18888090ada229422b873521664c3428b8f8288cf02f401f85d51c2d0c462ea8d931b1e00bc0d9853d1d6502f62f284810e6e0c443e881dd07de00fc00f802f0cce19cc37887450932115c39a80bd0a061e0c6c28ce508ce2a2c4c140bd803e199c339867508ae02f4936851c817b12042f286730cce007c22b85030e6e0c443e883ef007e00bc3a28bb3017a384c25e8e14817b0fbc1888bb30de219cc00f87350f06199c22b85030902179439b87d1005e1d1454589831ef23b7c7998fcd017a3aba4c1c8a70b061f4e0678f348fa30fbc0ec801f0cce19cc33a866908fe115c28d8bb30fa649b43e847d38e161c1ca408185166d0c4624080410cea49b41888d050fa10c460208d050cd219d433385d507de49b439b84810622010400f86731ce239bc4c184570fa61474811498388fa16ac73b8ccd1cd51f4e01f80411baa1bc433a866707de49b4240801f0ce6115c39a851d0f06391c54780d7017a260c71c473780821cdc73c47d1803e199c3398a9c8e6f120400f86670ce61cdc482847f0e6a36a46d6930c8e6f0fbc7c491491f01147639b851c8bcb077401f85d5086e12940ee448183ba00fc2ea843688cf050c6c241dd8cd207642f281dd08ce1f4424044678bca07642ea86670ce619a42339625193517962f281dd0baa2a4c3e94a9d920a11fc39a930c952716647b847d383ba0fbc01f8041005e17543a28f711c2e1f4c6de8fb115264ee47cc4a938032199c339961508fa2a9a3e9c57d1ce63e0c2828143114d07761f780410baa19cc33481dd0fa639cc7b895c7095611f47bd8f8d1d663d9492d88031fa6033c47c8f368fa707742f2c3ef00821754739922b1ef512f62c188a688431f4c37741dd87de07742ea86670ce619d437886690992108438387252c4a4e3c18383010ee61d7c98685e5097a3d4454984c51ed92a4e5eb8c3706e6318225ec01f003612ac482844d08fa139425e45e58cd219d43398667007e077418883ef08424e3c2ea96250bca1dcc54984c926692a4e7098f5302222a4c5508373156510861f784c903ba076402085d50ce619a432a8c9b08422a74ac18c89098a39bc5548f790b0a11ac61c80e92ac12aa6385801f0ba2175433386732752115c39a851726192a9e25b841e954b14649864a9d89923db42628c88884312ac23e85aa87df19a40ec8a9d07de1084240c467193510861f78481153a1d943b8877d007e010400f85d50cce19cc33a86690842143cb07845709063654936930d1ee22a9c53f84b1154a39cc0a08f56954f151c0998e731c2e236c7b244218842119e2e885d524a64062210c5d50842119a551cd952619119e01f8f831c2e4ee47b244218902119c54e8765007e010401780190baa06cc33986750842108c226870d24da4c342588547026639cc7598d8f1c2e364c29ecf8d0a6f238c89644818efa0074333867527ee14fc29b801b031a04aa233ca9d003e199c339866908ce571c240853c88cf1dc42ea8ffd153a1df40ec86691546121c24285ab1936119a552cb17163a13bc58c4aa38ee217547fe8a9d03b2007c2e886670ce619d4378866908ae49b4885870b1936365243bcf5d049e3cf2233c5d5008239cc7c784671f063dc47ab858910ed2a7633a86730cce175401f877d003a4c1428a93f695372fc45fa87ab17c515b6240848508650fbe3b885d50cce19cc3349624862319d493683ef0e661c240ee803f03b2007c2e885d50cce19cc33a86f10cd24c342b68310951f00fc02085d51ce637545458e5c86231ccc384804100362a3c82092390f4245a43b987710f8a52bc188815f10b62bbc59b8f568adb1c247f5890517be115a1f7c67524da15b40ee81d90ba2175433a86f10cd20fba2b6c6670ce6007c3998709007e076402080190cea19a42b6901b06160f541ee8181261a0b4c48280d0951f1efc8258303203515b63b887730ce61c2400d85d10de219a454782e120423facb14856d099212f2547c5d50cea1bc48d643ef8e661c24020801b03660fbc82092390f4245a43d187730ee21f14a57831102be216c64d8b1d15de215457f4a8b8cd208340ec86670cea4dac0ee8b790baa1bc42648ba301d22b9c1ce91ac896f1c3439b84b686230c442fe4a8984a6073414380011fed2a1e13e845b282d23a6a6087f085d7215c47487170b7a0baa541c7330dd21efc3c04a7f8a86456253ec60b20391c9e81e872681430284a2c4a7b8356098c8aa4a778dd6176a4cdca9b09ee13ec5ee498b93ae1ecc4ea49678f82406a0bfc51b090e05fa4a5c2b5133521ce18f81bd0dc521b69ce88e490cb12a481848538756582a414c6d90e2d1c9e1df83ea8e4706e442a467189521aaa332c6eb2895171619285a703da06f437382eb10a6216445e88b9107a22cc2fa85c504222dbc3218473054a447c84b865e8937143c2a541eb901a0232096c067084901861ea87cd00c21cf43cd40618e4e0b443e680fb07aa316c1ae83a5074e)) (q (ReplayFast.packedGroup 6 0x2c404f8a6716f229a43d48fff14212de60588a67169e180c229844516f2284433280610cfd2de604f8411081e1ed45269003277e24bc51a84ed14862dde2b484de969f180c0588413081e298c2ff83050d362d3a5b4d39b088a112c3b396289307260c53540b18162180c22984452c4a2da25b9c60713312da60588b4f969e29aa5acc3410d352d3e389809e8a4f1c2439990bc816302c42938603169e471c8148837094e2c8a5a7c0b10c060ae404f866f169e1c3c5ac883716a3128c3564b4f8a4e02c43018b51169e2c8c41b46e3863e1b8a5a8cb5104ee19bc29380b10572027c5938b1707d22da49cb883696d32da49cb8a7096d3128c04f939714a6285c3d382cd14e52d663028a4b0f62297a5abc453088a1d9c135867e96a30ae43018527045a02c45a7807d106f20dc5114b4fa72e149e0588603057200ac00f840f169e19bc5a886070c12297451188dd277e079421786071466288c52f8451088a128c5938a4b0a8a08142938f1296a3180c2078989094e10ba5a7c0b1007a180c15c802b003e471c0f18b4f16a2264c302899f0e0e2374825876712f60cf40e0898716ab0dcc7844b518c06181c3048a5d11ba412c4f3833d0372283c1528efa969f26dc3038976816319b40588603161a19a415c809f0d5a129c2548b3b134a2d364cf87b113212cee3048a28966b149c4a44b23881e01f42194b199cd2399c72e82491ca923ae5148a2b0f4a28b2058d0130cd219b401e86030572027c229802b0822103c3568b23164e23ac58b80b11632092c121835301864c3478785eb1e35030e2078d750bd63692058c2b90c06030c0588c1d04592ca64c589c891d72c9c301802b049e2c6406188bf016223aa593c40f1e7617ac7974b23938627044d887b1094626d258fc41308222c8c5018a1906e61eb44f78b1f14e92c8e209841107020dec3d289dd13e6286c58fc6f920412c7658389a49633103c73585eb1ced2c5e2078f4f0bd63d6a586c4130056007c92a8b0b8dd6178215cc2b900560afc8c548378c0a28a215cc29d05c6111441b826127362c2c15c844b2c512c2e20784130bf635d46ca8da50bd6298a4c1c60913311a6e229844520961c843758676857320dc04f82b91b2a36942078d750e121c1c38585eb14ca29a43d683fb14210ae641b84530056260c585869b0572546a581cb0314cd1a6e1398453088a260c01e87670cfe104c2f086eb0df2103c2fd869b085e2c32588c9c1137218244bb44bd88a600ac2078f651ee2391494884bd11212c364d889891452277c512860903723c5a585c27308a611144c1803d0ece19fc2088c08960f261c3d9899e960729943d98a109603281c51487b31455260eabb8982906f1a5404f8451089620dc38387091b4a29bc535878f0f561eb46c68a51142a063c3b74aff933206f44f54ae994da29ac3d98a1495b32b645284ae7832e295256cca6d0f6229aa569ca6f0f5a29aa567c9e50f5e27c241bd5630d2a098441b4acd94de1ea45364ac9827a3b5241bc453088a00ac2088836958b28a4559c4ef143d2ac649284fb14512abe0189078955b0f543cd873f04892aae37a81e495530e741214aa7854a289c550c62d13312a765c281de952703a45044a8f8df60bea545ca8b135e0d9c4ee4a8b86c20d7c4d54a2fa8ae22ca41bc67b0cfa0174827456d996620dc10841a5801e039c0e1409f8ada00ac00f840f1eee3dac234809f1e7a28bc0d28e7915163ae40598e1d006255ac7c792a92636091c12981fb03c617547c94a8b834a027c2b68e79145e3ddc2298a8b17fa4acca644a8b834a39e401b809f0ada28bc79e8f771cf2103c7b584530112200c7e98fd704fe406498a8af9240d069605f8e1d0066103c7b580ad1d72014c517856d1eee11a42298445080e42ac132814b02b23ba40d28f80945f027c79e840f1ed615b47bb8f1d145e39e405680bf1d723874029921b228928be78e809f1e7a103c7b59193218a387440180b31fa63ae447c8f94813f15b47bb80c5019602e473c8e1d1d7200c404f8f1d15163e3c5478a2f1f252a3e6d68da90d2a260c7ae95b518992a2e2078a8b1ed5027e2b68f77081e3dac0658e1d08a6111404f8f9322be2a3a04fc56d1eee032c70e840f1ed6027c547cf8f151749047ca409f836615b47bb840f1ed6032c70e80c51cf200c405c8eb9053a36ac6d384530c06027c6b4808b048e096c894942b057e2ee2517d3bd1f29260e229844504e62e22496d15d24851ffe6048b828e6f0834447456d8e6e15b4066802b003e103c3ff8a1d0ce610d48cb83130c5227844c681e5130628ca3ffc40f019a387439b87ff086a28bc088802b003e24ac27a8933232e0c4c314891f03ca24644c1892c945f033420787371ed61ffc21a84510822112c96d8a2f09ae4b9c7c44a2f8056007c51f84f5148e465c189862913c607944c78a41130706f478e47ff944213a427b87d1943e4d7c49247378b32104420784df1ed63e2426b84a5143d15b625f80cd081e031c73c84c90ada04cc0a78f6b1c3a3ba4026803101ae04443ff473589e213bc4994673946228e4333c411081e13ec277892725b628ba2f2c6f10bb515b622884110992133437994cc8a7b0584852451d80be53e225ecfd3222112de576951915e11266283813921b512060b08b6a88cf193c1a8826b178e) (q (ReplayFast.packedGroup 6 0x114c222841308960fa46aa8efb21f62ee25e3c4eb147d2ee679984c917712e8e05b81fb0572027c22984450826104422587070dd23f7c8cb9069060226a43b390fb098e2e8c1f48f331df62ee626282e913c12e8e3748411098e07ec00f802515a62bec03f862f146d0bf617e8d5095a73cac70582031e1126a6015801f0baa0792315cd5107d23582166d5770ecd06663d78999192a269a05bc2cd016e1ba43838453088a104c208844b1fbe465c83483010682246487d897b098e26a205bc199059a18ac04f8411016e32541ee879d14d61edc5288569148a13ac23a8a36816f027c05b819915a62e8c5dc899f0c6628a25dcc7ad134e18cc5164ba388a6111433d8a4914d52b4e0cc82cd013e19a456982cd0cea02dc2e98453082600ac2088b8da042090a0ccc199016e261c50a8b698c66281a5acc66f14292b9e1a08fde88eb1bcc23a42cd833202dc04f8ae7059a2d46574863316012d3e53987a914e12d361f48f4e95cf066405b809f163a266431789888c570664315898708a600ac11f8245169e2b9c337899895cf027c49c8b78931b1c1c22984450826112c39c90fb2a1518ae05b8453082600ac22594e5048a2d3c4c687070c6218ac166917f0e72542a4c6cb4f08a600ac122823f0332027c4c6893905ab285c50d82d514292636229802b047e027c4c68a4914e629ac3d4866f14e129263d987ad14ea19bc537498d969e2566229802b048a24e693a8ef491f724e43d68a6b007a19bc3b388fb138124e6537803d0cde1d9c4e288fb85423552313c09f174a1ecc3d492c114e50ce604f8a19142e1e943d88a1b25822832166c453088a18c4315867683330ae4229802b03320ce434d80b703320b341358453088a19f431391c6859b066419c82b908a600ac5c6840507220e9c1214199857200ac00f8199059a266401e866f0cd225dc4c981e3074625ec0e08d410ece27623aed5831af10b360cc809f06060cf44cf899912ce269c3d581a11321066615c809f134a0b344cf87a50f62269c4c883d50f361e7c96087290e7e15442b489591302263c07e8199067613cc48c419987aa10140cc835d01ea24e2166c0b7057226644d280b10caa114c22286190c460cf44ca867f1326169c36f85c3117223ec4ec833d06ba0e941c6893913021cb43ae852d2b4a263205bc0b7059a2b9c5a683e114912d3604f8ae916b22662573c2cd016e02c415c8f371b22365404f87671eae0fa45244aad81ce248a524c9990672285219fc0b11b2236545b442cd81620ae479b8d911b2a027c166833f0ece19bc3348f5716a20fa44d7433f859a0cfc8e38a4920262c32524c09f01620ae479b80b71492471c2098411163a0ccc5568a1713ba26bc3d287b10702286c5068f57076640ac81085690dee2d32556c3e9174a3d5c0cb83ba9493269450c834106660fa45388f570f6e2b9c1dd433f859a02dc183840f155a0d04199833f174629c44f7893501ce28ec279905914912e8e05b82cd155a0d0404f8ba3174a285c3d88a0c974b1ecc3da8a529747027c16680b70cda2ab41a0833301620ae479b8ba3082610441f48751142e27747bd87a507060dac50d894113e614ec37e9020974702c41358f56955b02dc04f8b1d11ba0d0c4bd8919277e26a6073898c859b02dc04f833d0672267c16689a50f4a269c03080b706720cf44cf809f059a26943d289a7066225ec058802b003e471c4bb81df070250047ab8ef9169d0b36337866916a225da05bcb8901620ae479b8d911b2a027c05b87671eae0fa4556866f0cd22d444bb89af137257141668f8d13521a144e24b51816236446ca87671eae112c222841308a643ec15c8f370056007c1248f1703ce4bdc39c902e955b027c05882b91e6e36446ca87671eae0fa45568a14969b28242758a0a955b0ae44ecc45300561a6ea358421080902de04f8453088a02dc34d867d15d22e3415c826b080902de05b8b4c93af009422587ff831602a205bc0b105723cdc6c88d95013e104455680b717462d441f487ff1ead02de15c86ad01623e345568f37013e51bc11680b7272e3acc14389d713b21e944ea4ba381622e8cae29018974736446ca84110ffd2d4604f8a1b14321e9481f8a16955b0ae45d180b11f1a1ab479b8b5108a600ac5564ba39df251bc39f92f696a32d4414380bb1d652d4604f903f16512d3605882b91e6e36446ca809f134a2d3458e89870e420fa43758b571ead2d3e229802b04d608fa5a6c2b9171a027c3568b4f134e1e6ca3186b90b321c845a64b4f813e1e9481f899e88430f4412240b18826103c30180b1169e10845d18bb9174a2d443058a2520a226225dcc413081e17ec5324b51969e2e8c334866f007a02c430182b908a61114209802b003e112c2078ba50c162d44384873321f61d9c81781e70bf6265403e822c96a300f404f8bc70f5a1eac5dc8bdd16a229325eec413081e1c2c2ff876717af0c148064bc78826103c5349051134d2ee6209840f142241444c34ba58cd2104c20785fb14b12e8e21080b10c06027c5c48a651606299c3d881a114992e26209840f0bf510863018413081e10842ff8305207d2de64d287a9134d2d561f483771df6297c0de89a48843180c46e8707169e00f4058802b003e27a45bc866f0cd240a4374876703c626e44ca842103722d545084b798c06) (ReplayFast.packedGroup 6 0xcf401582b908a61a6c10982d50136199422984450cfe18bc349845108960e941fa961d133a062c0d085771f3a288216ac2130136199422984450cfe0ae413584a88427026c2298445042619dc2e9832f05a912a619e845308a241bcad1840485ab084c04d809f03422b62109c09b016e07ec15c8445003e084c16c82d506120c043b389bf16320bfe0ca809685ab026c1d182cd016e0ae44df89eb053e06e44e98d3d1a821d9ca35421381360ae4229802b074e084c19e869a84270ae404d83a717ae02dc0fd86750826103ca7e409b842609ac10980f5016e07ec05882b9013e285401e809b1b2a1d9c8e38a19161a285c3d884a91419026e4d78a15007a07ec229802b05b2090c04d8a0f16ae06ec6a04213888a084c00f82b901ea26bc05b81fb05aa0b6458c8097059a285414f89c914922844381803d0162195404f84530056090c04d8a0f0cfe06ec2d385c7192a4fdc39c898d1a763c6c45a8a1b238a29fc50b878d1e26282436c84c30fed026e20984110c4619a42e98a171432408404d42d98056007c9eb42d581ea02dc1668213135e28540fd80b1013e114c015801f1eae092478b925503c6090c50b8669068e2c7a109c21313ce099c9b8895901ea027c50c8a170f62283436b80b7065a1bfc49c8a0f05aa02c432a823514920f744f98a110f3e0ce416c81ed0b4e15a44ae85c314160f1c45c80fd05fd256607a809f0426099c9b8895905a92b3603684309493104c2078fbe93cf03d45ac421381ea2d6407a89dd016e07ec04f8453088a00ac00f821303ca26a4336962515d1084e07a8a19016e0c8413682cd016219542298445081e24e45078677037a3c5c7878f091caa171c349836b070622ec78d8f1113e6236c41f823504260a0c4e4493981ea027c209866d15d21bac10a92ac8c7b046c76a42cd92720ae40588f3708a60b34222863d0cee1a4c79891c713ce09b472e49e7848e103caa78f2e92730ae4166863d238e099c77d463d859a0ae407a80b70c7a2d6450781fb0056007c0f189af03763bea47dd52d037206ec4f3463d857235446aa87671e56112c222841308a643ec16689d90056007c1988b8f17723bea166c2b91aaa35440588f3708a600ac208904f059a19d402e42cd857202c479b85d301ea027c22984130056104410a82cd0c7a188c33688eb971a23aa31ec09f01ea02c415c8f37042a289c166c2b901623cdc20885d3013e114c2288445082600a431486250cfa29ac53687a514de0f548108c5b13fe27ac1b58f2b04f60e9472e8951025e23c210aca0706c218a457440f581620ae404f83e1059a03d479b85c50429189e3148a2a8b8b0d842e24215881e0ae407a8f2f01623cdc1668453088a471c33b82470d263cc431e8fa11cba482405b81fb003e00ac31e81e5036603d415c809f059a471c1238453088a19dc0588f371e761a4c79886271e560c9432a82151072465c45489390b8e297a31ec09f059a0ae407a91c7048e114c222867701623cdc79d86931e62189c05b81fb1e562d5431e88fb26e224e477d8a5f037e103c797826d1cba303c75180b3241237fa49cc09f0f660d945a78939140123ee04f89ef0f520d944f8893913b518f63da842d26e227ba313c40f1e5e11cc6aa8d51170e2e0c72e8efb0c4e163c2c48f3327b23cd2313c03920e90d863128623160103d61b080b7054a0b3404f80f5159a18f45a7862f14561ea451640f586c20b341f0809f08a6111407a86770b8b2ba43148a2681eb1e2c1b080b7013e0fa416680b101ea186431186270f6a299c52f85c5232e27ba313c2cd06c202dc07a8623238e18bc04f83e9057223ec3138a5491f70d8405b82cd01ea188c30c809f07ca0fa415180b10caa23ec4e68a4d14963be436f85a70e7e170c4fc939d116923ee1668361016e03d431191c70c5e027c1f482b90c4f465c0fd89a903f6007c012819d00fe09ac56940f5813e0fa415183e10826103c5948fc31df2409458187290e7e15440f6842d11f62e943d986270ad228044b68a47032e03f407a895291f729c45018a55032e06340ce895512de412449a442d8f6a1edc5384361813e02dc15182cd07c20ae4216836116522ba41ee879f0d5a1664315cba514e21edc52a4361813e02c41f48f57016e0a9416688dd11f60d843da862a91f7114c22284130cfa19dc13b8b0a8c57237415c90030c5612a44f2462ba77e0ae42548a3101ce24aa254c4a90d5910b6058809f07d23d5c05b82a5059a2b3431e8b4f11ba0d843d489f1277e400c51e80e7126d0d864e189ef0cda09dc9e18a5e859b02c415c809f059a36546c88f370ece0fa47ab42cd816e0ae404f8ba3059a0b7c37a842d0c5642f4399873911f60a94795836114021eb450248fb8c7a27043378a6a8c7b1eb452489c48c5735541f48d64885b114c01582fd8756533a166cba3016e07ec15c809f135218ac17e8afb03f6195400f8025059a01fc21680b3017e1d743b387091aaa35f468f8d0511f60a942c68bde85fb0bf43b38d5519ca080c6a042cd859a07ec31e4afb8efa36046c287668c7b1c2c03d863c8c5702dc0fd89a917460ae404f8453088a104c225862b17ba35945698f2b21f60a8c1528f530b1a2fec2648afb033a19ca5fdc01f004a01fc21680b3017e3d447548e6717bf560424b4bdd816e07ec4d482b9013e)))) (q (q (ReplayFast.packedGroup 6 0xb1c25444c3813e29c43d68a7508a600ac21644a9813e29c43d68a7508a600ac1d3842d87a608fa210c6f90bc50f4e229802b1df21cfc12143a7813e10b452a806115d20e9604d832f859219c2163c0b1058e0cbc1d383a507524dc21d2c3a7074a27bc04d834b14be26940de8f1307a61b3c2628a3a87a710441e986ed098d0f4e49a80e714750d2e209834a874f026c20983a70dd6189c2ed43a78056007c8cb81e5074b0c4c515432f858e00ac00f832f074a079c0f188dd0c6229b21d2c02b003e404c8cb81de865f02c404d8413067e0cbc1a5c6eb0bc50cfe229802b170a4dc2197c2c714be270c030809f08a600ac4f786e706e63ee40e088591e1222e41d98a6d047e0d4c5248c1f14ce169c2e48a2b0c0e0c4c5bc42c78162026c229802b0f0a1ba43bf8739075e090a15ec0431e3207044df40b180c2026c04f8941057a0b1c4a980b10f6a1ebc4aa89570dd21ccc3bf40b1816224f4163919712a502c64a482c712a60af420882e7065e245c19f89550dd2133c058433f85ce0b1c4a982bd00c2250404d809f082610443a287a9167a255c1da90210dda02c2197c2c712a60af404d809f0056007c80193e327a625543758951008618c43a681e5063a3c4a163c2bd00c2250404d809f0f661edc3d689551292255c3e186f3128a13e448b819d12910af60308941013e0af416389530f6e252429c894509f2067448b42c780c2250415e809b013e104c2088707058e25243d7895112ae0c1e01e876915050b1e0308941057a4f8c48b8539128a11442228411081e53b418384e309da251a15ec09f08a2111420889550a9a1ecc4a980b78dda1332030c1a1032a02dc04d8451088a104403087850a8e067e37984cc80c3027c0308ad9033e066c5288a3709ee24c20cfc4510dda57b20a4c35111e102de0308149032a114c01580b704261144014819f031604aa0a4c35d00c2114401483a5071a0e9c4a8812f13fe29b40c581a112d60524528419f92a21144222817f0342152a07ac02b003e1bc455540b181ce251204ac93101c627aa030c06101620b1c04d834a80c302c4030833d058e276404f833f00520e94228838d025e0e9ca6681a102fe0252058c4530056067c04d80f500c218bc058802b067a114ca35823e8163084c1fd83d31361018604d803d01ea018410982bd01620fec1e981a1065d0f4e229802b003e0b34873838b208a077a197c3f50426027c2098411005227044da893b0f561ec44e289c30e121e743b493dd02fd0af603082130136027c19789d703420af41e995c528d60cc4a0382cd138210844da432f80c2114c015819f065d10863d587b1138a259c4e1432f97ae4fc403082ff88a64f32109c445003e0bfa030c0f501360b1c1978bd700c2108405d93f1018e114c015801f04fa09141e8907d0bae1012030c1a1013e01841094421858e0cfe04d86aa865f0b1c04d845100520e941c683a7025e1aac1fa809f08a2031ca66832f08a2533404f85990f3e05fc4aa89530f4a255a197c17f12aa254c3d8894885ab15ac81542cdaba256f20cfc2bd047d03d604d840f059a0b5419f80f5017e067a07ac413081e03d416682c517ae17fc04d82d514c606544a8802908a2062c0958453005658bc19795c5084242c219fc413081e03d416682c517ae17fc04d82d514c606544a8802908a2062c09580cd018e403cb17832f96e6260c52d86eb0ddd0b5616286a6859b03d404d82d500860b4481c86af018e26c457c82cd1cb90b56229802b156a03d404d8445003e06544df809715f2397479c82cd84b63caa15cca5b0cb229b207ac09b013e11442228029081e0fec0ca818b034204ac07a83a70a9602540bf80c7017e1abc0cfc433144d025622889511292255404a87a712ad03d604d80f50d4e254207ac445003e025c0148451025603d40bfcbb3270903d6222845108a600ac2a580b78722090a058c4530056575a04dc0f5059a02c415c8f8d016e026c759828713a61ab425389ca813702dc4eb809a816f05fc07a82cd016e02c40cf92f72b9202cc70b419f82fe03d415c823505aa067c19f42d5846a05fc07a82b908a6111433e819f81761ab20bfc09b07a602c407a8d911b2a0b3405b81fb0572027c2298445003e009414d8bd70ece09ac1978b570cfa0e2c1a986650d5a42dc77c95c90426385c0cf84a300fd03d607a817f05aa026c04f8413082212a41c691c70ba640840d08212895303d4197c453005609ac121421384260cbc52b87a514a90cbe3d587b114e9084e5388a730f4e294a07dc38b048503d604d82b908a600ac07a83310d3503d607a85d304261894336817f05aa027c22984130056104447540f58426103c15c809b016e07ec0bf8453088a19fc4d4869308a200ac208844b005209b407a824507a2101418384e3032a03ec0d0818b0a9615c40958f9d10b6252216cc40f086103d6109840f0572026c5eb80b702fe114c222867f048e1a4c16680f504fe0f4c14d82d9040602cc6ea80391c22388c95442d9881e3c3c78882ad104e23520bfc2130d2600f404d80f5016e07ec15c809f08a61144222802b08961d14337866905b20e8c47d8d411e223c6c3b3866317ae3c4c2c793951132227c3dd878b0f1e3c5411f93f707a60a6c0d0817e85ab084c01e845300561c1c16a866f0ece263412142d58136) (ReplayFast.packedGroup 6 0xe5415980610136104c015801f28a20e9e37585c50bb50d2e15980b10ad210b2159c2b30d460acc15ec215045602c404d809f06960af429f86f5206e0eb21a5c4530056171a15ec09f042a18ac0cb80b085670854030809b013e0acc15e834b15d218ac02183a714e2196419789c0874f0af415985b5069602c4115809f042a18ac29d86fd00c22ba404d841308221ecc3d689ef14ea4084501835f0bae0e9c1d945d79e1206f40e089a50bae270a1a5c2bd042a08ac058809f0a7e0d2c2b5ca51095b1edc535434b813e085415e80b1045614fc1d687090a860acc04d8413082200f43b484ad0f6e27b42b581bd03820d2c4e085d78586056413e456b875a1114784835f140248b477a44ad9462294c27c84eb12564d7c51f43d387d23cda1d6c3ad14ae1eb452943ad8f6e1ebc539434b93221edc4cf42bd842a08ac058809b013e0af429f86e906960e5454183ad20ce26443d789a6875b2b9c4cc43a594de1ebc52843958e0e08ac20984110ed20c047ef434b857a1ba4058822b0a7e0acc2da82150136027c18986cb1a7a1e041d788fa86271ba4383841308221da485e8a830e722b3c0de8f0906be27e43d78a04857b0acc1a589ef14560af418989a4857b08ac0de82bd1e2e18bc53642bd88a2111430193bf14da0af42a2434b8566085411580b10136027c3da834b074a010c3a783ad072a27921d6c09b00860acc32c82bd065e26c21d2c9eb06ee0e560de815b1e110d2e2b58215013e1ed49cb8991057a2622159c215045602c404d809f0566104c29f82c729320c1e52587b714b90b1e20984110e0e0d2c52587af14b60c1c53042b3842a027c1598a5f0f661ed452d8a5d1496288c15ec40f0c5e128c21742b3813e026c2ef80610b890856030809b013e104c15e82b30bc6177c3788214856708ac0588061141e0b1c1ca8a190a7e150c5068a090566261c82383d28567018450783951432026c1638043007a0af411580b10826104415983af095a1da447d8d4085670184058822b072a28642a18a090a7e28341e982bd00c20e5450c80b1045614fc50683a513ba06f478482c70136114c01586e90f021ce44f98a8b048a0acc7dd43a580c2026c04f86f526e21e0450b87330f56286a1cac09b058e010c030809f0cb226bc1ca8a170f620e94506439580c2026c1638043013e1d3c15e822b01620e549cb8986872b056c7849371068306f44ee42bd816200ac00f8341072a175c15e83ad075e079a2ebc0b100560d0400f839528a20d740308a0f0136010c25689dd0dce189c50b85698bae1342256c3ad0752286432c89ae872b01841a08a0f0366244c11580b10136027c203840f072a286436f82bd00861d3c3a386590cae3d3c6af8d63135e15a450b87b1141a14ec504862703a2261c3058f57095a284430d8a06895b179c2d3863b0b92128c45a8f510fee11a4256921e8c4f283c0d984130056007c20789dd03ca4e1c8298859142222e430285a70b9115a61ca82bd068208ac22884450056007c2b485450dda465c83381e48ad301841a0822b016214ec504856911ba400c55689dc8ad300ac00f866f0953465c0f242bd80c20d0404f8ae90952465c15e44a98056007c46e9382872b0d0411580b100c214fc2a18a0d14122854030802b003e0e5427a8a17205253621cac061072a0f4e27a8a16872b18bc5034341845602c4030809b013e104c1a083950a7e1bc43c08a0d0bb61ccc50d87ab142a188c50b439580c2026c04f8413072a2ba437582150bb50e56030809b013e085450c80430e9e104c7ab85db0dd61c4c50b4341845602c4030809b013e1144222841306820ebc13782c7042a231c35785450946281a1a0c0b100c2114c1a083d3072a439a1e9ca19013e114c015801f03be404c50b87a514360f4c2e5434188a60e74873422b816208ac2298061068212a450c434180c2026c04f83410ad2177c5078c350e9a010c50a4569813e026c1a08569167a0184332834b141e19bc4c381bd0376189a337c635140d199604f809b068215a459e874500c22ba45b48061013e026c3a28ae900862c1c3318215141d198e32c81bd0c4f26bc1d489dc8683027c04d8b3d0e8a0184015801f0c4e2ba41a08b69042a51421a0c09f01361d140308ae900861d341a08f7b171228442f58f7e8c4f027c04d8b3d08260b1c2eb8a77013e026c1638b3d0056007c9cb94508baf00ac00f86230c6251422e3c3a917090b1e0308a14857b027c015801f042a281c31a81e4845702c404f809b058e2cf415e83a90732171c131822a8b8f027c0cb8ba48457027c04d8569069608ac52d89eb037a15ae21689988ad33c643a68f12885b0c4c5134341881e3d9c3a68f60867f10442078b768457026c1a5809f0f6a010c3a68f1304560cfc61a862f13be06f44c4433f94960cfc3178a22867f026c432422b88a60b0c1a08631045651bca8042bd8136114c0158569085a15ac1a082bd0c6251bc11f42bd869626fc52d833f0cb20af44f5456b81360d2c2b58999137e296c32c81bb1e3115ae04d834b013e010c3a68f130ad60cfc32c88fb132515ae789809b069625dc8cb88fa8ad3027c04d8b3d08a600ac00f8a9d013e026c59e84530056007c2169013170a079a216c09f0f661d14229802b085a2d3a163c453058e02c4254c09b0f0a0ebc0158aa8858f)) (q (ReplayFast.packedGroup 6 0x1b5436f86d70bc62972261c455210112b627a866683bb193c0ee44a982b62ffa251c411120910b6132868287a709cc9b643b38b2a2d821b7c37b06dd0eb609c91dc857b00dc15e43ab8f4e2cca1d3c4591d05029615b80a4874b0f54a3e438b891632c21b8c03111c50d86a5b955880df00040374339806e45ba197d58f219d0c4e01b949c860f11248f642f988be57d2163c45f2be50b0e01c93bc857b096ca5d422b88ee142a0e0c4f31261039647d899312f607044bb4095812a247c49e80e513c1025604a894501ce245a10ac15b0a95083e0748a36833307542ef411b87a20cc41c58404816f254c07189328163104c2078a2520a6262204dc4110df6133a04ac37113c2038c4934061816204cc08d8095041e026c05b806109920852030c09f01360184058820f0f5227bc0cc80e31269066608d809b041e27bc05886cf04550186058811b041e01844ee80e301d2248c3678a088137083c04a811b0e0e02c409980610136027c2298451088a00ac00f86e9060e0af42a382c30d9e428417c90bd0e720cbc82383a703ca091419c82c70626066219cc92309e2282a197c3a514290be601e83a507a50b564788e67026e391a161c307041e046c058813308a211142a389e50d9e038c49542bd860e046c374820f0e0e02c4099806108a21114209841127c614e40c694ed060242f43b48739026600a4228812b14f20b0c17c89db01c6248204ac20f00c20af404a89dd1432046c05881330136027c2098411016e2cf41da90210dda2a4a15ec11b016204cc04d8451088a1ba439985270efe0c04a764095823602c4099809b08a2111404a86cf0a9a0b5415e80431efa14b451b42d58162083c08d80950d9e27bc115c0e91475025611580b10266046c10780b701360af40218094816f11442228411016e153215ec0b106fa0d8487c422b8162083c49a80e313dd083e8cb811b80c2027c10782bd142e28643d28a1b07b202c40998061057a027c1078a19142e1ec450687a514360b5404d8ae900861d343a7811b0672257208dc9f302661144222841102363b5476f822b07690af604d809f00c2083c57480b10266111400f862b057a0cbc04b42bd813e083c15e83d9075a083c058813300c20ed41d543ad816204cc04f820f0c560af416a82b2875702c4099809f041e18ac15e82d525820eac3d98a0105f225b21d5ca0305f225ba16ac451005204bc16a812a857b2d3c3d987ad14e90ace0998451088a10440bf822b90fe1532107c0b10266026c04f84510052083c11582df0dea0acc097852707661eb41d68a05075605fc15e8539126e13e451e43ab85be1bd42938133088a007c04b83ab05f206344b843b385be1bd429380b10266018404d809f088a007c50d87ab141a0ecc04b83ab0f0a41ec29c892309f228221d9c061013e0b7c37a852714361eac5068029016204cc228809b056604bc208840f02fe0af429c85971246282426f84ed141508ae030822b13ba0ecc2648a0909f213ac491935f14150ece04f806101620f4c1d98a1b0f56283429c8a9287a700f450a43b38e661c2485e86f3152508ae04f84110f5a067c115830686c302c4099845100520d2c09793dd20550c1e04d8785016204cc222801f060e026c3c280b1026611440149256869704cc222801f060f4d1c0bf422b816204cc22884450a8e08ac0998451005208547e4812b1dea0b0c17c89db01d227da17cc3630c790b0e4ad80e912c108ae22884450266151c209841100521dec10a87091f9240843b4812b007a34bc4b5811b13fd085651e80e913e1083e0588061013e285c11582150a7228e4107809f0162018450b822b0a7228e4099809b08a200a4159812f057a039449942bd8dea0b7c09984450826104419a907b05f21da49a28d31026a3412159c6f50e720e5c3c0421588222e0404d87850162114c01582b30e7208541d58242856728e404d80b10efe1bd4107422b875a294c3848733095a00f485e86f30dea085651c820f81d227b2058c061013e114c222841300561044058822b042a0acc1a582bd041e0b0c29f8543075a1c241838a53095a00f464a876908590c1e04f8061016208ac10a82b306960af410782c30a7e0eb439987090f6e294401e90bd01ea18cc51042c38056007c5748b5106c20792107c2bd06960acc0d9821500c2026c04f845308260b0c2ed86b90de22ba4315830713da29c45a7831f0dc62e2477c88591606262c41e820f0b962c72107c1ef081e0a8c5b7820f167601b42518432860f026c04f834b00c20b0c20985db0de22ba410a862b0f66219426142c3857a0d2c1598215045602c4030809b013e00ac00f81e503ce0ecc1838ae90c560b0c2cf86ae860f1edc209840f20a214fc1d7830714a22934161860507a63d5a1d9c2bd056600ac00f81e70696085411580b1013e114c22283b30a7e150c1d783ad0e663be4216d22d1f8d0ece209840f0566007c15e802b03ca41441a58a6514ba169c4f686e703ce06cc10a80610136027c574862b14e20b0c37186af10b2128c45c88370b910af61a582bc872b104c9f3434b8566026c015801f072a0d2c25483a788261bac31185da86970d2c10a822b0162026c04f83a70a7e2a0c1d243a7872a0acc030809b013e104c015801f07660e9c0f243b386961a921cad39708590d2e1a5809f0162) (q (ReplayFast.packedGroup 6 0x19a412482511e3119a6a9c82571e7118c603087a314d61c8c4f545c78826007c35f94ef0bc50c3612385c7061a14b605886330c4a0e52186c5c70c620c3412380b100c21e8c4cc862d0a5a29aa318c0b10de22a842f245c7861a091c058806108a611142e3867d133218b46c88d9516fd189e03087731ac235945bf45c781621b9c030430d848e02c403082cf0dce08c63018453088a260c33e939b03ae01843b9830d0c0602c40618b1716fe0b8418082310ed10b3e30182470162114c2288445072a01f498240b1944e01843bd80b10fba0b3a058ca270826103c31890530c4e180c2e380b10cd21792058c631144e07ec31386030826103c82985c714521dec51680b100c21e8c515872b0f561f7c3ab8a068f63018437c81d7167d18c631886270c06103c4c48a291676182c51285ab144518c651380610fba1ec4167c7db0c620b3a490cd7d007a114c07a90bd0e7243a23adc6d700c21e8c194871711ce22bc20384f50eb61414a41491f82a23a4248ec2a3142d245e4ba866691c7190c431865c8f8f4e9ca43477b944e01843e387cb0f551b8636b88e28c4f189c030859b144e1144208844b081e1dec3e386e125b64b9a313ca2700c2189c48b8f6f0d3a3e0a48bca2700c2104420784df122e1a74a338f64922f103ca338f5e8c4f289c030891709a624743ed819d0c4e249248ec917123a1614510491d89a6289c0308f830d3e3cd45108ac50fba1ec43184917881e1044a32491380c21a7c7c6490981663ada482c451088a152c2678dca91d723ac50a48ff871e091247dc6e913a5133e03084110de6133c3b090bc83830704535431f863e0c844c3443580fa18d421a430f8f2a138c18790bc91d70a8c4e94633894e18ca471c3290e2e23fc9bc4675933219d453148c788a211142a584c887431044207856f09bd026e22884450742152c04d4829894a20a243cc07b086914a643c8a3b12aa14a452a4879ac5a2cd44a2438f888a007c1c746738822103c39f8673095a294c27492db148d179620985e486c728541b189fe8f0328441b189fc846301f416582308c131824305860714c91bc637887808c6718cc591478188261e02432ca17054a267a42dc40f085e10c403e86368ed32a2c4f9876913b521662099498907727744bd82a3138d20de00f83af01264b7a1bac375127a0d8c4ed437586ea0d7c49f4829881e207603d84308fef2bfc52d47d1913e1eea332c45108961e542b8463b8cca286431d89dc8ccb19944f78373138519961bd8664872b177c1ca9406871f0e341c747cf8fbe188a2b5c7e303421f8204fc56b0fd2027a3e1ca7314c227c4a9589a68f6f1edc4b2855512c51ede2ac855f147d1e364e689d509f624721c7c38f012d1dee228844b020a15c2393c41308221dea31dc2e7070219922edc2b7047d0fce22883f289eb1b5c194881d0e2d139e36b83290e4e1c5a1f9c6f72bd90eae3788526859f281c51083ab14521edc04f87e5145a0f0c5108a290f6e027c194803d082610441f88879107613d450e86f307e62b143868b7f0ec63cac16482cf0d3e176c31d43f38f1a1b821d5ca070f6228b43d783c309ce027c1ae87cf14560eac1bd8377121226c44ef902d07e6262419283f08f631f1c03047ab8f562882318ca07144228b431887ab94522ac4510840f09ea28749fe8ab28f1b0d74015801f004a00a437f93a312860dd44ef46e195622882318c7af013e1f3c51584e706ba0dec1bb83651362277c4fa83f313120a8c11a89ca89cf1ebc04f87cf14560eac484902d120622bc39586e1143a2e6c192832713122494318935887574de41d585510aaa257c2738a1e8c7728a44c48a230c1600ac00f81e3136206ec53e8f171396292431d47578eae17143d589ca8eaf01843d186d70826104448188af0f1a287437b84c7118e148432a87568f57104420793790aa2137c0528a1f0abe257a3c6c4eb09f21f423c0c66924a107ce209840f03e51dee16f86f50da51da61b989ac8ecf08d44ff474787860ef4502456b8ad6285239fc4ad0ce64d7c27a8bc68c0b1b64302871688eb104423a46ff8de61bfa399c6f30a4d1bfe2088543099d06e60fd802b003e077c20980e50de2178c33489eb037226fa37ec9ed037a2972374ca6f0d0a298a186c319061a2dfa304ca5d0c12296230dc413081e186c2fd44ef949a13bc52146e7881e1a4434b842e8dc708d42a389808d9f2c9c79b46af933e18144c9469b83b61082341c453088a19dc8f9867c8ceb07b4a9c435588a6114422284130822112c014812f06aa0e3431e86d28ce329b44f583771429188603087a30826103c4f58a6b10aa180c82886208cdf0ef489f85468843104c21046678826104416f95548ccb26bc1bb89aa8caf3d6472d8c8f257118f638387090fc518ae535862194c6181452d45ff882600ac00f841103ce50e493f41f383e618842ff4627945213cc50f44ad8ce612b427c84f714a512b649584ad1265188e3ee87cd0baf04142bbc5770bae28fc27d8a468aef24ac49984ef1251041622884110896103c26f84e3020a15da273c411081e041427345d789e613c452945cb87ae4bda2e3c83714491716342924e8ad307c49f845478e5a0ef41b283488a7729c44148a5e8a730ae44df452d94da114c222867d137e177c1ca81b313d60e0442a450b8826) (ReplayFast.packedGroup 6 0x22f443382f1134a25dc371897885e322cc52f89cf136e151c11a89fa85d7179c0dc80c9045203944898f3b057202c4319835d00ba01843d18a5d133e285c4e088b304021bf44618393205a28041de83ec83a706e40e9891d133d074e03087a303a607d65078a2f130d074e0f780610f460a8c19489930c0a51540e940e5857202c42f381b9019208a4319835d00ba01843d180e504fe1a140fa89c1135e270c87684e683eb09fc0fa82c304d209d444880b10c660d7403087a308a611442228407005609141a883930732391c3e1944f0f96152c73741f584fe02c431984a706ba01843d1845308a211140158269048a0d44736839307323b743e1831d027a1f2c2a58f6c81cb02c42f381b9019208a425382b900ba103c072881d00c21f2c0fa89c1136a13ec48d41f580c21f2c058863303ea08d43c641f586ba01843d1845300560bc41d4824503ea264c4cf89a512f6261c37185c120160bac43541f586ba195437e81f51432198c50742f1864a0bc44cf899109f62462192ca17124613ec50642f18caa01843d1832503ea29745298a7112a628042e0852b077a21f457241f5864a06cc03087a305a223bc81683ed077a07d2168c0610f4614ec285871681cb0ae405885e7037208a4319835d00ba01843d187e501ca27144d387c3143629cc530832507261d1c9d0939911dd0396058857d0572179c0dc80c9045218cc02e8453088a00ac00f82f105a2106413480e5170a025a20cc40f0162129c7af8e6d218a3fec40182031fa638441f5c8f9072b02cc75642d18afa0d7402e80610f4609d4161889311322244835908f11ae516415582d1040609a46ea8d0107920e3e0598e3885e30c7c16182f0863f02c425380611ee21a7c79842f186ba09d4449906b28b20b4416482691cb90b4639580610f4627044d789110eb61b8215cc0b10bce06e406482290c66129c02e806108a600ac16887cd05e20ae479d8f3105860c7c72e42b987c20e3c7ba8275112622646b4908f248e0ae4156438f87c2114c0158685055a21248478d691132491c9228e6d063f09a41c7824285e30d7403087a3138a0e7c3e142b984fe114c01588ff1ced09d62079245092211a47b4422980c207c4109c3fd0fd507c610980b081930d740dc85e70162114c01580c90a7209d478b8637058201f43108333072608a40f8824484eb032429c835d037201742f382750c6e074431042758a7209d4058840f1eca39cc15c81fb00fa45ec70b42b984ea1144015801f00520794a288393025e0acc4a840c9837202c4030802b003e18cc064869f0592078c78b40c9816218cc253835d03720174229802b081e032415c8f0f1e223bec23484911e36224c2f7906b23c6516411f82450dbe0e341c985c9107622ec18f87f4857302c4319801f213d03ee4d382a314350326058863303720174228802b003e00a413f80c903c60794a28827505e20e4c09780fb0162129c2078f691cee3dd4478907081f7190c15c846d01f6491215cc0b1094e00f4030845308a2101c6be8e6d1dba42f419c87430f2a3dba07dc03d08a6114444988991ad2235c88f878b0e860acc85e808d1a09032605884a70e0601843d1840f1e1e34ec7888efb08d23c6c24885ef0be2224c44c889120d6423c46b888123c65164156933f223e1b7c39583c30b9222d4480885d0f26015426c841880bb179c0588453088a00ac00f824701f6030c0dc805d01920ae431981e3047e0afc166809702ae0c361128efb059f0944784422584ae2b72064c24700863e2c31b80c9016201f40308453005608fc4a587eb0427129442d40c99b3a010c123806108a61114015801f04423ce412180c90ad62be477a814b012d03264ba85fe80bb03ec0dc82470186179c0308453082600ac00f84110192084c31b82251b3236743b18f59059e3c6402e81e6859f091c229802b0492176c79c4225848e114c0158225059e0c341708242861b091c229802b0bb60c32167c225048e114c015801f03ce08846aa805d80ba1c9a112c2470056007c128824d059e079c11286f5072a0bda167c0610826104469e8f091a821d8a109c0fb048e030c0dc80c901620184015801f007a18cc02187c10fae1a7c0f18213061a219415282cf141d0c3603084130822355477d876304ae3caa167c0610f461b640dd93a10b4e4b642e4421381f606e403087a31326267c4d389870db2169c19483c30e2e23b447788b9205a172412b824d07d506e62f380b10c56182431986ae8193091c0588061082600ac208840f1b2a36447c587631eae094412d82571e6e39cc78b938b019210ca061c06108a6111432a8c3f0cfe19ec3ae869116fe030c6ca40fb848e02c40308453088a03ec10980fb061a07ec12380b100c2007c20886f10ebe06e44c194ef0baa2a8a0dcc0610ee61d7c05886f1048e10449cd9579209e0c246a093910371084e373867c81f70c340fd82470a5a1084a0382cf04260e5448b824700c2114c01580fb0c790e5612384530056533a167c2470a5a29aa109c247061a07ec21094070366171c29682cf03da01843d1832d042620fc47787170db61b5c53683ab146e4e8c23a85d68427091c0fd83950a5a08445538af904262852210c2470a5a0b3c18681ed00c21e8c2298413005621642f184210daa29ac9cf88ed107a18c431d823f0576)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x431473980932395027e014844508a601ac33b81db236200a4222845300d619dc0ed809f0cce1ca437c80a905be018400f835d073e0ea48448355056601ac01280610f46254c4a084f512a9027e22284530cee0c24813406b80520b7c2f38061013e02a43b98b7f061236549c886910baa01ac061409f8052009402e85e7008601cc7c589bf0d3601ae4298636805301ac099805d0162018420780f5015200a401e84a70c661a4406484331b2a024c03d8b7f1356030ca03891b167e039c1f7402980d601840148197037100a6035819700d61bfc07a80610ee61dac3b8805d0052024c4d589b301ce064448d402988a2104c208802902be06540c2809f204204c207ac06b026600942f380431b3201cc7c580f50c6e03ec0498e75033206fc1d58195013d06fe03081b9832a1faa0ccc40f1ece02c42be84a523ce3dca07dc025008601744df40f5804a103c7b3804300d604cc02e80b103f601f470c8033009a01d43fd8d692b5a39d404989be80e70094021805d0c0606e44c185df03aa26fa035c02500ba02c4228844500d6180c0dc80730152010c2f285df130602542a681d510522bd47be40a9837201742f380b1015218cc3368b10815306e430180b10462260c160807d21f901ce208941280d701ac01280b100c21114209801f0822103c0748d991b3a3d9c07a8109105201ec4828e191efa00cc02680730ff635a492d8e75012e132429487631eb202a41328f1881eb00940748d9d1b32010c2f38095099202c42088905094a133437b885a81d30184208869101d202542668453088a1bcc37b867681d3018434880b1105201ec074875f0ed64ad40cd94b7217903a6058882900c21a440cd87ea80d702c42078879004a3e2c6c880611b2a2dfc0588453088a0394253806b0ced0396207842f016102de05b89ec81530ba40a2893c804b02c420780250152129c62840c9881e3dc47b290711ce502a6012865500ba104c4df869b13d602a42f186f7146e039c074893103222542054c5e70caa0094535805d137e1a6c0548983133207b44f580610f4647bc476883d11ca240445e85b50366215433a80c90e8a1984467885101ca2854475835f0ecd03962f380610f460f843e282ad14de1ba42e286b30be503264f58a6d0ce20e0c0ca8950815302c43168198814b0b64058406b816212941f984ac804b029406481b90bce02c403087a3004a14e45358a5b0db2169c03585c91152239c9d091ef133227ac42d82c103a2031c543406b814a00945368539019206e432a85e708a211140d9806b053a09f404980a90c6e3d5c0f887550a963dea054c025014a14e40648655036601ac14e827d01262544536805d0bce02c40308451088a07ec03e81f10fd629442a583e10a563d4c709884b056101ae052802514da14e406481b90caa179c228844500d6039431b8f2b1f7a1d544a88f3306fa152c0d08a1480d714e40308f3703e21192012c0b1094e103c21880f5019206e402e80251e560c7c79d827500d622443aa88811e66103c79780b100f6018405985a11d464b2c2bb4025816201ec03084a7014a017420790bf037e190c0e9802501520b44346878b0fca03ec03581f5017e426473642d1881e236446b8817113249141f58f5e81f71d5420780b1094e42fc03d80b301f60df40fa81eb00c202fc2d08e6e83eb01842d08f6c81f7103c50b892307160ab42798f5f1d5a576442340a980c202c40df805d0192129c3d18d5f1ea209d403588991122423c46b83c901663aa2012c0b10c6602940648061004a112c13f8685050e03ec3e581f505a21d547548577074202a2168c9a5054628620fac27f00c2114c0158411004a112c014840f0fca15dc1d084df01523abc12295b31de9074e3e78060837f02c403d80610c66129c7ba827511223f4c0df87cf03a506fe2078f691fae242207ac0b1094e06e420780e5059212f421940a5837201743a280a5053a03d418f806b122503d60dc80a501ca364402e85e714d626fc0f882c5013e1ccc39f40e580ba179c030869f137e0b0431b40a5819202947ad80a501ea368407240f5814a1d1402e80b100c21e8c2078f7501ea18cc3e087d71e76074c85f838b09220f9c1f18893113241ac847865f0cc20aac32288b3117a230447289070c0a1e4453940f58bce216c05840a58e8a03240dc865500ba02c40308643014a129c31987d700d60c7c7a880f51e2207d44db8977037e080c84d8e11041f02fc73640f58162129c6be8633007a190c03080f5217a1d847b69099124239b20facf5104fa024ca9b8f1103ea08d4174883a83eb0dd4507834115c1029606481b90caa01742f380610f4629ac52d89bf0b4e1b640528637133236440f893a111da22e42e481b30fee0e8c37a8527013d029636c80610f46114c42989eb064647bc47688ef117240b42e481b31f7a254405288fb29ca1ccc10740a5816201f403087a3129608d40528363142a0f044b540e58162369425284cf0ce5032606480e503e90ae6252822995fa19ca0fac0610eea01742288029137e0ebc1cd8951025e0d2a072c0610eea02c42288413080e1044225803d094e1f543b18d7d0d7a36146c68da50b02141448a9482819306e42f380b100c21e8c06482290c660ae407289131e76074c17581f5037202c431981b30caa017419482d111ca) (ReplayFast.packedGroup 6 0x4c34a0541f184ee45820f7c08d1ad2224c234927683cb23148bc41db91aa16f4a3641d58b122db44138492817b02f414d41d183a212420e9c1631695074644988a309310706449889110323f4c078800d1fcd06fe2c590d927a106ee46a88931122228c29a94f10a6506e6b0d824281d316f410280e8833f14142c08532833314142c08533114a54ba0afc69122e5028e00f804120324bdc0d588fd014e028c4d0802d0e8212ec98641318c9e2a32094d23d03de4c6c5ed832b0ad90416026840911aa48f498d8bdb112607b41958017042216a43f7883881f7162c29740f5a76e3f8a079c04d2abe2352077c147221d03a6330800706ee0ac2073c2492b0d03963af9174819305341a8942e81870b6c16e87ec8183007c56f40b782c611e409e8fd481631bdc871400581e6001407740ab8666075ca0140a997ae4fc2052c7bf2035025664d8fc1192d024e2de952511a901ce23492d280d7007c22c847f0b26115c86886bd060d018667d8025934658ac92180fd004901761e6900880570d440a68129048900961e58840803f0184012801f0162103c252842f0e32104401585a1098d00ae0158061004a007c3ed80b1105224c42768a368057018400f840f082200ac2cd84de8057009400f80610fb6291200fc06b004a02c403080930c5218bc38c809500ba007c0158a4514a21044274887f146d007e035801f081e0b7c6b894491b1234f426b807280bb0254012870700c2199402e90bc812b009438380610822103c26f830f0209024e058845308a21114207842f019a4c12035c0250162103c21a402b804a1c1c05880610056007c20786290e32079485e866500d63c3c78a84d7148901ae03080250e3202c4314841100e61334035407393c629040de898e80d72bfc52584e91465017601280b10056007c16f83010d7e00f439286810c5207943fb8d3c804b02c42298445081e0174039802500d6129404986770c2e10ba049c02500ba024c030406b804a01cc035805d00c21fac049c69117110096039806b00ba02c403080250dce1faa012c05d016201843738025016220a44978a6500d601cc03087e3067e13cc521407380d60174012862700e6284404982df05c227a41af89fc812700940398093149a0174030876b08a2112c5bf85270e1a1af45348a430aaa3632049c02500e6299402e80610caa02c425284750eba28d45bf870d09d6290a039c05d00c21dc432a80b10e162dfc15c875c80d70174030806b0fb21dc4039870b012501ce030806b0f8a0094534805d0ee21f64039809384522dfa039c45108961c3435e8d8d03161eda035c06b088a114c02e80610f9a19dc03980930826103c2fd802500c201ac3e68a628127017432a8025016201843d184130822180c2e986172042299453389e913fa1cb41b590ba80d70174030806b0d221f84039819701d101ce1988453088a19f41cf868280d703940588061094e12943f0405d8162017430d805d0162129c012840f00d626e416480731e5e3cc4234923d092237fc448888124f2106c75180010156481c72e407380ba01cc03087df0336188a039c02514ca01cc53386d700ba01ac4dc82c9016218cc4ca84a700c21e8c50882a313a208d44fe86a906ca0ef4301886d273d01ce02e802500d626e41648a65016218cc4ca832d00c21e8c37887c10fae1f5452c8a69149a4e84477902d00e6253441b8b9718e501ce50883c300c21e8c36183f10f020a8c11a89d080d702c43198995008600f40308453082600ac00f8411048e14b40f18a590376196411f8d4114ce0afc3b1830c80bb0094058805d03e6298a02ec06b004a02c402e861714c50176035805d0826103c31b8fbf05fd01ae209840f0bf60094531405d816201cc385806b00ba129403080931aa219cc26787eb032a231a049c0b100ba01842528411058a1fac0cf867280e702c402e84a5004a29945268411081e13bc27d92db125d01ae012805d016212942098411081e298c0f994370c02266418b88eb0336138c2bb405d8162103c2188073048e103c02e8093012a39ac23492d100d5027e44a849080d701cc02e8093081e091c05880951cd611a403d802500d5025609980b100f6103c04688031ad2220444992451ed2009423484170e6a123a02ec05d016201ec03084450822103c04a80b7099a1324379920109be24c42798a4480e700942078f5f048e01cc73680bf018a02b47088f311d5a013493c88891002027a039c40f1ebe02940598ead005249e202ec0250162103c039843100ba02a4736819703ea050c4a840a9881e3d7c06080ab1e623ab493c8889102e23e47ba409fa28a099478840738162103c21880bf048e103c0398e6b00ba082c2be809b806e41d2039c469016201ec012805d0afa123c448888100d7070420b405d882221fc3394029a0be220a012c0b1081e179c0128029013e010c7b380731f1601ac7b9805d0d3618dc03e82c103a2386479c8f19009a45143fe889526c501ae04f8025008601ac01480b100c212943f5809b0ce5017602e809f004a010c4df409f80d600a402e80b100c21e8c22984450826103c054809f1382270c061867d16121ec436b86250df225dc21985e103da0cb49cf806d036640d204fc0a90162018404f84a70d321a447c686cf1ee203241338f168193007c92288931ad2)) (q (ReplayFast.packedGroup 6 0x4234793443581e60bac234923f0002300c78c42eb85d603cc104931885d748ac17543bda64623c2175c44501e611a421d80392b3a005c954907104aa23c409a8435077a384c7bf80b52c220baa1dec3bd02aa3d6a1ded61123820bac05a83bc886b2c6421a8f32888b11a4079843b007256749549071048e09544788f591efa3ce46ce83fb065d10ee01c95f6886b3ce40aa8ecc85d70bac7548eaf02aa3a42210c3111d91106e92d8eae820b005c73b40f381e604121f7c51304210416082801707de375220cce9d016a37da209ce9b016a37d2207d53d11e205d421c8f0c87e30cbc478430d9d3a0e0c74b4105861a0414160d22b1e250416160830d07e2020414e840f1e32104c78a93d91e12032c6f8803111b6041409d80d32b663b22209c30d058256e41f8440f98ea091c029830d1a820b04a9483fb065e3b24234914287e302e474c430d85820c341f8922b007256e47bc840f2412488c12a80891ea610468618bb2881f032c7094407a1863b921f8c30d058202e49158eae87d70e647aa430d87e20c3401c920704aa3d5c9ec81551f1a3e0c1f58ee2861b0fc41608695061a101caa7824704aa4fbc245841500da10c4123845f2b72193c7aa88b70b2e3d742c88c90880f1a5401c9207048e095406583f3a7de382a002c2e9028200121f8c2c1061a014c234954f048e096412a8d9d1eb20fec19791431dc90fbe06582c0861b0b0418680b901963774904947904aa3ac49ec8ea8861b0b0405c830c87d711a420485850876539c247430d9d6e0b0c75a42c1861a005c72e8efb1e7600e41618f39058237fca3c920924463cd458c808921864f64766813d1e650b061868f3b002e397423482c126423cca160c2c11e6a005c72e8efb05863ce401c80b327b23a8c1f1cb1929690b0600b8e5d1df60b0c79c803908d2161421d82c1091e2c64448815508e23b32194cbf90282430c795430d86520c3401c824b240d0ea60598eb486eb0d94337430d865211a478d924511223f4c47c8e9924563c4c186829106e90c3678d9245112635a44488081002e11a42048f15061a10ec000844128a64bc490380890a063b2478c8b19026607721ccc15511e10e0e86188f08653005c1c183991cee0e6c194839d81663752194c017009a0ca446584d301ee39c21cdc017082a38e4ae0956887330e0c00b84691cee39bc9e08dd524ee22440598fd311f238e21c1c0171ca90dd607a8f18858311a4160432ba8c203da194c4691fc6455c92c42cf88d20a160188c028503094c63a41e58a2a053c8de41bb82c210e472341b781be445a0d3c1472a0d04de12580390b1e303a087c25303d503d601b8c02802f031407a801703c903d605f80f5026e054c23090ab015a005c1cc8e98802f02fc02980171bfe54f479d401780a603d409b81530a2a11a4ab4849111223f4c04e81610256034c70d846900a612444488fd3013a220496480fd24f222543fe889324960a04142840927821c0c0418033210a030c00b810f0b52069a07ac0c5015a03d475780bf01ea384c1958f7e81eb031407a839b029602b48558151065a112487483d72c420a6c854909d060a51d20dac225059d03d607a80ad1d5e03141ce40f5818a03d40da95fd2bd63d1a07ac05301ea55a47bf813702a2014cab48f5b08d212440dd889281eb06d407a8f3300da0dd207ac09901ea0ca47c840f592fa06d40368137029602648e5801d117e09fc7eb88130ffa453407a8f22836b06dc05f81b486ab55a47c841b780a6026405f956901ea38c20dac3831c0504de062813706aa3b3209bc0c507c6014c06b8137010a0d542348409075200cc6a98d4f1e76124498d81291126005c0da81b724210ea605f83551bfd04de1aa8137018a3cac1f180d706aa3ce41d492bd003a09a405f83550c9e4f6479a8dff04860d1c4c24137826e03141f1c35503cb02b47514137826e035c0f280c506ba0d5479c83a902b20d54230864f04da472c79a801d27ee41da1aac0f3017e0d540568ddc87831b942e143bd9c2a4f6470541318c9e4dac09843af8cf623d433f4129a48204a21d4c0bf07510eaeab48f7e87530e6c0798e12874302b4757439b818a0e841cd80bf015a379c748804d2ad23b9a1d0c46903a23b321cfc15721110e7605f8382873711a40e84399a78237720ddd06b028a1d5487b843f03750e4e1ce8b64871706ac09841e580a60792090c12122650e0e05680f586ea11a46ee8ea301ea3a621bad5fd06c737fc1aac97d1c350d2e12682491eb10d068e08f02867f1464108433386523ce2196c5b321550cae92288911fa645047994329a48a22447e988f91d690a7e14f8c0685bb0b746f34325a7263752191c4631ef9055628a8154863f1454118431d8b6a0c3e327826b29e905560aa81dc85d70bac70c430d91963c52184d34322890bfe12f8351262d0bc624c8e4685d73ad405a8f3885bf095ca2d42dd82a2382a094c053248a22449258fd3025247d216dc01b23f90b66231864f1fd90b461a38351226a391a164c591181d0b1628780c08583161483a401f803e2e4215cc01f17290ace00f8c48820f007c0834299803e2682148c01f2a8109d600f91a4848b007c8f04241803e47a2118c01f1fdd08a600f8fc48423007c22b402d803e00b2105c3ed10860a420fac34f053209020f9c5110a26) (ReplayFast.packedGroup 6 0x382c12781ee840f030c00b820707d63ccc1678e12840f081c00b80251766082c9878f7c8417050c00b4207818607fc07ec0fd1c2507fe46d801681fb0fac00b40c38196005c07e81ff018656e41948f3483ff03f400b80c31d46050c47881411e6614540648f2a8187030c089c281002d030e065802501fa044c061801711e205047ac9495066505ae0898f391efa030c089801724b6200c7e988f90751044e065810d002e044c0a088f102d63cac9ec8f352b72076e0598ea282d7030c92288911fa623e428a80252032055411880a71d51044e00b8037002e02246b48893248a030a086c0fd002e050c4788141004a04169878f5281fb41c400b40f7828223c421c8f5881e7525447840e98b225582061cf91018603a400b907102823d6a074c017073241c2061c01701860fac7be40c3921224b4012405d8efa306202bc45f27bd01562c094c6802f005c73b80550196551402e405580aa005c02b839b1cb9015e00b839d002e4914448888100ae11a492c84d301ee4ed47384057802e015c0128409248a224c8358e6f1cba5214a2e8e47292a399a02bc0171ce9015608280c301d203cc02a8695004a08848ed95950baa11a480c92f704fe0e5c3528fd70c6e204c2f3888525e5015602b805481e7015c06180e9009a005c02a95691cb903a600b83250049030e02b80170186490473940c3802e03a46eb80cb002e030c074c01701d2032cb088dd081d3005c07481f91c71030e0618e6081d3005cb088e368187005c4be8e3e80af030c02b947911aa005c234889111020cac73840d980364b3a061c057009a005c2348e6f2abe49da049c64d067d01ce32581ac80af02cc02e4025802e01cc72a801701e600947f080731ced0096079802508d2162c2478891110201cc00b8057266639da030c64f0125015e02b8060812709ac8634025804a0186039805d802e3752012c02500ae01740398017021a3a1202ec06100a6232c03980f3002e39dc999888529f60172030c07301e6005c72e81f91ced017673882c51cf1015e059807300ab005c71c402580e603cc00b80251bb2015405a8e4100a648fc746405580e6005c73188d511223f4c0598e4111f23a32012c05d01e623542de88990fe603f402a829d00ae009202ac0f311aa22643f985bd01fa0174448888100e6005c02a80932c5649e438285ed00c22354448888124f217a4b1584d50e0a014c92589a3079622643f985bd01fa423c449883320d611a4102824d091a03a430981db0562001c388874907da0b5c89d409380aa03cc46a88990fe616f407e805d00e6005c04980c31ba5024e2de88d5112641ac44c908f106611a4102824d091a03a404982ab056217b41df820a8187015403980170166390a02bc8d51122220444c88d7112641ac23485eb2666190c91f80c30cb654ecaed868700ae1d241e68793158e0a3202ac07301e6005c4468cfb19fe015202ec073002e017406c8dd900e6005c746801700e602d4720810d80a648fc07940d981e6036407985bd11aa22643f980fd004b03cc46a889111020a7403980171bb6343468880b51c8649e42f6802481fb081c38a861281b3235444c87f311ae224c83588910b7a11a42f591c10c8648fc8f1865b2bb61834343955b04ae1c4c388872f079a2ae43c940c391aa2244440889911ae11a42f58643247e46e4343855b2ab5017603980f3002e030c7318cfb19fe399402ac5bd11aa224444088990fe6235c23485eb2666190c91f947f2bb61a1c02b8055040e0172061c073002e39d4079820500e6005c46a888d0b7a09340ed80931126226444a8d0d1a2217a48358833211e1fcc074865d000e184c21f86450dba1c4c9e284d509820364257407381e601cc0b580fd11b604f4018804d010211a420494790b1649dc9148891022604347e980c3263248f492191f503fe1c0c72640fd80e603cc1759241006255ac147947902d603f4783428f81e601cc46d9209248201341758f231e4e51e412d840f1e4905ae039803101e655ac92082eb1e0e02e47504073a45601ca07ec2eb01e658442348f231e4a143c13080c11e521254921962b112209fc2698fd329ee47d41ec81610b2e15d2039c0f3061a5844209834100a60a7423489a3249658ac03980fd079617b41478845105a450c0b54413ab720c361a082eb08260d04175844508320c3421a82eb01e611a42f59245247e224c44880011ad22204044841709a64f6407b81411d2d0c361a082eb086a11141a082eb01e611a42f59245247e224c44880011ad2220404492a9082e134c20c80f71d3e096c186444586820bac07991c1086b37ec05a8ea0868348ac1a043eba4be23521a0c34107d603ccb0882eb1e0e03ccb0882eb1e4603cc46a88931ad256e4b0882eb1e4a417412793d91e190fae1a080f32c220bac783834101e6584417588d5112635a42224341886a0bac1a08df501663a6a1a0c2eb01e60fac74a8f0705220d021f5c0f311aa224c6b482eb08d2193c228829108a63c9491f80012552022412783ea88a703cc46a88931ad20bac23491c1119600049548089049e0e64786445181e623544498d6908be0bac301846909163a8491f91c100023a749548089048e093c0998e9726d61df490086ac8897224c6b4908c886b0bac21a8ded01663a5221ac2eb11aa224c6b48435088b))) (q (q (ReplayFast.packedGroup 6 0x4b622f84550a2614449868676817b193c133867c80ff0dc4466405b80b602f403f8bd727e2406203fc0bd00fe09c433c85d90b561bbc09641cf802e3daa096c2cb019610cc64d81ce817b04b413380bc82d7172cb1040bd80fe016c0b580d10cf2176497b901907ae02f20b5c679019610cc0b585ab039e326c15b9018839f3d9400b8f7082d719e4a1988dd202605ac33c85d90e420c0c18281d882d71234065843306ee05ac0cb818d16be2c6a0b5cc9118ca1ed4650407f80fe04b6231827927d901fe133812d00b601fc7ff93fb0cf217442ec805f08ae518c065818b034206545eb9167264a109403e904d025605ac1c08b3708c905ae23482c5168e162423a412d81a201fc15d901880ff01fc3838709199e36b203fc26700fd041e3cf879906061ae439040ab8886578a03fc05b27f619e42e885d900fe041c02f812d0d8a4184055842504660dca096c71f1f3a16945f584af1e79041e068807f8cf217642e893fb00b601fc0e790610156041c0968ccf22d20dbc59885a517d504b67ae836f07ae462a03fc67905a640942ec871f0451016e13b93fb286604b402d823106320c5410e81d880b704b4acc82770cf217640b5845f26d6056ca8285dd236e4efc21781d707ea0fec068805b00fd075e13b8679085e16ac1dd8ccf03ae326c7cd8fb71f5256e4762416b82d6107415a9018883b05ac13b9599025a087427280d086d70dac97b416ba7b65664096821d01a219543cf841d199e3dac0b58f76883b09dcacc821d01a219e42ec8a7b0e41087613b86790b5656642ec83fb019610cc7f4879f043a4184114cccf06ed08763cf83fb043a333c64d8f8e843b0fec3cf8721066e0eec0c28197192211445a98f6e825b566413b93fb025a107422b805f086d076614d9018825b09dca1993fb046209dc33c85d9025a1bbc7ce85a5098104b609682770cf217642e893fb0e3e3e742d28beb1e7a034402f84bd0d8a51c4114412d84ee19e42ec85d127f60fec0658fe90f3e041ca6b871f086e494c6678c9b08c9041e0e7821d0d8a085c0ec81070259149e1ea879c859f193c16741b5853a06d21c5c26707150256301809480d7143c03540a3a4de028a25dc2e10975129e7fe84a68a3f117c45b40b18e1a02c20dcc4550371142e22d8c3e8647118419142b5856a15a2039c5d100e50e461c88c9889f711dc5b344f58b9a1cc2277c46d22250e4e0418bd086b70e4c1ad401faaee007a172c08305c913b60a388a680ff066c03f429fa8820a7c5c544e780b64c32111c8f109cd0866256821080b700fc11181cf00b60862274ce6b028e3d82273ce7b02723922272d2f7007e0dae08d90b686630fa41b5407f807e4a2403f833121c112ee3a084bb0da50dce2d28f9d06e5138e23581ea89bf099c8b044d98b0a3cd226ad3770a89133e23c88aa898f2f9454b44c1833613242604475997211d465d44c1997232ac27c8aca897b09dc257cc6d17c60a945d344ad8a2e2a92253c8dd09a20782252cf6d0b063dba24ccaef1ea10dde1bb8f76891b006ca1f44758f4a32f2238d0e51ea1114e229836b989630bc1b58c7c86bf2c54587835f160911967458fb524563ea21b9c46506e511a65968b45165e2d0a232cbb72b5232fc3d48c6e88af1c34a13437386e63d72229d56718860d7c62f41e78356099c0f342c5858a3d421c0cf5d08a60e047434453828e04ec77b42c59dda0b1473e41ff9cfa07fc73f412ba30204aa1c0c13f1ca50dbe2228bcd06de30cc1b38c4e86ef39e47c492871f010dce1bb8381187a0dcc638445188a216242c08f8088a311447bc438187020dec616437797862f9c1bb8bce88a3163c7c4444587c230a45e643b987720edc19890268873422c88b4435aaa2109220cceb1079a3ae220bc03312fd0bae1759298882701948c1440f84fe45aa0d2c1a500ed102640387fd22950fb61358f5087d73b1c9638e94879b0fa42c4884e8797044496a439d89a615821cdc46f24ee48648a6439987c252c21b1c24b181d0d0612a9074867f3b34ae9905a86673cd421d8f148657058c2b1432988de162447b921c861b095418643258b02141486c9298861b092c79542eb9126228c02a40dd8a0a0514298405b80b6037401642d78a3e48ba167c1ab04ce4fdc33c42c5827e392a098c45f04da472c00e8130852b00dc9aa41ef80a607ba147d0cd11e10a3608384e48503093c7a84257a2923dba105c8bf003a472a103c14d03b907fe2c18e8083df52ac8bc4187a53a3b72086c8a11e2103f646e90b6818716940d1409f84b6094c79540258baa479200bc469002e1ff404f40179e5a030c00b80fd1c320094705825b030e491470d4025821a014c00b8025249641c413f821b11e103f60f7810d01fa030c012845f1c3658449e38e1683df04340618362830f561400b410d8186377405c810c8227162470e410d8186043470c81131bfd04360618ddd004a0a540618e1b01fa005c0128dff021a385c2ea924511324064133830f211e09fc3588e0b1c3a04a61278186821b030c70d80fd248a224444082912372135c70a40fd802e00940d981ef01fa00c40ff8d7f1b0604347be82cf02523dfa0f7c1ef03fe02e475741ff802e54fc07ec0c301f907be061801708d2081c0f78f331ea6384c12781c883df005c0a181ff040e030c00b8dff1c26) (ReplayFast.packedGroup 6 0x7547c3846d1ef248dc4488fd3228202fc70a41dd80aa3cd40eac12b0f461954ac1801903ba0ad405f8bb504e6075474c8ea91bba0924164c203079907565da80bf02b211ac2c482870576124c44c8891211e3f4c8f891bf02c20b241f481d5055a378c1238438859302fc0ac8de504da10e215dd2e1228109ce02a8ea300aa1e8c09582b5017e05640ee878f0b12118c6ff82331d9a09b4139908b031a445a15ac1dd0f1e162409587a30caa560c00c8055056a0b2c150878f0b123abc1648ea88543118c13d82bb0bba32f45fa81a1054231fa165c78f0b121e8c14382bb050e1e3c23582cb03aa3d4c94c8891017e3f4c8a08e0a859716247898f0905934a64a04932a8577118c13d81570bba32f45fa8c1b0342410c63f9621054a2ec215ac0551d46015409581dd08d616243d18f33253222447e9886124e63b3405f8dff008e3f7413f8151026d077609587a30caa560c00c80551d6e3cec78d80bf0b12386c0238308826f118c136864f05b219f4a7b8739207504ae3d186552b06006402a812b026e077415a82bb1c7a39641438bb51eaa0b1644b8b6c857701543d186552b060064095813703ba0ad423682bb1d3a164460242bb88da1e8c1438f15218a3014405908f16da2ed459842b59e063a9472f8bb5061a4f82114c7af0f4e0e220eecf4b1e4a3a2476181b78b2206da09bc12b0f461954ac1801900aa1624235813703ba08a46028e3903770a1c2c4846b180a07542498e6711223f4c8f891bf037508a602a82291cb909ce65e904127e508a60ee8055025616247518039181e091c9f7830c83bb01543d186552b06006409581371df6395474c846b0b12124c4488fd31132235c4498d69050e2afc7d382470c824dac58c413788d6162478d81370b123cec73b81b780720d8a09bcea7180a390a095c7a30caa560c00c805503ae424c24988931ad204ac79a8e71218a3c52095d09300aa075c3d186552b0600640958493112221847e98899113e224c6b4878f026e06dc58c95dd1cde399c9958e5c836f075c3d186552b06006484986552b06549c0ec81bd02fe06dc61583291c7106f6135864f03ba4f3a0dbc17f1856391a09bc8a31df608a474c91f124e605845b58ec882573cec73b8eb71efe04dc78d4055818a04ac736812b00aa1e8c14e82e300320ad413981bd019639c473b878f0b12341471c845f053a0b8c3d18dd50466391c28a823104c247949fd85dd0eca32f4827818d036d06f67388e770f1e117c3d18e73058a1c4c668937109a23ff46228bb1037a331215ac12b0f460a7417180191ca904ae06587a3053a0b8c00c805508be0ad475682731ea23c4412a82bb1ede3dd43c78d7d1c22098432791e50bba19f42e685d30eca1b4c2c3823317d23b7429f818d01be04aa15dcf6f1eea1e3c3d182c504c22fd215ac05504e61e8c14e82e300320ad47588f551e2a095401c82c8856b0ad402a82730f460a7417180190196162484982cb0f1e0aec16b8ea920e6313216bc0390f1e162422f87a3181e091c12a85dd0c9e47947058d65197a19f42e685d3046606343b286d3036e3b52165d0931c363c6c7ad803506810ad602a87a3053a0b8c00c80cb05690b16b118799208256da15ac2b51c2a3ac47c1934b1e2909ce3d1877d284a056c13983fb286a588c8cb8cce856b11ac2c482b5056e1e3c16280390682382c754934b1ead0b16235858905773c2474c8df1006212446158c0f11320e141bc87d0856f386c75b8f1b26963e3215ac45f0f461df4a12942904e60fecb11951f0dd6333a149cc4d1fe6069a02ac0cb00a907760a681dc84674b1c10ec8b124e5077616b81dc80ab01547b68e6d1c2212947b78ead0466141404a80471ea202dc139821d0c9e3b749419235114d01563d1829d05c6006402a83e107f6075c84982930926224c44c88a3113e08a415a8e671cde39c43a8945e8187169465e40558f460a74171801903ae424c06182930926224c44c88911146227c4308229056a399c7378e710ea214143c780550f7213ac2b042b58926224c6b48039189a30ac154c1431ea50a4e7c38f5b1efe386c73b8f1b0ea2051c01a82a88187424c0eb849311223f4c0618dd51c7239c496393ab0902391a061c7a3053a0b8c00c81d72126124c4498d6911223f4c14988950ffa00e4615841b0186498470940c38f4609cc0999093008e565c04e827f02c20b4c0fd81c50212030a149cf1324c23952119cf6d1cda12947b787510a0a025427642299e123c5478981a71ca908767b681431cd907867c38eb71c364b1c77340198032118c8e6959902960e2a02dc99b098d006602d801903c200fc97b826720320f5cb10829b216e463c18286f9072e0bda10bc21715ee2f141b48bca842f085c1bf836d1849085e58783671609078600c80d0804b0534a89401980320784138802481fb1ce41cb8782812b00c4708401984e207848f2805b03c208743be845f04e2006480c838b01fa053c91d80db0526032c7c780951b5a085a04ac4370129087602d81e10efa09c482081ab2032479400c80fd043a0ffc15a91aa843b032c21b821c81fb40a407e421d98ca327c3d68ca283c3016c97b873920320784817903b056e44820f0d0190c9e06ac13882fd056e42dc00c81e083b336149308d0483af163c2c48f7880b7137c02d845f0179)) (q (ReplayFast.packedGroup 6 0xe160568eaa854308b42ef82a12b922eb405692be86db061c07a80bf02ee4a64448850508d60e4c70d839b1e350a866f882a11c2d061e0c380ad01e9061e0bb80f506da3ab47088f6d08f2020c282857f1eea190c8a0839310222324220945d149e3d440c68151030e25a2004c811001211021c0c20326a63dd21b6c0bf01e90b963f583d50fc103d61b680f502ee0b941bbc0171cd50b96235801712e63d8207ac2e506da05dc07a837686ff0d441da43779cde4a64448850508d602cc71c83931ced0dce4de89bb290503d607a836c85cb0ddc1b6817705ca0dcc72a8e391baa093410193531ced0b96235848500ca0dfc73c8e551cde375412682030b02141494c88991122423c43082b105560f8413f907f05ca05842b293090f162e9c3f4863504590dfe2358585180a30040188df086ef03441b6817706e639e47379299112a1ff4449906b112214146ea8e770c865174aad80031cce0ff413194951c8e513c4de8a13054a01d21b9c17706da11ac1b98e13006230321b9c08108d616042828c01001200c4a418e1a86630cc41c9436d82ee39b41b4d1491ed90d9e127905e86bf54d4466434b808e080c1a581cc868346bc449433b8fd245b41ef81a28007000c004927a866323cc2ae91f085fb0c1414d40f581ea05da17bc58518090bd610193ae85cb4b749f5907e85b3112c24940f588d603d20ccc14503310b5e3a28398859708348c395ac851b0a3464640ef828e4c4407742138b421dd410942c597c62d2c2ac8bf4854316f4957427b87621262114c111028a47aa105c20321a907fe9d8911882ef05dc79a41a791ae44ba0bbcf8504523dbc0bb80ad03fd05de11480d11ede069c00b8f6304523e0c03284851ce23e2470a825300624464105820d21ea3fe487f92a91042202c2be83e104fe00343a287f320fe104c8b587eb02c205dc770827b257615247bc404b8092012c1df900684f71214032870f0c22458c8dd4273a30e4462114c0bf1f0a3dbc7388253016657ec758420babfe44620d3cf351f0a3dbc0d380ad017e07fe7588e1503eb011cab48f86834f3dbc0ff81f5034e10ac7388eb103da3e1a0ffcf6f1ce202cc70a82530a9e3e1a0face7104a6385401894b51d6107b654481fb050e094c5ad85b50c72179ca4388d311b235a440b8abe83af0284248889903ae22420eec8030142075e84788d70791075640588d7211e200c6c38eb107923e1a0d3c0171ec505e6129854e82af094c321828708f62d6c5448fe711e623e48f8933f0d1607b497a804f079e459209bc04d2229046e8f8881705c9041e09e8af681871e3c2c387a3197a518c82080c281fb1bd407e40c3820e2faa05ad6230f321cf410840a99132224446b886109f5015e24280650f1e11ac2c48891026e4c2c430827f0bce41fc2b3842480ab015c7b78055018602a402b8515002e08c42428f628153015c02a80a9015a39c2054c0c308be015c02a81570152005c7aa824f07d21e8c8498ee11ec604ec1c58065090a05e40468f151016301415a88710f4e08a413f838705ce1ffc8b5834706bd02a67aa845f015211b408d81a7016a3b441c58f032a6235a44498494834f02e4702411ba85a224c08d8d69027644b20abcbb50187015c0618f6e826304fc28390ca823702e476840c380ae01540568e7100ae424c0eb92611ef102a605c8f4a80af069c06180a902ae0a74098878f00aa1e8c0a7947b293e037c1ec8b4100ae3d441f48c7f02360f442028c450676038c56a4057829e31643be80570d6e133437b86ed236a0e3466741a78186117c054815702621e8c0d38f51071607743cf916928c61e64820830303a907767a883e90f1e31fc0d085871979069e5da80c382ae04c406181a7015201543c781dd015a39f20eecf510b064cac48588a31c9e541a061c1a7026202a402a80ad0f4607fc3c780c283ab1ae417a833082f305e45a0819518fd069e054815702621e3c7b684a503aa3d4499581a71146242a0eac1311afa19543ae81d5037a04f476e41d581521e3c02a87a30c9e09ac0fa879f1682065c65e40c38c9e09ac0fa879f018505e63cf902502f241fa0abc13100aa02e4798413180aa1e8c098879f28c6410481280b302f241fc5618431193e32843d98c64826302a42c4878f00aa32f40ab80b30261055e2c48065090a4c2413f8497026f1214032858908ee1e3c44c88912616235c43085e71f4e109421f839c826310c4651412b802e3cba054cf7501520154095846b0b123d6c0568e77049e026a095c0a908d6162402a80ad0256301473b412b80aa16242358f1b04ee04ac9f78f7e825702b49308e768153015405c8f3a80ab04ac7b7812b00aa1e8c13981d50f1e07740548159176a3d441f4820b02b24094136813118fe422c0c5878881531e3c3d180a904fe22fc09b801d073d02a63d181571ea20fa413d9025015231fa13dcc1b28c6302a0abc7a32b3209ec0ab82a1017e4c4c2c18c1b1c4a3c7c82182032c422ec215acc4d1fea2db2139c1d503ba04ac3d186550eba39b47568019050e3c448628d7d0caa1d744058803211e3f4c5b691bf1ea206f476e41dd8256015479841d59eea04ae02a87a30caa560c00c812b03aa077405f8bb51eaa3e1c79a83e904e63a746f082490406225c1584273850e421c1628df683bb075475881dd0256) (q (ReplayFast.packedGroup 6 0x38e00a8f308143110c22684a880f700540bb807b1e6239746ff809f06bd0246385842280f702cc72e809f1e62019e75184d9006e303a014c19115d900560bb80f5002a3e4c014807b02ee03d400a8f93005202b475a80bf1c320564290832321563c641a58f9080533dcc235802900ce1dd42d083fd0fce39d40488e190062026c95440918eea16841fe87e70122026e123916921dd02460598ee51cea237c75a406784260ff40ad85a10eea4fcc22492b306e500a67b980291dca3d6473a813b15f2138a014cf73029e16847ac8e750b0a05045954015802a02b407a801502b211840148067206601ec70e8eb91e3a0934048407b8b421dd41fe87e708c212a40ac826922d24a52033c02901ea00540ac84610136019c03d802902ee03d42d080a101c6046c0e98e908237161416f40e383c23f4ca2640a18b4237746f380830a1a046c70d4067802a054401480f5002a056423080670137387475c8f5d04a202468558f1d04064d4c7ca406781ea005423085a127e61db43a2922d0a2a056406d958f00f600a40bb90ab036a026c05082fb050a1adc80a84cd096a12cc88b835722d20dfc0c4818b0fd21c7418d8067035e00b40488a9901c62f12142c2a1056e57249a941ddab922e62050c0171e1e4d04755409b99be37740508e1a80f703d400a802902ee3ddc0568e111d5a01ec7568e1101363b7496388130ffa011c81991451e2101ee7a8825102b2118403d409b88c214542548f5104a23844756815900f742ac1c08f10802b00540bb846b005203d403d809b1c3a0a1473c409b8eea16841fe87e70426056c8b490ef076a098c351407b802a05dc235802915f201ec70e81c91cf101ee03d801502ee03d42d0809b1cee391c0e9c50d010a046e2c28a4f2905026e07a807b002a05dc57c809b0266138a04dc5a105aa1614595407b813600540bb846b005203d40a7851502e250bc03d8e1d1cf23d74815803102822d04600855915ad01ee28a814f01b650bc0b8958f15f216841ac83570f420b1411a907f002e39ac03c817106b20d5c03d87a101fe121488384012212068a07fc1411e9d026e01480d0812b423c46b8fd302ad0056014817701ea3ddc7088e6d04a623344018081002a025476e850d0136098c07f409b9dba3d44736813b0a1a384412988cd10063f3c405857901023dd423b86432502217c009894f024606541b28a12812b1684068814f0a2a05c4a17947b013639b47a8814100f70d641ab87a116822b5c2ac8b2a802b16840688e111cda094c466880b106a200c04a80811e22080c03d8edd0a1a046c0ad877507fa1f9c7ba916908ee190c1da885f05ce00540e1411b9dba14347368253010209f407fcf7508ee190c4de885e80f7384478882030b4239b40a7817128f601ec04dc21329460d0c07f407b9ea209f40a092e505e62b6a014c0bf005101e69338d74805302cc03c807b02ee00a423580f50136161424988911fa6046c129826317c616840c68ee903a63ae204dc07900f600a40bb846b01ea161424988931ad2423473c8d0507fa098c1974079805201ec07a817701662be403c858508d6124c4488fd3112635a404d811b9c72391c8df82871ced026e16a808c80f3053c57c801708d6161404d8e791cd6168427f8b2b209a01e46578acb01c613cc61d86a5197101ee05980bf005203d40bb801708d601ec08d81831e3a39e47748eb91f2a431428683931005060e0ad846b0b4247243ba83fd04261bb43f39169076a3c1419b81a307be060c91c87250a2612a4221851d067639aa08dc07b051a11aca87811b1b4e3c7473c8eb91f2a43140ee926886770bdc787428d849a094c72a411b82b61dd41fe8373042501ee0da827d137a0a3403d8e471c7239dc2868163023501ee0da807a851b06d40a7836d15ee2d2c0c6818b03122f4c54c80e3178a4dc419d8da71d723d747ca837d014101ee2358585180a2f8c2d08f1c80530e540bb8f7701ea02fc2d08e6d04a60e241468029085613fc03d838c805302fc7368f5f00a600a4486438da15e2f62146c0bf1cda094c7bb85a11afa0a3427f807b1ea2056c1fe826307e22bda03dc0bf1cda0e2c76e814f02822cac58d807b209a2a042788b24851b06ac01f8f5f085e0a321c5d2e310064a4a1c4c0bf1cda35dc6bd8f11218a0e1e4058803211e235c7e981571ee901e602f814f0b4251ccac7803f031201ec03c819b222e529406c94b701be322c2d6912485b7053c88b81a321220b6a1bfcb2b164a15545a043738d460dfa1b6c161222e52941b9902b17ea157c1b6437382c2445c2d08be30aae0db68268be085eb089c575423f9016200c84788d71fa6055c7d740f582ee03d47be823f06da3ad47b98e1908d649dc4498d6905ea3c640568e752b622334772949515f10bd623582f524ed0db67b98f7d047e57f470c42df9136450211fd329030f45247be412780023f9a07ac0f5030e049c1d080bf1c26011c1d5412785be05dc0c380f5017e02b40d582650b02049c52789bd0342065c50990ab054a11248e98996824f4a64448889320d6049c75b945d289e247c75441278356099494c88911fa6010428287010c8208fc874827f18624adc0228047005a0b746f3812704a2051457b42df82ee14140c3858101ea4a64449906b06da02b474c824d1d6e0b7c1b982691d51) (ReplayFast.packedGroup 6 0x1f40d08baf054a31ea163c0bd02060bcc2c88d01051a02cc71c85231cee124c143886328b21b4444c41ed9d323adc2c8846d1809039608180bd15f203947338d01016639dc71c886329c103961708103002e03947a7842b01663d6c0f68ea881cb040c1708af9017a0fa4072803f058e0bd40ce819b0b2231b2163c0bd020642fc16340e58e9e1e8c13e80e50f0a2fca170c103017a0bcc7338e7307d21d3c17042f3820602f42258fb285c3164438987bd1f650b1e2c882d88447162424940e58e9e0fa43d1827d04462fcc5e980e5271e149c0d08a9a844709f45f98bd307460e440ca82168207040c79841cf82861d3489c8313101210fca694103817e3dcc0818394831f165c1914103820639b20c5c26302b61454a448351004a4acc1978651031e0c1a081c2531aee35ec1c3905c81cb165c28a814f02ea50f407284832aa503960a78175287a56cc28a85970646040c39c90a30ae502f605f818b017a0b840728e79039e120c12280b31d723cf47ca9291050e55a44499581000235a443b8f812186569c77440e581ca062c17080bd0256120c72e824503e33cec92288931ad2496c79940e5817a166c0c582e10446120c07282f3048a39ba072c0bd05c2062c32a95830446039424181f081cb017c24184570b3603920f8c0b303e248ac1228eae83e3166c94888931ad207c414395692b020004123808902660b1cae5877307fa0eec9b987ea83e300dc91580891efe04cc0f8434b848a3dea1a1c5cb20ad088e0c580171cd6062c17080b3002e3aac00b9291067e224c14395691ad2530cac0800101120584123824f02660b1c1118b6b1e9d0cfe00b8f6885c30b8479c82e1031602f472e8f3d01663a8c0958483006e166c19d94b5245649c404f8f3323924284109433b88de00dc478880d01110b860c580bd05c239d41d4803708de4aa42488af91126430c6b494111dc90b860c580b305c239e412995fb1d710b8605e818b05c202cc19d8e6f1c7211bc00b8e6b0906124444c889111ae3f4c73b88f323e21e2c29e433b83160cec8468d69112602cc9228eb68677094cafd42e1831602f419d8f930a421314264859b05c10cee0c580b3067639e41298eb9006e304a19dc0bd0b36062c179c52109921314170c58b19550a560ba94a2847f0fe41fa831a831702fc0c58f3081cb10ac28e80e5264907c628791bc8317062c73641d98fce1fac77a937308a5062e11f80bd031607649ec94ca83b3062c05e838308e1062e11f80bd03163ddc05993d908be1dc42cb93f327ea3d4476e803705e612e20c5cf77017a0a5411f81f11eda02cc2cd877319960ff43f587e72186120c3ca86550eba3b7492d81d904d6200c0b0867928663f3c3758573226a136c1a3904f031507c605987730b360ff43f387970f2a1fac665877305c207c416b42e1a6e60b5cabf803f04ee0b8433c84e7216d0b5e17990c51e210a5611f8f5101660a5416b8eac81cb137426d85f701c90b5e7ba824f011a200c4038fd310363f9c000800d1eda02cc26280f105ce0ba47888267203213fc0b5848c81cb17e41fb80e506c10a567a8824f05e60a52153c3e704020a9a11fcf311cda02f411f814107063d4211fc0b305ae3b047d682531b6e36ec11f808c85af0b5c7b9433391f20d9c40842d7872a02f416b838306650b5e7a8814104a6166c046880b0af2423c46b8f75050e4a0447982d705590cde2658b2086670ff4129859b011a202c2bc88d71eea4a04a5988f28647143c0ba95b327e6040ca5642f390060b6e7e982c59eea03d47af41e5850e093c408881520d6423c940837d0559076692d88031fa63f3c8a98ef323e23a4a05ec0bf017a397405e806703b2548473c8e771ce202cc06ec5851c72125c14388911fa646fc9508e4702c2079406e41bf8ee24fca06ec5851cde573c28281bf01ba04cc140d3e91ccd076673680bd8166019c0ec845f017a3cf42d0877127e60cfc79a41839cd24aa205ec28100ce076422f909303063e2419987710179060e84986552b06161494d8c05112622446b4801923ae060a00cc0191e39060e00b845f0caa560c2d08771237a332c9f9812d03063b2474c92e31e110a16237950283b30a040ec8f7921264c820ecc28100ce11ac2c281d9050a05fcab042858b0a11ac32a9583037a572cab042818166019c7bb8f31058a0a147568f751ede0a1c2d0845f0ee24fcc66586550eba3b745fb813302b60a0495242c5850a3dd47568f6f0b42117c3b893f31ee202f4143847b1e223b7412582a1840a058c902428586d23dba134c1f91f3d07861438ac0809f3f4c04082871fce47c4971933f00a2013c0b081690aa6156416d885f0d1e34dc32391650be9074e8498f8712e63dfa0dac1b51ea604ec76f41b5828e2b220c5c26b235a19e20bbc2e52af903d679888f91d59019e03380151e7101ee0958f3080cf05dc00a80671e6201ec26c80ad1bfe11ac75195bb091d038e0ac8b74813757f4751407b817e019e00a8e5d00ce05dc071846b00f6005479e80f50eea0ff42d087e71bfe1364018809b20e903d603380e302ee01ec00a846b250e380c0188585253641d444982591ad23c0489680f301a1019e0bb80e300f6005479e8e5d01ea0ff43ba80a10426472409580b302b6428428e93730776091c033411b84b254ca07ad1491e65))))) (q (q (q (ReplayFast.packedGroup 6 0x414029807d017a02fc07a811727ea424c0c686910856180c00b8b192a4e022c6b4889309262cc40e6804f03da3ae2027c57d017e549c04588071036200c7e9880b11ae423c7f38287009e0034156810907d23c74075c2e9028203aa027cfd31fce0a1c00882ad07d23e246d3804e822f02f403e80bf00a603d40c6842b00be00f435585a103aa056c05091c907fa1dd422b851d264a12c430c85f90fca133437d83b5069e45a408b856f0345075605f82cd008609f40ea8e9905863ada0eac7a30856017c05f803d2a4e022c60781d50a1e120c0be84570a3a4c9426e86190c3a17e418d83f7022e0d1417d86fb133507564018fd31016235c2bc846f039a0e4ca2c88f323e215740ea41cd8b0a3e1a0c6c0bd00fa02fc02980f50d5a1aa42d0877108be4fd49f9909301ba2c640c68e551c7239dc7238e731ce20a1c150418da12639a40c68e9905ee3ac20c6d09327c207ac784813b1d9103d600b8e6b1d563da47878d6f1ae635d48628287031a092caf2880b1eca423c34880f5055a2d347b541a9a4c64682029c07d017e02f47888d771af639b47568f750496063402986911eee06a4082807d017a02fc7888d771af639b47568f75031a092c02986911eee0a1c1638f5083533ab47ba82871afa3d7c07a920280a7117c756828708f61ab47b885a10ee208149f981cd240a3b74029929d27ea3d7a0c6c043012a4312082c42b0efa056c18785d30c2a534499290152a9903d69ec8489003d037622f85a102b60c3c25491c91916483a03ec0bf016603d405e807d1cde3abc06e81051ef61a449c9818d1f0104167578f7f050e005c7b095e51e2606dc7bc929b298656040b1824f020a3b7a06ecf7f1afe360c05e804301530254846407d81ea005c05e81a91c7239ac2378e77050e076c03e8691085639e42c792371126226444880a91146235c7e98e7123e2120c0b093250bce1a2c21f90db02660514140817e80fb02f407a81a91c72076c73b846f002e39ac3568e7301ba162c738859b0992573c643807d036e2e841028e5483b739dc143846f002e39ac73a86a90856076c7388483264a162c2f387c70925076e23792990a0a0e4c44841b780be120c22b803d0c9e406413384ff02d646543358218835348ac07a410784a6025404540fd849e08ea07ac0bf016639b40408f6d1af635dc05e80f50f461ab475680fd1eea11ec14393931e22092c9ea90c5056a080440588031ea2423c7e98fcf055a0b147f383e50856041c006801110623b740bf8fd110d6141ca7f834882e708748df410796d6081c0308173089a415c99240fd817a03d43d186aa81eb02f47bb8f6d01ea1a447b98f75016639b41298d7b1aee3ab489c80959016025440140f581663dc47368f6d1afa02f475680e51eea07e4af28f5f1e2206ac80c92f704ce193c27f803f02d6078c2ec85d10cd612ec108848304ad039635480bd81ea039405e80550906091405f80fd1cba03f40f88f3101fb03d407280bd00aa120c12280bf017a041c07280b3035200fc3d1901925ee06ac133939302d60f640ef84a706d603f466741a9824e06a41c782871caa39bc9ca889311322244451908f1fa62db48f88e6702c22dac17841a9816607b4134818d836e3c4a093ce7724563dfa083c0f501ca02f402a8483048a02fc07280bd00aa041c73680e50166457401f80bd01ea017c24184570f46049c0c691030856089c8cb863e831b09dc3d184a704ee1e8cabb901925ee06ac0b583d903c60dac66784ad0571049e7a8847107d2043612790f2820f02cc7568e6d1eea0a1c23d80f5017a039402a80b3021a120c21593250bf2179c28e84dd00be115c3d18127020e36c478f823f049643141358bd310162ef446b90570d1e0c0c1ee87ad2b863f7c5f841079eea0a1c07a80e5017a0154241805f08ae19543ae8f110b1a092c0c6826b037a065c0838edc821b39b47568287021a3dc207ac0f5025603d47984127850e3d44238824f03b621244238d691fa6049c04740f581ca02f402a80f5035202cc00b8eab002e02fc19f8e6b050e005c9ec8f4f058f0fa4152c24f251906a60598ead017a039402a80f527b23d441f480bf054a3dd47af828700a623e440a8813211e22141568247049e479489881a8854b02f4072805501ea4f647a880bf01663dd414381db05b6211a0edc3e916da0ab41278e5681eb02f407a80b3002e02fc0ed8e3b1d763af4134c58f08da49820edc0bd01ea005c05f8e6b002e3d84237936081eb02cc75680e503b602fc73680b31eea09a47af816f01e909a67cb939304d1076e05980bf05ae39b20c6c24b056a0fb45f141038a1a556a072c0bf01ca3ce40728103017a0a9472e818d03b616446aa803f1aa211bc00b84931e5e224c17a906b0322067479d8b2b2aae49844788f2b03163cca0c6c0bd0b221e8c79b871303b63974afd8247013e129c65c818d29120cea152c10301ca397477d95bf007252d40ed40e5820602f407282c7007e39d42c880171ece0b8411380b305ea3ad40ce819b1f222e9c6368287092e0a94ac042e18b221e8c7c587131f660b84ac28e7485c3091c25382e0858f039408180bd1cea3c6401c859106c60ea2072c103017a03941798591058e00fc189822706ee0bd40ce819b04c612ba189c5910f4639cc3898263094e2fc4170cc9f1972) (ReplayFast.packedGroup 6 0x11b49fa90191c2a030415f8bb4818300dc705923b028203040898c2a813b00e422f8ddd27ea193c70a808b04aa382c0aa83d31bce23c41948e1c8117117c60788df0afa16246f381bf1c3900866ea8ddd1c36022c70b8e1916ba37c4afd825b1c1600846f395b52821022e70d80b90916022c6ea8ddd1c323394afd825b1c16078c1038de681171a549fa82610c9e015428f8e1c804306ac12e933b029e062c1fd821b06a20c640104019818a02e403d8219044e0064045809d1d6e00c407493d901e903a675b803101d203d60e692d681d33adc04e846f01d1027675b846f1f220adc030928b0392224c13f825b1ad242e47ad81492259022e236801909160b8c03d8227043200c421b808b01363acc92292a91126091c6b4912d02660be475c85910e26027474c84a71926165c0d08eb118ce1e3c1bc8ca526263aa204ed24511321fcc018846d2552082412a8613063a3aa204dc03120a9022e236803101164aa492288931ad244b404d8e991a3e3ad412d8ea9031604d204dd245112635a489688911fa600c423692a9048e122c023931d03f6565c04e827f02c2026c1fd933126720b4a04dc46d2552091c12b91290ca2026c00d911705a9026e89393e7216d022e0d982c301150066171807b044e086400c8d9f1d6e026c7c8869508be005c7b480f5034e3e5204dc46f1b46180c01881f101363e1c0e681052535026e23780310b2e0f2c12d8f5b02b60fec86181d7013500661138219003207aa07ac48b27ea015200cc69508be122c07a81db00aa069c00c41db88da076a07ac69508da122c0ed80552bf203d20edd3d901d3143c00b93f5018203fc0748f6a81eb2ed407a81db1f11078e1fd81e283d7089c10c803103d6347c75a82c30476491474c825b11263aa46b4818b225a04d609a8e9083d7089c10c820103da15f40f541ed8c0608fc11081ed1b2e366c021837102224a2c89691d504fe05042c8942b21d507b623681ed04bd080602380310586080212fc46d006208ec922825b112222546b18d5f24d5095e78c9529047508fe23680311e3208ec99883fb2a51089e75795eb1efd086610c8e38843b147c73c4219abd639da103c34124890806088911b2a2a1fec0b08d6901ee44b20f8c875153e201a0f6c3fb266107ae08891d483c7097c197402180420ec2048c70d0121077e9d9809a834f1dc40d341dbaa6a31320ebc8070ffa200c7e98047177642120ead16926261dcc1db41bb8a9a553422b910a813723c4896407b80f637fc04d80ad00f648ac72e409b80f6026a0dbc3fd0ec60eda0d8c26b0352470a0d7c59b052906a62d78fc1075d04be37d83ba822f05341fd825f06a2045c1d886f5035100861a8814d25665224176844f08aa16bc9ff812f004210920d4c77f0ca606a20d3c64f2a1106763b586788273162c2984117829a50ea08ad5af112a222c3fe889320d622442c5881f098a044488d90d50a02556c30585250cb50416a62907481eb122c02a8f5c80f7031403d40ef82723a42072c1451d5103761d68e9081b30bbc36940bd85fe00ae22a802a81173ad478c934b1f15018e205806280fb4f44754407ba456375405c95fd1c7101869488eb6804f55dc135864f00c20d441218027035e06c414d93f1062a0c0c1ed8467295e111c3bc936f0cfd017e241824080a7426421f80ee809f1d5440588090af22294ab290f6807f02cc05f803f009e3cc4029805f002e3cbc05e8e5d020a07c202fc0bf009e3cac05e803f00a61a4479e8f311d4611bc72e85910926224c6b48c4d27263bea029c0bf00f602f401f805f0d560ff40278f391e76190c2158f311d4611bc72e81f10b421dd40508053264a3bec2f38619248e1f940d3880a80f702fc0278f391e623a8c2378e5d013e524202fc04f00f5014e05e81170d5500fe027803f017e397201fc0bd0d5a013c798803f01ca014c01e81f080a71dcc1fe8ea31df6037401c846f1e66162c9f08c2b048e04cc09e83b706a23b3201fc04f1e623a8c05e805300be00fc04580171e5e3ccc0db8ea308de25cc79a405f810e3bec58c93e080a7013c7988f39013e57ea027c0b300fa02fc0dd8017009e03d4113803f017a014c73582f5085604540ce805e80a702f403e804f01ea4e4c0dd8017044e00fc35585a100a63aac17a842b022a017e0c8805f0c2a427ca3990d280a716849c9804304a6005c113803f01b2098c84f80530b6a35bc4718f6881b34e4c0218227007e036412980171ade35cc7b48f4f050e025404681e5157d06ee07a80bf009e02f47568f751af635dc7368227007e4e4c0218253012a2d6c978808d0b6a000484f8fe703ca3d4206cc4ff05ea10ac08a819128e6017c30a80d881eb01f407a804e834711ac142405f80be4c94a6886a1224500f622f87710b4200f413b93d9260e12a487791690a261444a0587e50e0e4c320c6c24f04a63d6208bc26300a5022e0d5808a81eb06ac01f80bd011700f435686a908be193c13390192346474c2e5829b0bb2174418c8305221612a48d540538b4210ac0ad80a123920ff43ba851d264a12c487783bb0c3217dc37d90210fc9013e059807d017e02f402980f5031a013c72a8e391cee022c9fa86911ce206ec73c408b817e013c73b8e3900a6148c68080bd0d56010c16687a303ad013e05e807d017e014c07a818d022e)) (q (ReplayFast.packedGroup 6 0x3c4c78a8f1b0b020b7a037c03300be080c07d820321264c742488ea91d62039444982e90492160440c883300de0c2202fce99210e3c6a00ac019053a09b4019806908c6193c241805f27960a6422b85030a2e072c8278cf30cfe1b4c3bc81b9003a025c099801500fb01f407dceaf111e3dfa03ed31d1d6e3a4423681d080f702b4006401580320a741018ad31e263c6c8658f1c801b003473a801900fa3e2c21e8eb50062122c7c8813908da491421d88931e3235a40448015043e580c2d792b3266d0056021829d09160052006c07d001a006403d8e771ce603a61068033111d01ee00c8047087a55a47c6400d80fa04c471c84851a0a122c03e800d01d2121407d8e71003239cc106848b053a0524733822d16320f3473c85a1086e01ea006c01900fa03ec7388e73041a39dc2368065090a39bc92285811126226444a80571146208c419908f0ffa044c1358135027e006414e83111c8e39e41fe8e73041a01dc7388581045a395401a8ff1001e00340af9309053d057e1fe877304d60d7400c848b04fe0abc193815f02660754a3b82e7038e10dc2df8b9f26062e720afc505033e0dd4091413580320a74a23827f20324c241168b62822739dc23680191cce044c80c827f288e0abc1bd8379033d03ee00c8e73041a122c73b846d0aa24fd410f96031cde179c13f9245288e224c44c88951146423c46b87f30ffa0abc347868b0c1e184403b83c3087e19243d68793120622bc3ac84f901f504c6098848b212600c400c829d01a2057c09a81d282bf122c00c829d01a2121493380e90916006414e80d1090a05240c14135833a0c4411c803117660222098d3f500620064245829d01a2087cb0181f722ce09fc92980fd1f1a3dfc7fc824f1eb6496caf381b081fb491411d8893049e35a40448411055101f600c80fd00fa11bc73a933d10223f4c6b48891119a2be409a8131092504d673a803101230e0c044407dab0601f40af829d01320684135864f026a0c3c5da815508be1df428f86250c2a024421192a709a605d47c38ee7037e3e520bac2df0afa08520afd3f5026b421c093d5fd1efd01f6093807d1ce239dc0238fe71fa6224494c8e6f10261ff4327914d2b5639542c48267043901f6327803100fa04d47ad824f039a303a09ac04709163f9c16f88111ad22334123824f0a3e2cc203ec03100fa3d6c7c38f7f049e304203ec04701323f9c4088fd31ad22244466824f00fa3d4a093d3f5024e39bc73b858b05bd049e2378127203209fc9559082824f00c414e83e281fb03f409380191f2239d40188eb500860a742459245112635a409a80159f0a015c00a413581123ad409a8f7d28624cda09ad5a7080d049e00c81271d6e38e401892450476224c1258d691d3202249878134824f049c135801924ce121400f815f1cde39c473b8581092e225402b87fd1cf22eac2ea820b1ca9057e9338485003e049c00c8031212605d424888931ad202240af824b1e26569c210412780324fd40938e6f1cee4914449889510461ff486a82031caa04fe16892f6824f4fd4093803127ea12444498d69011204fc0afd30f02fd04fe00c80312552092c16040fd803203f409c4131853a122c0218f850b12005207ec13f0262560c00c815f1c7200c475480fd1d6d057e327829d24ce1214082823121262c64953815f0392399c7388e55059239e209fc13100324fd409c4131827e04c40cc41b587d24d920ccc019033a39dc71c8e671cde39c492280571126225473c88330ffa1a44089826722c21d140cc41138b02399c00c829d1632395401a82030226213c192837d05d506760188175049e3d4c9438f5482eb424c9544131ab0604c409fc01902732be44128f90826304c4093c46d024d04c624181310a3605d4264876f25d204e413392f70baa173c80c83590da60bbc09f83d90af613748788eaf245638e209fc691033904e632781312796006414e9527163203e49548893112a399c7378e55103220cc3fe8113045104c609c85d5059e1a4424888931ad204c40da912c826339dc7338e6f1c8e04c473c413980320a7458c8491112622546b488330ffa23347338e6f1c8e3954283813f006a044c09c41bf8a1a0caa0d3c2510eaa0696431945880d309b403441a184d601a201ec03d274903a610f826b061e007c5be916680d3193c0118069048647449d640db8c9e0524133844d280a57840a7947b01b6006c0744149a5ee406411883d7231904ae3278267020a468a089c019040606948a240f584fe511a074c26725ee40648c781e716fa0f5cb0440d982c213ba03dc5851725006600c8dff01b202b403d40d980323cecaf58ea2813706ac4ba826301b24d9a03dc0190256026c79d846d1cba01ec799848b01d23ce407a8113086e0724acd82470c9e40647e091a2822700646aa807b1e6604ac04d848501d23ce407a81058356099c97b8231003e06e41ab918c81eb006403d8f3301d23ce422f812b0136121479d846d1cba00c424593f501ea136421b90752b3616c41238e6903524eb207ace5d1aaa4fd400f84d9163241d2074c0191e76397403d8f330586153c9228efb013e224c6b4912d1aaa0b8c0c588f081370064751809b1cb90306013830c8043056c9f24019818a0064010809d802e383a010c01905c601ec70980b91baa008470d809d1be2) (q (ReplayFast.packedGroup 6 0x4b72007c48b000e19540058019053a1aa421b800e805b015c0334011803202b4008924511223f4c8a08eaf0032002c003924511223f4c8a081151d65004603c8eb6801f0a7411681dc801700f400595f1005a02b40078079000e3abc75b929b0a0a2244aad953c801f00640fa8eb0801702b401680190346017c01a820300d24c7400c8203006a001c1268d1d1a323adc2c2929b2a96213ca238309112622442dc85c1077e0a0c007800b00220124aad8833038608ac2848fda80d300647588b7b1f0d0036020826503560032030c20300d100b601e807508c257bc05680750a1e01842418461042219040ac90770e8a0064003805f049a00d4101865f263a15e469a8eb6801b00340164075815a01d403cc047003255a409340758032001c7578eb72c26224c835945d1d52430c06e405f80be0062030c06100fa0062030c0ad007b001c00c8017007a39ac0bc8f68807b006401e80611c72011cab48e7680c3001c00c803d02f244646b4889300c101a60fe8092807b00f473b80070032094c0349093039101a601e80070032580c12991191016423c13f82ad1ad2224c0e4849701f223443a287b50afa05ec2428f950b163dfc287921303260ecc9f984d504223bd47ad8237088900f60038019007a022c03c8075006601a203ac6551ce22be4a4a8e47010a143494d858529062254008934c80d301e400386550916006414e808b1ce2015c033803d0366180c2c280070032552c922889320d6516436f88950ffa22443218065090a025c034807504fe0044209948f1c8d025e00b8655053a122c0fe809329be09fc15193090ffe31ac9758c6281270d3497f40798116340c003864308da01942428019002e01e401e960304fe537c92285e711262264212906b11ae137426d868d0f16064c737945d1cce173c14b809a8117001c0bc8018807b005c01e8f690032001c146808b01263954b1b8e98812700d41019189263a38e2045c03d1e3600f473b8019000e564413f9603223235a44499093092100f60038019051a005c01e854f1cd500f60038019051a022c01e820326a6153c71c408b800e0064146808b0a9e3952045c019000e11b414682030116024c04b8e7080af11b402b8222812f0064101848508da001c92294471122225413f87fd082645140818e468127006407a96028117001c00c828d0a9d00f672a8e991a7e34ec01dc0952231001e00b80071c1e001c00b8f67002e001c7b4803b007a001c00c801701165814787408b806a080c00b888f070900ee00b80071ed200ec00c846d002e001c7358f650922072421e843b1126093c7558f0f1ad23d3c079912c8077006401e8017000e35d4735803b1e1e1754045830f01b5022e245801900a30a74068403d802e001c7b4803d00a2001c00c8017248a22447e991411d56001c00b8d750145014601e80070032005c7878b7b070900f600c8017000e3da47358f6108da00c401e8f0f00fa01447b18581185613a409e8f4f292a3b6a03ec01700df3da48438eaa80a3001c00c80171cd6005c7b4803101f900f600b8f69007711b412581c8800f001c70c806f000e00ec01e96051bba4fd470a80191be2014470b8205053a08b42458e1b050e193c13691a300fa0d740ae877d05ba0ee48df850d02c6035c1a3812480fb37c400c8e0b2362039a028c0191c360a1c237864f04da147c70e858902e6379c16e91c502a609241f4801b0f1205849a8403d807601bc00393f50916006414e8ddd1baa385432780511be2099c0d592f72032474c1eb829b060a01ec2ea80370116093c705803d07e501ee133864f08be0c3c33f877727f1014600c8dd50072092c045403b80de001c03d803b239a052c02880191bba386c7098e1503c2379a028d1cd029601041cf827908c6120c0498bd4807701bc003807b00fa00646ee8ce319be386c7098df11c2a020c1438581253230c44498899112220cc8478fd325423f9c16e816902ce003c000801100a2092415391df00d220bc17481450076191c10288a90782070203ec4631bba384c237864f279607446f3407b800e37549158e1280df02b400395831c32122c242926700320a746ea806f2456384c09592f9046101be00c8e1b08da37546f88c050b16384c9fa85851c2901a6a228496803b07247fc9093002b09fcb0140078032001c03d8eb5008e0d52006d1c501c1001e006958300320a74136807b000e01040d5901902d6172c1cf82fd2355001e00a8019053a122c136806908c6193c03793f52346001c0ae936b239e1ab40d480a1086a587a003c019053a122c136864f23465004231801d02a614548de86ad00aa03940038f94803b456c00e80e280df005400c95c904da193c019807d012e01bc0a8839f003a22fc121827f068e203c7578eb101de3a4494c8505024101f600c84630c9e4f2c03e4015802a47340a5842c802b006414e826d00d2118c327801501f605749b5877d061e0ee430a86250ba617341a98423016206ea07dd3f504da193c28f803301f5001e101848b2126001c9a9824916620aea003cea91d623ae4174824907d21e3c2c482b110922134419889d000e47e43dd40fb81ca080c07d888f1f0e3d6c7ca8249079903ee75482490831039674c8f151e363c7402385892b55005600c8033002a025c101806f02a201f400c40979d32) (ReplayFast.packedGroup 6 0x168c34b8773294d02f601880bc81a7044455740d1819e026a05fc115218602fa04ec11101122ce440188071fa61ff440d908300e203b4144828b064203547ec409b813600fc068409b800e00640228805007b032c089403582964b0c09c40299bfe337c67181071c31003e0189150800f010404d84590052001c0888159006a07c479c801d0c9e3cd47e693b91d9a589c79740078082026c0148169000e00dc6f884590b3e37fc0078e190d2600f4707847d29d500f612588f9102235a4626808f051e382a007d2f11016200c46b8fd308f623cc00791f10f16055c01e409b805205a403b8113022200d40174029819e05a4003804100ee026c22f8695022604441308bb5233a04e48d8825502820ba40148a908137044c0f880fc812f034c06b911701b9003669f8d3b1df6041c78c4007808205a404b80071e2e00340888035013a116404d864f003a3d249dc8fcd1e7e589c769409b822200d4023887b1e99003601c8cf119da026c703859f050e092c0838e35001a38349ec90cd1c6623c49528dea801b00e46788ced020e38d4143809b08b231344018fd30c9e00747eb8e331c42329c0069614817b5724447400782d2025c020803701a202f400380470222012c074911b2a2a1fec3fc8d691fa603846268f2b0b3e4f6486695d281c33bf423e801d04623c0c28a83ea800f01040b4809701a202f4003822d0b3e03840ad90cd11e237fc102824b04d62b6a070cb49061a3134405908f1bfe0a1cac640079bda0a1c2cf800727b243346fb88f11952378a003c59f08b237bc15283e107d237f43b88697000d02f623d80bd008e044488d8aaf0ff609fc6b48037119a02241238e5b02660ef205ec03708f602f45ae8e09050e081412592050556058442480f722ed02f66f68df919ba3364083409782ea05a40b58041017a033c23d809b0222051409c93d902aa025c7e680e0828b313440188071fa6206c88e80eb02c205ca05ec0cf02ea05a40b58041007211ec089804704123fc40888bc90ff62abc0b08d6904fe313409c93d9028a02f406e417582d6033c02080f916ba03f2075c03901d505ce06980d7222e03820b5c0cf00ed05a6065815c82bf363c0838f8a82bb033401f4159a69e3bea01ac035008e080c8cd415782c24d6a0a9c3170bfa4a3a0a8c5930935014e5bd8e128083014c016c0c701ea00b49a7804080a700640298e391baa033c9a78e5c8007000c13d414b800611c20a2c003253904fe0018faa8273000c7a841358006350a098c0031a8d04ae0018e80824f000c715412580063e92090c0031e8904560018e268227000c708410f800635da081c0031af503f60018f7281f7000c7b740f980063dc207ac0031d5903ce0018d7881df000c6be40e780063dd2072c0031c59038e0018f4081c3000c77840dd80063b7206dc0031d2503660018eca818b000c77740bf800637a2054c0031dd5028e0018ece813b000c7a1409b800638a204bc0031f45022e0018fa8810b000c70f407d800638ba03cc0031c0101de0018f1080eb000c77f406f800637ca034c0031e41017e0018ebe80af000c6ef4053819a000c107404b809a4eea024c4830a1e0842022c0031ed90106062802f80063cc2016c003017e384200ec50f08fe08c200cc0031cd9005e0018f7680233d7c001c0030916002e065803e800f4fcc0ec40038016027400580070032386c23680031c2a005c0088ddc802f002c0018e15015a37542c2800b1c3611b400382d90031000e0058e1b08da000c00c80070906005c2be801d1bba0a1c01680411baa094c5448b5b248e02349788abf03f616d46f8802f03ca427c705404180160064003846102b2126c3a28045048e09345ba80411be101160058ddd0032337c0d28006803b000c28784830016386c0038019015a3754b01825304fe05ec82f84ee802f120c0058e1b0006001c00c80171bba125c44c889111ae3f4c47991f10f1605842cb90a6802f002c70d846d000e006497e8893113241ac84788d7015a3754b018253180a4a0413f91e30dbe005a001c00b1c26162c0058e130006377423784931132224484788d71c363f4c237800b19be338c003801902ae069c1c98dd50a0e0b72001c00b1c2600740058e1508d6001c00c8e1b0c8602b40018c011ba900760058e13000e00640568dd504a6014c7058e1b015a002c6ea846d0706007201ecceb1bc233a4054402d80320a1c00388031ad23f4c1c991f10a06036200ec019021e001a00bc019002e001c12982ab290e181c1e24011a536226444888d7001f3f4c198400d8a2a37aa005c0070032005c005800d001e39ac7b28253041a072421e8ff921fe11ac755827f008a522c7b1400f8032001c0078253006244644038d690ffa224c008801d041a43d421e8ff92192491403b83271a3a3464025401d8032001c007801100163acc01895e880230064003800f04a6002c008801d1f190046045800f801a002c00c8e73001e105c71c400f801a002c00c829d000e195424586a91cee003c0168e70801f002c003848b2c06087c13f85e729bd003600c8017001a02b4037400d8916001c32a800b00320a74354801108c2003400795ef0016001c00c829d0caa08b4ae485df175a421c95f400f801a004400582b71d6e4a2c13f815906590036008800f00ca122c0058437001a)))) (q (q (ReplayFast.packedGroup 6 0x3dfa004c47d0012033c213805280bb001c2cf800100ba39dc7bf91491f0d01762cc80e680a7000479d8f9100763e32028d3b90021012e11e80a8807b1d342c688e8807700c488c820d081100e62628f7e804f11641d3941502a1003e0008e76801b52f4401400781ce000601c80990096021c003800d0a42000423d915d001e00c484188111ad2022404380992b96009c0bf400f801e012c8a4800c801f00e4012800f019a385201cc0010132012c0438007001a11ec80c827f019e00f40b79082804b00fc089400d801a05a404c8041010e001c000847b0072033c8ae80250076034c709403b8132021c00380010baa1a4c8ae859f00ba2fb401d8051233e20444098d69110a4ed407f8f4f049e56b2028ce0f0666382a01dcdff27723cba012c099000201040438007001e05a400680cf22ba11ec01d80250b3e0142012ce13004a3dea028c45b0c9e099c93692f7203206ac8e983d706860a6c039831706320c1408c807b0bb21c948859615260a2ada01dc0d31bfd00e60068169001e3854067934f1e6900360b480990082021c0898001000e457423d80d28003003406380008053206c01940018076003400780011cea38647c2804300a23ce404e9141102622149da8f6708fa109c0c380098b3e116425540018132001c01d847b0012180c028804b000200e404881b300fd0006025805100120264003803b001a003c23d8001007200c4014807100a6020c048c28704a621a2041c099000e355479e809b0b0e08cc76640719afe360c0838f3280a71a742d183fd296e116495880a10952084c882859d08aa187c31481ad221500a66c58d87020e3cd2000c04b00a200243018099000e06cc01d847b013e00044668869050e354c6a783708003027c23d8ce319be382c6ff8029012a0a1c000808d03ca3f72025c09900810026321803b001e012c028800900720274074400988f6020c7388dd51cba39cc282914100121cda025c09900760034007804100960144038859f0122014c35380c31c3a027479e405382b6003422c803b07fa1dd48e484a90a22014c2668247025d024601d80990082014404f805280e3384c04e8f3280a70f2c01c4051819e0032025c099008200ec006800f1c2a02743e9403b819a003604c802d001a0a7401f80fd0032040c087803b022500361718099000e003c07d802f003203bc0658113009604e41fd826f1f9a03740a6832f0019012e04c80190062011c07e810f0206003c07d800708f6096c1c588cd10d203744058803100e15e47e987fd2aae4eac12e801702ce100c8a4811102820114038814f0d822bc2007c099005a0264029800f00a2001c0b480bd01221a4c2ea80c10062223c0fd922700950306672804b8d26116c23f864f04ce49b4b1484a300950246029800f02d24d3c04840bd8132014c007828700a2001c0b4847b017a0304068914100621cdc4348811049e35a47ab95a721863b8a068c45b053a11fc04c8e1719ca33840fc864f25ee06ac80c82670482383cb0a84a32796474cae68343261a502c478835b15c6142c9c440c1817a014c007805108fe030401887370695030602880bd08fe05a41228e12817b014c00781690122027601887371b26057a048c29d007300dc014400f85c6014423f8099000e06cc0298169001e180c01c80cf1bfe0914799807f8062011c6a78d530a4211ecaea8143013900e60b48099000e014c02882e3001e180c0d980cf1aa6353c6ff8f3900620dc4048803880a305a403f809900a101fe171809900a6001c0b4800f01de044c017807f017a01140188603021e040c0d981430a6d02f613885d50d2a476c22f859723321d943b891b50cf6130c26d843080ff02640298169000e03f408980310c06043c08181b300fe0dc4048407f8226180c0878103036604e412d807e804f4c3c01340338066488205bcbc1096d026eac7818a80d7154402a404b89ea2ea2007c00f0096033c074404b900a044a007c09b019e37fc79b8f330a1e011c23f859908f6044402580d32236003c797827f0ff6058480c8d690ae63ce426d803902b601aa04dc02f022603e402285970a1e00c402380ef08f6044402580d32236003c008827f0ff605842418d690ae644a426d865125da0c1a029c05301364d3c6ea409b853a0572029ce5d019e006201cc09f119900960188736801b4acc1a8811708aa194401281b6800f026c00380d102aa02f40a280e100a60a1c23d80cd001a00e412590c510d2200c0148e1519ca33847e9950d0d2623e46f38e0f037a2fb470585a305263872006c47b1be23c546a08d3d008e00c443480b7001a39a40608ec880a7033402940e19caa03340a540c18d2606f205ec0bd01ee397479b8efb1e663cd42bf811b01c23cbc21484d3099e54cc0608ecc81c315fc23d84d701c24cca08dcf351df6046c79c415581a2026c003859902ae05640668155050e11ec029816b0072092c8628869100600a47e98bed11f2383a0b5cdf102de4502029c0531e25056604d80d1000e033472e8dff1df63cccaea811124b62ce440382e910363cac02c90c31d99055e04d8145017b03340aa80bd04960a1c23d95e510d2385a05ec0bd1be1055672a814b96f637520a2c0d10136001c06680f79cba3ccc074c8051bfd03862828883110e35a445695df0ac23cac3c5878f1e7a) (ReplayFast.packedGroup 6 0x15e41298043001e00f403f802300a615fc6484023a232201c40d80230106050c0274023835e0164046401f88b2004e2628042801f324427b8aba800b006400980fb000a00bc0058113006201bc007880b25e24d5c07e813906220a4406e95a70089003e002802f0046003c00980fb00de423c094813921860374015825301fa0a4400f402b802603ec002802f001e008c073908f025204e486180dd0af21e8c00581130556080c03b826311e200ac07e86ab29b62bdc0ad804480570014017800b0226083407c820300ee01bc00980fb090e03bc082801f803e141c0224023800a00bc00581130062005c0158023027100ae00b91c90029008e9ab880b11ae423c2bc8005005e093c073800f002603ec005811300de008c06e813b002a0a440c980fd0f16478c321802b223e3fe415586890dbe11cc0304023802603ec2cd8141002a039c00980fb000a00bc0378291029e03f42a487450055003e00780e68043056c60b400f800a00bc00581130072446440585791006004c07d806f04fe580c008803101022c4c94085030e8a003c01080452002141c09c90c301b9008600980fb00de16542a485450892522c0c9815b029e008c7e3400f800a00bc005811300724464405857904a6190c13f801301f6005caab87f1027201140078077262a1124010400f800a00bc0058113002603ec037827f2c06003a01cc01301f601bc03480fc80271544002802f0016044c037807101fa446440588030af2235c44093b500221214032801501ce190c9408067209a023c01d816101ba41fc009827f027200e48e4801680cf11dc2a88425083e179c97586870f1e019a047c005005e01c407e80150aa2094c826808f007751ec03740139f9e1434a4780130075023e89580dc80e3024c06e8015000a00bc03783110272093c005811300620504047880b211e053c03840938a1a007e00a80e7000a00bc005811300de007c07c811d041a00442428065012647243568bb481270014017800b022600c40378139049e12e4405908f00e2103c155401f800a024c017800b022600c4077801f027212e440188071f9e206c06b9133068e4bdc03b811101d501c6002802f0272002c089806f2c3e01c400b81b500ed007e0ad877d2a9a007a049c0ef01e604cc09e813b008a04e422f877d23920c3c5da854d254e1ab2034c06905220112002c0b900dd000600080048123000468e408d80023a42044c00101b5021e0008e98810b000471c405f8002017a041c0011d5101fe0008eb880f7000475b40798002377203ac0011d6501ce0008d1880af000402b4071a032029c0a4406f800203d2034c521002901760008b131d5500ae129802a80a70004758404b80023aaa024c0011d69011e0008ea2802b000400a404380023aba01fc211098615c428c873b042100e63218fa6805702347e59280802b03d4002c0b9008a00d401c8005007e0054093807901ca094ca99811502f602fc1299139100e206c4018fcf1016423ca9986430286238401b9095098a020428380d7177e454c58980ed01e20f1c042810b20fe05b413f882b05560ab442b8872802b010c00a80750242096426281432a6644e40718807103601640199517014500560188015027e01a488c8203022213140a191d8802b00540b88047009209fc01580c88093094c88c880b0af2478c403881b11ae423c321803121361d343a4875322fa3fe4156933f055607f41018093026a04c43449469098a050c01983c30f26035489b4047a292430c0924015a2fa012c11e80d9040645247fd8015018900e601a800500720094021d495006208bc06e4039805e00141ae803f006e00e4037824b098a050c89c95331006201c4048fcf1036229405f850701ae2efc8a9853501da0f1cb03810b16e205b201cc037045e0c4406e4005800a00e4022403b8276048c08f836502c244f40864039806a039c0178139028e00fc0c68039024e190c3aa937480732334405857928ba03f2002c005015a00640228139004a13240178267028e093c08884c5152a06445794005800a00d60568018801f464c008400580ee021c09c8035100e206c0228025022213140024009827208941288074800f094c0e74001801e00e4402800f000e000401c803b00863dfc78d8f3b040600247b4910d0ff22204a5e93b51f0d002600780430002001c7bf859f1e36002423e8bed063e3e3477387870ff23f4c00e92c71f0d010e01d8039001200047bf915d1e76001c2cf800f00620024000800d1eb6093c0a082cb011e3e344018bed1fa63f5c7b4403b819e001a01cc0070002031c73b400f800201c470d400d8b3e1df413b958902b6525ca6686b703e500260008009018e039a004c00f00e2000400480531c3500260078001000e01c47c88e1b006200247b480cf1e764bc44018881297a243c7c34009801e01c40008009000e386c0188f9108b21d140678f3b04a64bc4977909b100619047e996270092447477381631f0d002602e80070012003c00680cf0086000479d82531efe00e40e78f950d3a3e3401d80cd1c35003600080cd1c36011c22c93f303bd0026003805d000200240078f911ed200347bf807122fa386a038c0cd000d0036000845927e63b9c00080cf019a07bc79d8e1b1f0e003488c4009800e0004066800f1c3600240008053900a)) (q (ReplayFast.packedGroup 6 0x7400380b5209a001400b80e701f600a4808878f0b0e23c456881971509002600080030046004c00f8021007a0014017802d22c6002401b401f804203e2001c0030049004e0108018801b2ed4006802100610036010800d0aa2168401f400d803e004c0068021006a18a430f9423214200ac5668024806b008c0028025214200b40284013804201ac2a88012805f039c01280350021004e011801f08be004c01780390d7217640bb95470e362af201cc45f007200ecb0b817680771b2428995928073332c22f87eb0fce1c941808303025a1e84a5c8544805f505ca0081770dd61c94181833d22e1004e0098138803f00843b88040802700e4095802f011604ac0a0803a801b00840068001007d00362d0877108be0b943f0801f001a004a00fc77108be007c22680ab02ee151437b94b88083003401fc055002d00f6036843680770b2c0134037803a054a01ac11d004d00ae00d801d0849009e01080268017002c015800101fa009c07d81ff003100c600080fa801f003c0334025801e0092017c00f10ed001e0578006805b4b740034029a8f6001a013c00f005d008605d8006803f121c003401d890a001a00dc065000d004e3d0873b07dd003e05c8006801b0a44003c001000e010c003801300a615fc282801f24fa0212003c007019e01ba003c00100de014c2cf800f0092001c5f6804b019a4ee4015400780de0334007804900de167c015801f010a0074023801b000e093c00680828037006cad6401d91e205048668082803701d486b8046801f0004029801f010a00dc037859f008e01cc048845904a601ec321800f00ea006c015911921ea426c40587450af24fcc8f1808d0b7616dca0e83390e5a018c2a3401b819a01ba007c04700de033403d864304a600dc040806f0b3e01cc04884590056446484d880b10061d142bc93f323c6023436f850d2256507419c805d02ca1cb4206840b08fa109c35a859d10de01fc15e834880131b3435d84cc800f011c1258086800300240008003819a00aa000c001003a000c00380090b32007c042811124b645f4403804b0ffa2fb48808074800f006c0008047000e00ec000800f010a000c0a18001001e0214129800900ea0b2c01040078002003c04280070091003e0638008800f000c30180090002094c262800700fe033400780290055003e004869d0b320004007960c8043033403c401b819e0022001c0010036021400180010036031c042401b803600760008009019e011a00dc01b00560334004401b804e008400d801d001211641d9818d08fe000403a859d005301d421381370095009e010801b003a002422c83b3041a09cc0c68f5902820b2a010c01b0a1e00740009217237a4f6425f8133029e00840058057011204e401884b901ae00a2010c01b003a143c8de877108be485c2cd847f0d2e06142b99551282d0076004801b004200b400e80210b32116423f850f007e0004013815b006a01fa00ec01d007700040244035857a020a016c00100810086000807a803700040214009800201ba001c02d00bd000605d80030a420002001c03500361c243c58009000602cc0bd84870042105403280b920fe060413f879b0d921ae4363801504ea005c073802f01fa00ac3218253223200c484d8ff910161d2c2bc908f11ae478c15580610d11008601080b9005d008605981130076011412580030b2e005c008804d004100ee02280770b2e143c018801b0f16000c14880170022039c07e84730c86094c88c909b10161d143a788d70272528488f401b83260052004c00306161b2c3cd81930075000e05d80f3003605ec2cd9481090e02ec01e80150a1e02b40be80b9009e091413e800900064dc402c8a8f00b501660808335220d000e02c801b0176121c0bd8015015a02e40278245001209f409c850f02fa166c853948100063bd4a3d814f01be02dc3b682b30a820012001c0030029016600d80bb090e05ec00a80ad0172013c122800904fa04e4287817d0b36429c01e948108021f243e683a5220e13740808195031e016c77a91b3042d000e001836f032202942a1805a809f05ec05d8015007a006c0ad877507fa47249be8f0527fa0eec1da823520fd00260048656803702ec243801b048a005200dc03d003602e405684d3016600ac07e80e7005e006400894212231006e02784bf016605ec05c80ad002a016400d9117052200ac07e802f0032446404b88f1005300a440340598b3605ec243803d0172005485387950a1e05f483f827f09ba02b402784b1290202cc9ae80590da602c437d8245005603f4017801904a63fe40f480f880b300f402786bb2029013e0568004807b05ec2cd9213007702ec00a4021919a202c403908f0ffa080c9b281c507c20fa40848021027100e6005807c8057044c05d8078804702b400fc02d00f5003e22e808508b2010c22d80490942127c2238443001e008c02980cf019a06240cd8191008e01e42b99119101615e400f858d00fe01ec94087450a560cdc3f5401f88b60124067804708ba021406680792232202445288071116202c2bc8443088e008c029849f001e06242b984d304a6066c08484590086128400f84fd007a1c3c03f87eb17de01ea011c45d08b2010c8a48084801f1174042845908b60124250849d093e033c066804700f2446440488a51016) (q (ReplayFast.packedGroup 2 0x24af880210002001c07e80fb0006009c00c80050016446425f80111016201c46b881b001a41342708029012e23c4019400d803a006c07e80e70c86003a004c0230006009c010807723120062003c00900060004003800d0d2600440068693277203ea003c003001a002434981110d220004011801308be) (ReplayFast.packedGroup 0 0x401080148003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34630 : (runProg 6 (evenMask 217) (s34630,get4 s34630 0) p34630).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1075 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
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
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3914 := (m.poolC true [21] [4, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [4, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [47] [4, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4279 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [19, 61] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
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
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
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
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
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
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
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
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [24, 58] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 51] [58] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6291 := (m.poolC false [12, 63] [58] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 54] [58] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [24] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [58] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h8 h10 h34 h36 h38 h44 h56 h72 h74 h80 h85 h98 h108 h119
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s34630 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3359,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1000,Z4504,Z1000,Z1000⟩,⟨(R u80 Z1651 80),Z5521,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R Z2646 u119 119),Z6821,(R Z2646 u119 119),(R Z2646 u119 119)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3642,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1154,(R Z4917 u56 56),Z1154,Z1154⟩,⟨(R u101 Z1988 101),Z5750,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨Z2805,Z7015,Z2805,Z2805⟩⟩,⟨⟨(R u91 Z548 91),Z3881,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1378 91),Z5120,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u44 (R Z2249 u36 36) 44),(R (R Z6061 u34 34) u98 98),(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7506,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z770,Z4268,Z770,Z770⟩,⟨Z1518,Z5352,Z1518,Z1518⟩,⟨Z2437,(R (R Z6546 u34 34) u98 98),Z2437,Z2437⟩,⟨Z3206,(R (R Z7758 u34 34) u98 98),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3441,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1028,(R Z4564 u36 36),Z1028,Z1028⟩,⟨Z1814,Z5589,Z1814,Z1814⟩,⟨Z2683,Z6852,Z2683,Z2683⟩⟩,⟨⟨(R Z324 u8 8),Z3732,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1203,(R Z4981 u36 36),Z1203,Z1203⟩,⟨(R u72 Z2053 72),(R (R Z5784 u36 36) u56 56),(R u72 Z2053 72),(R u72 Z2053 72)⟩,⟨Z2904,(R Z7093 u119 119),Z2904,Z2904⟩⟩,⟨⟨Z642,Z4076,Z642,Z642⟩,⟨(R u27 Z1396 27),(R Z5161 u56 56),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2329,Z6138,Z2329,Z2329⟩,⟨Z3100,(R Z7544 u119 119),Z3100,Z3100⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4305,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨Z1538,Z5383,Z1538,Z1538⟩,⟨(R u80 Z2477 80),(R (R (R Z6562 u34 34) u98 98) u119 119),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨(R Z3263 u119 119),Z7807,(R Z3263 u119 119),(R Z3263 u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3539,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z4628,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R (R u37 Z1888 37) u38 38),Z5644,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2700,Z6898,Z2700,Z2700⟩⟩,⟨⟨(R u72 Z391 72),Z3789,(R u72 Z391 72),(R u72 Z391 72)⟩,⟨(R u72 Z1239 72),Z5022,(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R u44 (R u10 Z2121 10) 44),Z5851,(R u44 (R u10 Z2121 10) 44),(R u44 (R u10 Z2121 10) 44)⟩,⟨(R u121 Z2936 121),Z7151,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u10 Z688 10),Z4148,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R u91 Z1429 91),(R Z5189 u56 56),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2372,(R (R Z6364 u34 34) u98 98),Z2372,Z2372⟩,⟨(R u121 Z3150 121),Z7662,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z901,Z4360,Z901,Z901⟩,⟨(R u27 Z1559 27),Z5432,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2559,(R Z6682 u119 119),Z2559,Z2559⟩,Z3292⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3575,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u85 Z1125 85),Z4692,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u101 Z1940 101),(R Z5708 u36 36),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R (R Z2779 u38 38) u56 56),Z6978,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨(R Z455 u74 74),Z3841,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5077,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2219 u108 108),(R (R Z5990 u34 34) u98 98),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 Z2952 57),(R (R Z7357 u34 34) u98 98),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z724,Z4220,Z724,Z724⟩,⟨Z1502,(R Z5317 u36 36),Z1502,Z1502⟩,⟨Z2403,(R (R Z6494 u34 34) u98 98),Z2403,Z2403⟩,⟨Z3187,(R (R Z7735 u34 34) u98 98),Z3187,Z3187⟩⟩,⟨⟨Z931,Z4436,Z931,Z931⟩,⟨Z1606,(R Z5484 u56 56),Z1606,Z1606⟩,⟨(R Z2591 u98 98),Z6743,(R Z2591 u98 98),(R Z2591 u98 98)⟩,Z3311⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3376,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1005,Z4520,Z1005,Z1005⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5537,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2656,Z6826,Z2656,Z2656⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3651,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1167,Z4934,Z1167,Z1167⟩,⟨(R Z2009 u119 119),(R (R Z5757 u36 36) u56 56),(R Z2009 u119 119),(R Z2009 u119 119)⟩,⟨(R Z2828 u56 56),(R Z7029 u119 119),(R Z2828 u56 56),(R Z2828 u56 56)⟩⟩,⟨⟨Z565,Z3886,Z565,Z565⟩,⟨(R u91 Z1382 91),Z5127,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u37 Z2287 37),Z6086,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7512 u34 34) u98 98),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u80 (R u72 Z808 72) 80),(R Z4276 u36 36),(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,⟨Z1526,Z5362,Z1526,Z1526⟩,⟨Z2443,(R (R Z6550 u34 34) u98 98),Z2443,Z2443⟩,⟨Z3210,(R (R Z7762 u34 34) u98 98),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3456,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1036,(R Z4580 u36 36),Z1036,Z1036⟩,⟨Z1851,Z5596,Z1851,Z1851⟩,⟨Z2687,Z6859,Z2687,Z2687⟩⟩,⟨⟨(R Z352 u69 69),Z3750,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R Z1223 u56 56),Z4993,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u72 Z2057 72),Z5793,(R u72 Z2057 72),(R u72 Z2057 72)⟩,⟨(R Z2908 u119 119),(R (R Z7118 u34 34) u98 98),(R Z2908 u119 119),(R Z2908 u119 119)⟩⟩,⟨⟨(R Z665 u69 69),Z4092,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u27 Z1401 27),Z5173,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2342,Z6166,Z2342,Z2342⟩,⟨Z3105,(R Z7566 u119 119),Z3105,Z3105⟩⟩,⟨⟨(R u65 Z859 65),Z4316,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1543,Z5400,Z1543,Z1543⟩,⟨(R u57 Z2503 57),(R (R Z6566 u34 34) u98 98),(R u57 Z2503 57),(R u57 Z2503 57)⟩,⟨Z3268,Z7814,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3546,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1106,Z4644,Z1106,Z1106⟩,⟨(R u101 Z1892 101),Z5656,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u37 Z2714 37),Z6923,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u72 Z395 72),Z3810,(R u72 Z395 72),(R u72 Z395 72)⟩,⟨(R u72 Z1243 72),Z5037,(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨(R (R (R Z2165 u74 74) u98 98) u108 108),Z5861,(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R (R Z2165 u74 74) u98 98) u108 108)⟩,⟨(R u121 Z2940 121),(R (R Z7310 u34 34) u98 98),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z695 u16 16),Z4164,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R Z1469 u21 21),Z5206,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2378,Z6378,Z2378,Z2378⟩,⟨Z3166,Z7678,Z3166,Z3166⟩⟩,⟨⟨Z908,Z4380,Z908,Z908⟩,⟨(R u27 Z1566 27),Z5443,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2565 u34 34),(R Z6702 u119 119),(R Z2565 u34 34),(R Z2565 u34 34)⟩,Z3297⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3591,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u85 Z1129 85),Z4708,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u37 Z1959 37),Z5732,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2790,Z6986,Z2790,Z2790⟩⟩,⟨⟨(R u10 Z478 10),Z3860,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u10 Z1324 10),Z5085,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R u44 Z2224 44),Z6009,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z2973 121),(R (R Z7361 u34 34) u98 98),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z744,(R Z4239 u56 56),Z744,Z744⟩,⟨Z1506,Z5333,Z1506,Z1506⟩,⟨Z2414,Z6512,Z2414,Z2414⟩,⟨Z3194,(R (R (R Z7739 u34 34) u98 98) u119 119),Z3194,Z3194⟩⟩,⟨⟨Z935,Z4452,Z935,Z935⟩,⟨Z1621,Z5493,Z1621,Z1621⟩,⟨Z2597,Z6771,Z2597,Z2597⟩,Z3315⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3384,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1011,Z4536,Z1011,Z1011⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5546 u36 36),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R (R Z2672 u36 36) u56 56),(R (R Z6840 u34 34) u98 98),(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩⟩,⟨⟨(R u72 Z285 72),Z3689,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R Z1174 u21 21),Z4953,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R Z5770 u36 36) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2896,(R (R Z7058 u34 34) u98 98),Z2896,Z2896⟩⟩,⟨⟨(R u44 (R u10 Z580 10) 44),Z3914,(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨(R u91 Z1387 91),Z5135,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2307 101),(R Z6095 u119 119),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u44 Z3066 44),(R (R Z7523 u34 34) u98 98),(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R u80 (R u72 Z814 72) 80),Z4288,(R u80 (R u72 Z814 72) 80),(R u80 (R u72 Z814 72) 80)⟩,⟨Z1530,Z5372,Z1530,Z1530⟩,⟨(R u44 Z2452 44),(R (R Z6554 u34 34) u98 98),(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3233,(R (R (R Z7766 u34 34) u98 98) u119 119),Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3483,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1040,Z4596,Z1040,Z1040⟩,⟨(R (R Z1866 u98 98) u108 108),Z5605,(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,⟨Z2691,(R Z6872 u119 119),Z2691,Z2691⟩⟩,⟨⟨(R u72 Z383 72),Z3757,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R (R Z1227 u8 8) u56 56),Z5000,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u121 Z2093 121),Z5820,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2916 57),(R (R Z7132 u34 34) u98 98),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z670 u69 69),(R Z4108 u56 56),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1421 91),Z5177,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2351 u38 38),(R (R Z6256 u34 34) u98 98),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u57 Z3118 57),(R (R Z7644 u34 34) u98 98),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z4332 u36 36),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1547,(R Z5414 u56 56),Z1547,Z1547⟩,⟨(R u121 Z2529 121),Z6606,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3276,Z7833,Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3551,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1110,(R Z4660 u56 56),Z1110,Z1110⟩,⟨(R u101 Z1898 101),Z5662,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u101 (R u85 Z2745 85) 101),Z6929,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R u72 Z402 72),Z3818,(R u72 Z402 72),(R u72 Z402 72)⟩,⟨(R u72 Z1247 72),Z5041,(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R (R (R Z2169 u74 74) u98 98) u108 108),(R Z5870 u56 56),(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R (R Z2169 u74 74) u98 98) u108 108)⟩,⟨(R u121 Z2944 121),Z7338,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z705,(R Z4176 u56 56),Z705,Z705⟩,⟨(R u85 Z1481 85),Z5244,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2382,(R (R Z6454 u34 34) u98 98),Z2382,Z2382⟩,⟨Z3174,(R (R Z7689 u34 34) u98 98),Z3174,Z3174⟩⟩,⟨⟨Z920,Z4404,Z920,Z920⟩,⟨(R u91 Z1580 91),Z5458,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2574,Z6713,Z2574,Z2574⟩,Z3302⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3603,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1134,Z4724,Z1134,Z1134⟩,⟨(R u37 Z1969 37),Z5736,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2795,(R (R Z6996 u34 34) u98 98),Z2795,Z2795⟩⟩,⟨⟨(R u10 Z484 10),Z3866,(R u10 Z484 10),(R u10 Z484 10)⟩,⟨Z1351,Z5091,Z1351,Z1351⟩,⟨(R u44 Z2230 44),Z6015,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2977 121),Z7373,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u80 Z752 80),Z4252,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1510,Z5340,Z1510,Z1510⟩,⟨Z2429,(R (R Z6534 u34 34) u98 98),Z2429,Z2429⟩,⟨Z3198,(R (R Z7744 u34 34) u98 98),Z3198,Z3198⟩⟩,⟨⟨(R u91 Z967 91),Z4468,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1631 u16 16),(R Z5503 u56 56),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨Z2613,(R (R Z6796 u34 34) u98 98),Z2613,Z2613⟩,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3413,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1018,Z4548,Z1018,Z1018⟩,⟨(R Z1787 u36 36),Z5579,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2678,(R (R Z6845 u34 34) u98 98),Z2678,Z2678⟩⟩,⟨⟨Z300,Z3694,Z300,Z300⟩,⟨(R u85 Z1188 85),(R Z4962 u56 56),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u72 Z2044 72),(R Z5776 u36 36),(R u72 Z2044 72),(R u72 Z2044 72)⟩,⟨Z2900,(R (R Z7085 u34 34) u98 98),Z2900,Z2900⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z4060,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R u91 Z1391 91),(R Z5150 u36 36),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u101 Z2316 101),(R (R Z6129 u34 34) u98 98),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3089,(R (R Z7528 u34 34) u98 98),Z3089,Z3089⟩⟩,⟨⟨(R u80 Z819 80),(R Z4300 u56 56),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1534,(R (R Z5378 u36 36) u56 56),Z1534,Z1534⟩,⟨(R u80 Z2470 80),(R (R Z6558 u34 34) u98 98),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R Z3258 u119 119),Z7783,(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3509,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u85 Z1075 85),Z4612,(R u85 Z1075 85),(R u85 Z1075 85)⟩,⟨(R u37 Z1879 37),(R Z5610 u36 36),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2696,(R (R Z6891 u34 34) u98 98),Z2696,Z2696⟩⟩,⟨⟨(R u80 (R u72 Z387 72) 80),Z3780,(R u80 (R u72 Z387 72) 80),(R u80 (R u72 Z387 72) 80)⟩,⟨Z1234,(R Z5014 u36 36),Z1234,Z1234⟩,⟨(R u121 Z2106 121),(R Z5847 u56 56),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2931 121),(R (R Z7136 u34 34) u98 98),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u10 Z678 10),Z4128,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u91 Z1425 91),Z5184,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2367,Z6354,Z2367,Z2367⟩,⟨(R u121 Z3138 121),(R (R Z7649 u34 34) u98 98),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z894,Z4352,Z894,Z894⟩,⟨Z1551,(R Z5421 u36 36),Z1551,Z1551⟩,⟨Z2548,Z6626,Z2548,Z2548⟩,(R Z3285 u56 56)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3568,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1114,Z4676,Z1114,Z1114⟩,⟨(R u101 Z1933 101),Z5691,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨Z2771,Z6954,Z2771,Z2771⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z3825,(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5070,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2188,Z5973,Z2188,Z2188⟩,⟨(R u57 Z2948 57),(R Z7351 u119 119),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u80 Z712 80),Z4192,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u85 Z1493 85),Z5295,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2392,Z6470,Z2392,Z2392⟩,⟨Z3180,(R (R Z7694 u34 34) u98 98),Z3180,Z3180⟩⟩,⟨⟨Z925,Z4420,Z925,Z925⟩,⟨(R u91 Z1592 91),(R (R Z5469 u36 36) u56 56),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2585,Z6728,Z2585,Z2585⟩,Z3306⟩⟩,⟨⟨⟨(R u72 Z184 72),Z3616,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1140,Z4910,Z1140,Z1140⟩,⟨(R u37 Z1973 37),Z5746,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2801,(R (R Z7000 u34 34) u98 98),Z2801,Z2801⟩⟩,⟨⟨(R u27 Z524 27),Z3875,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R Z1357 u74 74),Z5100,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u44 Z2239 44),Z6046,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z2981 121),Z7501,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u80 Z758 80),Z4260,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1514,(R Z5348 u56 56),Z1514,Z1514⟩,⟨Z2433,(R (R Z6538 u34 34) u98 98),Z2433,Z2433⟩,⟨Z3202,(R (R Z7754 u34 34) u98 98),Z3202,Z3202⟩⟩,⟨⟨Z985,Z4488,Z985,Z985⟩,⟨(R u80 Z1644 80),Z5510,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2630,Z6803,Z2630,Z2630⟩,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3372,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1001,Z4508,Z1001,Z1001⟩,⟨(R u80 Z1652 80),Z5529,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨Z2647,Z6823,Z2647,Z2647⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3644,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1155,Z4918,Z1155,Z1155⟩,⟨(R u101 Z1995 101),Z5751,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2817,Z7022,Z2817,Z2817⟩⟩,⟨⟨(R u91 Z554 91),Z3882,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1379 91),Z5122,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2276,(R (R Z6062 u34 34) u98 98),Z2276,Z2276⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7507,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z776,Z4269,Z776,Z776⟩,⟨Z1519,Z5356,Z1519,Z1519⟩,⟨Z2438,(R (R Z6547 u34 34) u98 98),Z2438,Z2438⟩,⟨Z3207,(R (R Z7759 u34 34) u98 98),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3443,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1029,(R Z4568 u36 36),Z1029,Z1029⟩,⟨Z1815,Z5591,Z1815,Z1815⟩,⟨Z2684,(R Z6854 u119 119),Z2684,Z2684⟩⟩,⟨⟨(R u72 Z332 72),Z3743,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1206,Z4986,Z1206,Z1206⟩,⟨Z2054,(R (R Z5785 u36 36) u56 56),Z2054,Z2054⟩,⟨Z2905,(R (R Z7108 u34 34) u98 98),Z2905,Z2905⟩⟩,⟨⟨Z643,Z4080,Z643,Z643⟩,⟨(R u27 Z1398 27),Z5165,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2333,Z6154,Z2333,Z2333⟩,⟨(R Z3101 u108 108),(R Z7555 u119 119),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u80 Z826 80),Z4307,(R u80 Z826 80),(R u80 Z826 80)⟩,⟨Z1539,(R Z5386 u56 56),Z1539,Z1539⟩,⟨(R u80 Z2481 80),(R (R (R Z6563 u34 34) u98 98) u119 119),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3264,Z7808,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u98 98),Z3540,(R (R Z87 u74 74) u98 98),(R (R Z87 u74 74) u98 98)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z4632,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u101 Z1889 101),(R Z5648 u56 56),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u37 Z2703 37),(R Z6899 u119 119),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u72 Z392 72),Z3792,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1240,Z5026,Z1240,Z1240⟩,⟨(R u10 Z2124 10),Z5852,(R u10 Z2124 10),(R u10 Z2124 10)⟩,⟨(R u121 Z2937 121),(R Z7165 u119 119),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u10 Z689 10),(R Z4152 u36 36),(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u91 Z1430 91),Z5190,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2374,Z6369,Z2374,Z2374⟩,⟨Z3155,Z7663,Z3155,Z3155⟩⟩,⟨⟨Z904,Z4364,Z904,Z904⟩,⟨(R u27 Z1560 27),Z5436,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2562 u34 34),Z6690,(R Z2562 u34 34),(R Z2562 u34 34)⟩,Z3293⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3577,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u85 Z1126 85),(R Z4696 u56 56),(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u101 Z1941 101),(R Z5710 u36 36),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2781,Z6979,Z2781,Z2781⟩⟩,⟨⟨(R u10 Z471 10),Z3854,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5082,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2220 u108 108),(R (R Z5991 u34 34) u98 98),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u57 Z2953 57),(R (R Z7358 u34 34) u98 98),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z739,Z4224,Z739,Z739⟩,⟨Z1503,Z5320,Z1503,Z1503⟩,⟨Z2404,(R (R Z6495 u34 34) u98 98),Z2404,Z2404⟩,⟨Z3188,(R (R Z7736 u34 34) u98 98),Z3188,Z3188⟩⟩,⟨⟨Z932,Z4440,Z932,Z932⟩,⟨Z1608,(R Z5490 u56 56),Z1608,Z1608⟩,⟨(R Z2592 u98 98),Z6765,(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3312⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3378,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1006,Z4524,Z1006,Z1006⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z5538 u56 56),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2662,(R (R Z6829 u34 34) u98 98),Z2662,Z2662⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3661,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1168,Z4935,Z1168,Z1168⟩,⟨Z2011,(R Z5761 u36 36),Z2011,Z2011⟩,⟨(R Z2829 u56 56),Z7033,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u44 (R u10 Z569 10) 44),Z3888,(R u44 (R u10 Z569 10) 44),(R u44 (R u10 Z569 10) 44)⟩,⟨(R u91 Z1383 91),Z5129,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u37 Z2290 37),Z6090,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7519,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4279,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨Z1527,Z5366,Z1527,Z1527⟩,⟨(R u44 Z2446 44),(R (R Z6551 u34 34) u98 98),(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3211,(R (R Z7763 u34 34) u98 98),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3463,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1037,(R Z4584 u36 36),Z1037,Z1037⟩,⟨Z1854,Z5599,Z1854,Z1854⟩,⟨Z2688,Z6860,Z2688,Z2688⟩⟩,⟨⟨(R u72 Z380 72),Z3752,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R (R Z1224 u8 8) u56 56),Z4995,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z2058,(R Z5798 u56 56),Z2058,Z2058⟩,⟨(R Z2909 u119 119),(R (R Z7128 u34 34) u98 98),(R Z2909 u119 119),(R Z2909 u119 119)⟩⟩,⟨⟨(R Z666 u69 69),Z4096,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u27 Z1402 27),(R Z5174 u56 56),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2345,Z6246,Z2345,Z2345⟩,⟨(R u57 Z3106 57),(R (R Z7633 u34 34) u98 98),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4320,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1544,Z5401,Z1544,Z1544⟩,⟨(R u121 Z2516 121),(R (R Z6567 u34 34) u98 98),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3270,(R Z7815 u119 119),Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3547,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1107,Z4652,Z1107,Z1107⟩,⟨(R u101 Z1894 101),(R Z5659 u56 56),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u101 Z2732 101),Z6924,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u80 (R u72 Z396 72) 80),Z3811,(R u80 (R u72 Z396 72) 80),(R u80 (R u72 Z396 72) 80)⟩,⟨(R u72 Z1244 72),(R Z5038 u56 56),(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R (R Z2166 u74 74) u108 108),Z5862,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,⟨(R u121 Z2941 121),Z7312,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u80 Z699 80),Z4168,(R u80 Z699 80),(R u80 Z699 80)⟩,⟨Z1470,(R Z5218 u56 56),Z1470,Z1470⟩,⟨Z2379,Z6390,Z2379,Z2379⟩,⟨Z3169,(R Z7680 u119 119),Z3169,Z3169⟩⟩,⟨⟨Z909,(R Z4384 u36 36),Z909,Z909⟩,⟨(R u27 Z1570 27),(R Z5450 u56 56),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2567 u34 34),(R Z6704 u119 119),(R Z2567 u34 34),(R Z2567 u34 34)⟩,Z3298⟩⟩,⟨⟨⟨Z139,Z3593,Z139,Z139⟩,⟨(R u85 Z1130 85),(R Z4712 u56 56),(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u37 Z1960 37),Z5733,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2791,(R (R Z6992 u34 34) u98 98),Z2791,Z2791⟩⟩,⟨⟨(R u10 Z480 10),Z3861,(R u10 Z480 10),(R u10 Z480 10)⟩,⟨Z1329,Z5086,Z1329,Z1329⟩,⟨(R u44 Z2226 44),Z6011,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2974 121),Z7362,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4240 u56 56),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1507,Z5334,Z1507,Z1507⟩,⟨Z2418,Z6518,Z2418,Z2418⟩,⟨Z3195,(R (R Z7740 u34 34) u98 98),Z3195,Z3195⟩⟩,⟨⟨(R u27 Z941 27),(R Z4456 u56 56),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1628,Z5494,Z1628,Z1628⟩,⟨Z2600,Z6775,Z2600,Z2600⟩,Z3316⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3385,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1013,(R Z4539 u56 56),Z1013,Z1013⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5548 u36 36),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R (R Z2673 u36 36) u56 56),(R (R Z6842 u34 34) u98 98),(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩⟩,⟨⟨(R u72 Z287 72),Z3690,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u85 Z1176 85),(R Z4956 u36 36),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R Z5771 u36 36),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨Z2897,Z7060,Z2897,Z2897⟩⟩,⟨⟨(R u44 Z585 44),Z3930,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u91 Z1388 91),Z5139,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2310 101),Z6098,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u44 Z3069 44),(R (R Z7525 u34 34) u98 98),(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨(R u80 Z815 80),Z4292,(R u80 Z815 80),(R u80 Z815 80)⟩,⟨Z1531,(R Z5375 u36 36),Z1531,Z1531⟩,⟨Z2463,(R (R Z6555 u34 34) u98 98),Z2463,Z2463⟩,⟨Z3234,(R (R Z7767 u34 34) u98 98),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3489,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨Z1041,Z4600,Z1041,Z1041⟩,⟨(R Z1867 u98 98),Z5606,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨Z2692,Z6874,Z2692,Z2692⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z3763,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1231,(R Z5002 u36 36),Z1231,Z1231⟩,⟨(R u121 Z2096 121),Z5840,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2923 57),(R (R Z7133 u34 34) u98 98),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z671,Z4112,Z671,Z671⟩,⟨(R u91 Z1422 91),Z5178,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2353 u38 38),(R Z6286 u119 119),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 Z3132 121),(R (R Z7646 u34 34) u98 98),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z883,Z4336,Z883,Z883⟩,⟨Z1548,Z5415,Z1548,Z1548⟩,⟨Z2537,Z6614,Z2537,Z2537⟩,⟨Z3277,Z7836,Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3563,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1111,Z4664,Z1111,Z1111⟩,⟨(R u101 Z1899 101),(R Z5665 u36 36),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u101 (R u85 Z2746 85) 101),Z6931,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨Z406,Z3820,Z406,Z406⟩,⟨Z1249,Z5049,Z1249,Z1249⟩,⟨Z2170,(R Z5871 u56 56),Z2170,Z2170⟩,⟨(R u121 Z2945 121),Z7339,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z706,Z4180,Z706,Z706⟩,⟨(R u85 Z1482 85),(R (R Z5273 u36 36) u56 56),(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2386,(R (R Z6455 u34 34) u98 98),Z2386,Z2386⟩,⟨Z3175,(R (R Z7691 u34 34) u98 98),Z3175,Z3175⟩⟩,⟨⟨Z921,(R Z4408 u56 56),Z921,Z921⟩,⟨(R u91 Z1584 91),(R Z5460 u56 56),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2578,Z6719,Z2578,Z2578⟩,Z3303⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3613,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1136,Z4728,Z1136,Z1136⟩,⟨(R u37 Z1970 37),Z5737,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2796,(R (R Z6997 u34 34) u98 98),Z2796,Z2796⟩⟩,⟨⟨(R u10 Z485 10),Z3868,(R u10 Z485 10),(R u10 Z485 10)⟩,⟨(R Z1354 u74 74),Z5093,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u44 Z2233 44),Z6016,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2978 121),(R Z7375 u119 119),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u80 Z753 80),Z4253,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨Z1511,Z5341,Z1511,Z1511⟩,⟨Z2430,(R (R Z6535 u34 34) u98 98),Z2430,Z2430⟩,⟨Z3199,(R (R Z7745 u34 34) u98 98),Z3199,Z3199⟩⟩,⟨⟨(R u91 Z971 91),Z4472,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1632 u16 16),(R Z5504 u56 56),(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨Z2616,Z6798,Z2616,Z2616⟩,Z3326⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3415,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1019,Z4552,Z1019,Z1019⟩,⟨(R Z1788 u36 36),(R Z5583 u56 56),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2679,(R (R (R Z6846 u34 34) u98 98) u119 119),Z2679,Z2679⟩⟩,⟨⟨(R Z321 u8 8),Z3696,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R Z1199 u119 119),Z4963,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u72 Z2047 72),(R (R Z5779 u36 36) u56 56),(R u72 Z2047 72),(R u72 Z2047 72)⟩,⟨Z2901,Z7089,Z2901,Z2901⟩⟩,⟨⟨Z621,Z4064,Z621,Z621⟩,⟨(R u91 Z1393 91),(R (R Z5153 u36 36) u56 56),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2317 101),(R (R Z6130 u34 34) u98 98),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3091,(R (R (R Z7529 u34 34) u98 98) u119 119),Z3091,Z3091⟩⟩,⟨⟨(R u80 (R u72 Z820 72) 80),Z4301,(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,⟨Z1535,(R Z5379 u36 36),Z1535,Z1535⟩,⟨(R u80 Z2471 80),(R (R Z6559 u34 34) u98 98),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨(R Z3259 u119 119),Z7793,(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3510,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨(R u85 Z1083 85),Z4616,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R u37 Z1880 37),(R Z5634 u56 56),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2697,Z6892,Z2697,Z2697⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z3783,(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u72 Z1235 72),(R (R Z5017 u36 36) u56 56),(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u121 Z2109 121),(R Z5848 u56 56),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2932 121),Z7139,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z679,Z4132,Z679,Z679⟩,⟨(R u91 Z1426 91),Z5185,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2368,(R (R Z6361 u34 34) u98 98),Z2368,Z2368⟩,⟨(R u121 Z3142 121),(R (R (R Z7650 u34 34) u98 98) u119 119),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z896,(R Z4353 u56 56),Z896,Z896⟩,⟨Z1552,Z5425,Z1552,Z1552⟩,⟨Z2552,Z6627,Z2552,Z2552⟩,(R Z3288 u56 56)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3570,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1115,(R Z4680 u56 56),Z1115,Z1115⟩,⟨(R u101 Z1934 101),Z5696,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R (R Z2774 u38 38) u56 56),Z6956,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R u65 Z443 65),Z3830,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5073,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2207,Z5974,Z2207,Z2207⟩,⟨(R u57 Z2949 57),(R (R Z7353 u34 34) u98 98),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u80 Z713 80),Z4204,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨Z1496,Z5314,Z1496,Z1496⟩,⟨Z2394,Z6482,Z2394,Z2394⟩,⟨Z3181,(R (R (R Z7695 u34 34) u98 98) u119 119),Z3181,Z3181⟩⟩,⟨⟨Z927,Z4424,Z927,Z927⟩,⟨(R u91 Z1596 91),Z5474,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2588 u98 98),(R Z6729 u119 119),(R Z2588 u98 98),(R Z2588 u98 98)⟩,Z3307⟩⟩,⟨⟨⟨(R u72 Z185 72),Z3617,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1141,Z4912,Z1141,Z1141⟩,⟨(R u37 Z1974 37),(R Z5747 u56 56),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2802,Z7003,Z2802,Z2802⟩⟩,⟨⟨(R u27 Z529 27),Z3877,(R u27 Z529 27),(R u27 Z529 27)⟩,⟨(R Z1358 u74 74),Z5115,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u44 Z2242 44),Z6053,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z2982 121),(R (R Z7502 u34 34) u98 98),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u80 Z759 80),Z4264,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1515,Z5349,Z1515,Z1515⟩,⟨Z2434,(R (R Z6539 u34 34) u98 98),Z2434,Z2434⟩,⟨Z3203,(R (R Z7755 u34 34) u98 98),Z3203,Z3203⟩⟩,⟨⟨Z989,Z4492,Z989,Z989⟩,⟨(R u80 Z1646 80),Z5516,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R Z2641 u119 119),(R Z6804 u119 119),(R Z2641 u119 119),(R Z2641 u119 119)⟩,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3373,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1002,Z4512,Z1002,Z1002⟩,⟨Z1654,Z5530,Z1654,Z1654⟩,⟨Z2649,Z6824,Z2649,Z2649⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3645,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1156,Z4920,Z1156,Z1156⟩,⟨(R u101 Z1997 101),Z5752,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2824,(R Z7025 u119 119),Z2824,Z2824⟩⟩,⟨⟨(R u91 Z557 91),Z3883,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1380 91),(R Z5123 u56 56),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u37 Z2278 37),(R (R Z6064 u34 34) u98 98),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7509,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z4271,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨Z1520,Z5360,Z1520,Z1520⟩,⟨(R u44 Z2440 44),(R (R Z6548 u34 34) u98 98),(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3208,(R (R Z7760 u34 34) u98 98),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3445,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1030,(R Z4572 u36 36),Z1030,Z1030⟩,⟨Z1817,(R Z5594 u56 56),Z1817,Z1817⟩,⟨Z2685,Z6857,Z2685,Z2685⟩⟩,⟨⟨(R u72 Z334 72),Z3746,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1212,Z4989,Z1212,Z1212⟩,⟨(R u72 Z2055 72),(R Z5787 u36 36),(R u72 Z2055 72),(R u72 Z2055 72)⟩,⟨(R Z2906 u119 119),Z7113,(R Z2906 u119 119),(R Z2906 u119 119)⟩⟩,⟨⟨Z644,(R Z4084 u36 36),Z644,Z644⟩,⟨(R u27 Z1399 27),(R Z5168 u56 56),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2339,Z6158,Z2339,Z2339⟩,⟨(R Z3102 u108 108),(R Z7559 u119 119),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z830,Z4308,Z830,Z830⟩,⟨Z1540,Z5398,Z1540,Z1540⟩,⟨(R Z2482 u108 108),(R (R (R Z6564 u34 34) u98 98) u119 119),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3265,Z7809,Z3265,Z3265⟩⟩⟩,⟨⟨⟨Z88,Z3542,Z88,Z88⟩,⟨(R u85 (R Z1094 u69 69) 85),(R Z4636 u56 56),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u101 Z1890 101),(R Z5649 u56 56),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u37 Z2708 37),Z6921,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R u80 (R u72 Z393 72) 80),Z3795,(R u80 (R u72 Z393 72) 80),(R u80 (R u72 Z393 72) 80)⟩,⟨(R u72 Z1241 72),Z5029,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u44 (R u10 Z2130 10) 44),(R Z5859 u56 56),(R u44 (R u10 Z2130 10) 44),(R u44 (R u10 Z2130 10) 44)⟩,⟨(R u121 Z2938 121),Z7169,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u10 Z690 10),Z4156,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1446,Z5191,Z1446,Z1446⟩,⟨Z2376,Z6370,Z2376,Z2376⟩,⟨Z3158,Z7664,Z3158,Z3158⟩⟩,⟨⟨Z905,Z4368,Z905,Z905⟩,⟨(R u27 Z1564 27),(R Z5439 u56 56),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2563,(R Z6694 u119 119),Z2563,Z2563⟩,Z3294⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3579,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u85 Z1127 85),Z4700,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R Z1957 u98 98),(R (R Z5713 u36 36) u56 56),(R Z1957 u98 98),(R Z1957 u98 98)⟩,⟨Z2783,(R Z6980 u119 119),Z2783,Z2783⟩⟩,⟨⟨(R u10 Z472 10),Z3858,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5083,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2221 u108 108),(R (R Z5992 u34 34) u98 98),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u57 Z2954 57),(R (R Z7359 u34 34) u98 98),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z740,Z4228,Z740,Z740⟩,⟨Z1504,Z5327,Z1504,Z1504⟩,⟨Z2406,(R (R Z6496 u34 34) u98 98),Z2406,Z2406⟩,⟨Z3192,(R (R Z7737 u34 34) u98 98),Z3192,Z3192⟩⟩,⟨⟨Z933,Z4444,Z933,Z933⟩,⟨Z1615,Z5491,Z1615,Z1615⟩,⟨(R Z2593 u98 98),Z6768,(R Z2593 u98 98),(R Z2593 u98 98)⟩,Z3313⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3380,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1008,Z4528,Z1008,Z1008⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5540,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R (R Z2668 u36 36) u56 56),Z6835,(R (R Z2668 u36 36) u56 56),(R (R Z2668 u36 36) u56 56)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3663,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R Z1169 u21 21),Z4939,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R Z5764 u36 36) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨(R Z2830 u56 56),(R Z7034 u119 119),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u44 Z574 44),Z3890,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u91 Z1384 91),Z5131,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u37 Z2291 37),(R Z6093 u119 119),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7520 u119 119),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z4280,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨Z1528,Z5370,Z1528,Z1528⟩,⟨(R u44 Z2447 44),(R (R Z6552 u34 34) u98 98),(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3213,(R (R (R Z7764 u34 34) u98 98) u119 119),Z3213,Z3213⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3465,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1038,(R Z4588 u36 36),Z1038,Z1038⟩,⟨Z1863,Z5601,Z1863,Z1863⟩,⟨Z2689,(R Z6861 u119 119),Z2689,Z2689⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z3754,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R (R Z1225 u8 8) u56 56),Z4997,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u57 Z2070 57),Z5799,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R Z2910 u119 119),(R (R Z7129 u34 34) u98 98),(R Z2910 u119 119),(R Z2910 u119 119)⟩⟩,⟨⟨(R Z668 u69 69),Z4100,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u27 Z1403 27),Z5175,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2348,Z6250,Z2348,Z2348⟩,⟨(R u57 Z3112 57),Z7640,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u65 Z866 65),Z4324,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1545,(R Z5404 u56 56),Z1545,Z1545⟩,⟨(R u121 Z2523 121),(R (R Z6568 u34 34) u98 98),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3271,Z7816,Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3548,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1108,Z4656,Z1108,Z1108⟩,⟨(R u101 Z1895 101),Z5660,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u101 Z2734 101),Z6926,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z3816,(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨Z1245,Z5039,Z1245,Z1245⟩,⟨(R (R (R Z2167 u74 74) u98 98) u108 108),(R Z5865 u56 56),(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R (R Z2167 u74 74) u98 98) u108 108)⟩,⟨(R u121 Z2942 121),(R (R Z7333 u34 34) u98 98),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u80 Z700 80),Z4172,(R u80 Z700 80),(R u80 Z700 80)⟩,⟨(R Z1472 u21 21),Z5240,(R Z1472 u21 21),(R Z1472 u21 21)⟩,⟨Z2380,(R Z6394 u119 119),Z2380,Z2380⟩,⟨Z3172,Z7682,Z3172,Z3172⟩⟩,⟨⟨Z910,Z4396,Z910,Z910⟩,⟨(R u27 Z1571 27),Z5452,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2568,Z6706,Z2568,Z2568⟩,Z3299⟩⟩,⟨⟨⟨Z141,Z3595,Z141,Z141⟩,⟨(R u85 Z1131 85),(R Z4716 u56 56),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u37 Z1961 37),(R Z5734 u56 56),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2792,(R (R Z6993 u34 34) u98 98),Z2792,Z2792⟩⟩,⟨⟨(R u10 Z481 10),Z3862,(R u10 Z481 10),(R u10 Z481 10)⟩,⟨Z1344,Z5089,Z1344,Z1344⟩,⟨(R u44 Z2227 44),Z6013,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2975 121),Z7371,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R Z749 u16 16),Z4244,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1508,Z5337,Z1508,Z1508⟩,⟨Z2425,(R Z6526 u119 119),Z2425,Z2425⟩,⟨Z3196,(R (R Z7742 u34 34) u98 98),Z3196,Z3196⟩⟩,⟨⟨(R u27 Z945 27),Z4460,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1629 u16 16),Z5496,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2604,Z6794,Z2604,Z2604⟩,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3388,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1015,(R Z4540 u56 56),Z1015,Z1015⟩,⟨Z1765,Z5567,Z1765,Z1765⟩,⟨Z2674,(R (R Z6843 u34 34) u98 98),Z2674,Z2674⟩⟩,⟨⟨(R u72 Z289 72),Z3691,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u85 Z1177 85),Z4957,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),(R Z5774 u36 36),(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,⟨Z2898,Z7083,Z2898,Z2898⟩⟩,⟨⟨(R u80 Z596 80),Z3946,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R u91 Z1389 91),(R Z5144 u56 56),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2311 101),Z6114,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u44 Z3072 44),(R (R Z7526 u34 34) u98 98),(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z4296,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨Z1532,(R Z5376 u36 36),Z1532,Z1532⟩,⟨Z2464,(R (R Z6556 u34 34) u98 98),Z2464,Z2464⟩,⟨Z3240,(R (R (R Z7768 u34 34) u98 98) u119 119),Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3495,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u85 Z1070 85),Z4604,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R (R Z1868 u98 98) u108 108),Z5607,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨Z2693,Z6878,Z2693,Z2693⟩⟩,⟨⟨(R u72 Z385 72),Z3775,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨Z1232,Z5003,Z1232,Z1232⟩,⟨(R u121 Z2100 121),Z5841,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2929 57),(R (R Z7134 u34 34) u98 98),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u10 Z676 10),Z4116,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u91 Z1423 91),Z5180,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2354 u38 38),(R Z6288 u119 119),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 Z3136 121),(R (R Z7647 u34 34) u98 98),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z884,Z4344,Z884,Z884⟩,⟨Z1549,Z5416,Z1549,Z1549⟩,⟨Z2541,Z6618,Z2541,Z2541⟩,⟨Z3280,Z7839,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3564,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1112,Z4668,Z1112,Z1112⟩,⟨(R u101 Z1901 101),Z5688,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2753,(R (R Z6949 u34 34) u98 98),Z2753,Z2753⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z3823,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨Z1254,(R Z5053 u56 56),Z1254,Z1254⟩,⟨(R u44 Z2172 44),Z5907,(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨Z2946,(R (R Z7343 u34 34) u98 98),Z2946,Z2946⟩⟩,⟨⟨Z707,Z4184,Z707,Z707⟩,⟨Z1483,Z5285,Z1483,Z1483⟩,⟨Z2388,(R (R Z6456 u34 34) u98 98),Z2388,Z2388⟩,⟨Z3178,(R (R Z7692 u34 34) u98 98),Z3178,Z3178⟩⟩,⟨⟨Z922,Z4412,Z922,Z922⟩,⟨(R u91 Z1586 91),Z5462,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2580,(R (R Z6721 u34 34) u98 98),Z2580,Z2580⟩,Z3304⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3614,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1138,Z4732,Z1138,Z1138⟩,⟨(R u37 Z1971 37),Z5741,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2797,(R (R Z6998 u34 34) u98 98),Z2797,Z2797⟩⟩,⟨⟨(R u27 Z518 27),Z3873,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1355,Z5095,Z1355,Z1355⟩,⟨(R u44 Z2235 44),(R Z6022 u119 119),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z2979 121),Z7383,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u80 Z754 80),Z4255,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨Z1512,Z5345,Z1512,Z1512⟩,⟨Z2431,(R (R Z6536 u34 34) u98 98),Z2431,Z2431⟩,⟨Z3200,(R (R (R Z7746 u34 34) u98 98) u119 119),Z3200,Z3200⟩⟩,⟨⟨(R u91 Z977 91),(R Z4476 u36 36),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u80 Z1635 80),(R Z5505 u56 56),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2618,Z6800,Z2618,Z2618⟩,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3417,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1026,(R Z4556 u36 36),Z1026,Z1026⟩,⟨Z1812,Z5584,Z1812,Z1812⟩,⟨Z2680,(R (R Z6847 u34 34) u98 98),Z2680,Z2680⟩⟩,⟨⟨(R Z322 u8 8),Z3701,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1201,Z4979,Z1201,Z1201⟩,⟨(R u72 Z2050 72),(R Z5780 u36 36),(R u72 Z2050 72),(R u72 Z2050 72)⟩,⟨Z2902,Z7090,Z2902,Z2902⟩⟩,⟨⟨Z628,Z4068,Z628,Z628⟩,⟨Z1394,(R Z5154 u36 36),Z1394,Z1394⟩,⟨(R u101 Z2320 101),(R (R Z6131 u34 34) u98 98),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3096,(R (R Z7530 u34 34) u98 98),Z3096,Z3096⟩⟩,⟨⟨(R u80 (R u72 Z821 72) 80),Z4303,(R u80 (R u72 Z821 72) 80),(R u80 (R u72 Z821 72) 80)⟩,⟨Z1536,(R Z5380 u36 36),Z1536,Z1536⟩,⟨Z2475,(R (R Z6560 u34 34) u98 98),Z2475,Z2475⟩,⟨Z3260,Z7803,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3512,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z4620,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u37 Z1881 37),Z5636,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2698,Z6896,Z2698,Z2698⟩⟩,⟨⟨(R u72 Z389 72),Z3784,(R u72 Z389 72),(R u72 Z389 72)⟩,⟨Z1236,(R Z5018 u36 36),Z1236,Z1236⟩,⟨Z2112,(R Z5849 u56 56),Z2112,Z2112⟩,⟨(R u121 Z2933 121),(R Z7143 u119 119),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z680,Z4140,Z680,Z680⟩,⟨(R u91 Z1427 91),(R Z5187 u56 56),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2369,(R (R Z6362 u34 34) u98 98),Z2369,Z2369⟩,⟨(R u121 Z3143 121),(R (R Z7651 u34 34) u98 98),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z898,(R Z4355 u56 56),Z898,Z898⟩,⟨(R u27 Z1554 27),(R Z5427 u56 56),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2554,Z6658,Z2554,Z2554⟩,(R Z3290 u56 56)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3572,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u85 Z1122 85),Z4684,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u101 Z1935 101),Z5699,(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨(R (R Z2776 u38 38) u56 56),(R (R Z6972 u34 34) u98 98),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨(R u65 Z447 65),Z3833,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5075,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2214,Z5975,Z2214,Z2214⟩,⟨(R u57 Z2950 57),(R (R Z7354 u34 34) u98 98),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z717,Z4212,Z717,Z717⟩,⟨Z1500,Z5315,Z1500,Z1500⟩,⟨Z2398,(R Z6486 u119 119),Z2398,Z2398⟩,⟨Z3183,(R (R Z7696 u34 34) u98 98),Z3183,Z3183⟩⟩,⟨⟨Z929,Z4428,Z929,Z929⟩,⟨(R u91 Z1597 91),Z5478,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2589,(R (R Z6738 u34 34) u98 98),Z2589,Z2589⟩,Z3308⟩⟩,⟨⟨⟨(R u72 Z186 72),Z3619,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1147,Z4913,Z1147,Z1147⟩,⟨(R u101 Z1985 101),(R Z5748 u56 56),(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z2803,Z7010,Z2803,Z2803⟩⟩,⟨⟨(R u27 Z531 27),Z3879,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1363 27),Z5116,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u44 Z2246 44),Z6054,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z2998,Z7503,Z2998,Z2998⟩⟩,⟨⟨(R u80 Z760 80),Z4265,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨Z1516,Z5350,Z1516,Z1516⟩,⟨Z2435,(R (R Z6540 u34 34) u98 98),Z2435,Z2435⟩,⟨Z3204,(R (R Z7756 u34 34) u98 98),Z3204,Z3204⟩⟩,⟨⟨Z995,Z4496,Z995,Z995⟩,⟨(R u80 Z1648 80),Z5518,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R Z2642 u119 119),Z6805,(R Z2642 u119 119),(R Z2642 u119 119)⟩,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3375,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1004,(R Z4516 u36 36),Z1004,Z1004⟩,⟨Z1659,Z5535,Z1659,Z1659⟩,⟨Z2651,Z6825,Z2651,Z2651⟩⟩,⟨⟨Z247,Z3647,Z247,Z247⟩,⟨Z1158,Z4930,Z1158,Z1158⟩,⟨(R u101 Z1999 101),(R Z5754 u36 36),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R Z2827 u56 56),Z7026,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R u91 Z558 91),Z3884,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1381 91),Z5124,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u37 Z2285 37),Z6070,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7510 u119 119),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u80 Z806 80),Z4272,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1524,Z5361,Z1524,Z1524⟩,⟨(R u44 Z2441 44),(R (R Z6549 u34 34) u98 98),(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3209,(R (R (R Z7761 u34 34) u98 98) u119 119),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3446,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1031,(R (R Z4576 u36 36) u56 56),Z1031,Z1031⟩,⟨Z1850,Z5595,Z1850,Z1850⟩,⟨Z2686,Z6858,Z2686,Z2686⟩⟩,⟨⟨(R u72 Z336 72),Z3749,(R u72 Z336 72),(R u72 Z336 72)⟩,⟨(R Z1222 u8 8),(R Z4992 u36 36),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u72 Z2056 72),Z5789,(R u72 Z2056 72),(R u72 Z2056 72)⟩,⟨(R Z2907 u119 119),(R Z7116 u119 119),(R Z2907 u119 119),(R Z2907 u119 119)⟩⟩,⟨⟨Z650,Z4088,Z650,Z650⟩,⟨(R u27 Z1400 27),Z5169,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2341,(R Z6162 u119 119),Z2341,Z2341⟩,⟨(R Z3103 u108 108),(R Z7564 u119 119),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R Z852 u21 21),Z4312,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨Z1541,(R Z5399 u56 56),Z1541,Z1541⟩,⟨(R u57 Z2490 57),(R (R Z6565 u34 34) u98 98),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3267,Z7811,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3545,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1095,Z4640,Z1095,Z1095⟩,⟨(R u101 Z1891 101),Z5650,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u37 Z2712 37),(R (R Z6922 u34 34) u98 98),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z3799,(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨Z1242,Z5033,Z1242,Z1242⟩,⟨(R (R Z2164 u98 98) u108 108),Z5860,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u121 Z2939 121),Z7308,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z691,Z4160,Z691,Z691⟩,⟨Z1447,Z5192,Z1447,Z1447⟩,⟨Z2377,Z6371,Z2377,Z2377⟩,⟨Z3160,(R Z7676 u119 119),Z3160,Z3160⟩⟩,⟨⟨Z907,Z4372,Z907,Z907⟩,⟨(R u27 Z1565 27),Z5441,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2564 u34 34),Z6698,(R Z2564 u34 34),(R Z2564 u34 34)⟩,Z3295⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3589,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u85 Z1128 85),Z4704,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z1958,(R Z5714 u36 36),Z1958,Z1958⟩,⟨Z2784,(R (R Z6982 u34 34) u98 98),Z2784,Z2784⟩⟩,⟨⟨(R u10 Z475 10),Z3859,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨Z1307,(R Z5084 u56 56),Z1307,Z1307⟩,⟨Z2222,Z5998,Z2222,Z2222⟩,⟨(R u57 Z2955 57),(R (R (R Z7360 u34 34) u98 98) u119 119),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z742,Z4236,Z742,Z742⟩,⟨Z1505,Z5329,Z1505,Z1505⟩,⟨Z2407,Z6510,Z2407,Z2407⟩,⟨Z3193,(R (R Z7738 u34 34) u98 98),Z3193,Z3193⟩⟩,⟨⟨Z934,Z4448,Z934,Z934⟩,⟨Z1617,Z5492,Z1617,Z1617⟩,⟨Z2594,(R (R Z6769 u34 34) u98 98),Z2594,Z2594⟩,Z3314⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3382,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1010,Z4532,Z1010,Z1010⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5545 u36 36),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R (R Z2670 u36 36) u56 56),(R (R Z6839 u34 34) u98 98),(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩⟩,⟨⟨(R Z272 u38 38),Z3670,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1170 u21 21),Z4940,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R Z5765 u36 36),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R Z2831 u56 56),Z7057,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R u10 Z579 10),Z3891,(R u10 Z579 10),(R u10 Z579 10)⟩,⟨(R u91 Z1385 91),(R Z5134 u56 56),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u101 Z2304 101),(R Z6094 u119 119),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3052,(R (R Z7522 u34 34) u98 98),Z3052,Z3052⟩⟩,⟨⟨(R u80 Z813 80),Z4284,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1529,Z5371,Z1529,Z1529⟩,⟨Z2449,(R (R Z6553 u34 34) u98 98),Z2449,Z2449⟩,⟨Z3219,(R (R Z7765 u34 34) u98 98),Z3219,Z3219⟩⟩⟩,⟨⟨⟨Z35,Z3479,Z35,Z35⟩,⟨Z1039,Z4592,Z1039,Z1039⟩,⟨(R (R Z1865 u98 98) u108 108),(R Z5604 u56 56),(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨Z2690,Z6862,Z2690,Z2690⟩⟩,⟨⟨(R u72 Z382 72),Z3756,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R (R Z1226 u8 8) u56 56),Z4999,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨Z2086,(R Z5819 u56 56),Z2086,Z2086⟩,⟨Z2911,(R (R Z7131 u34 34) u98 98),Z2911,Z2911⟩⟩,⟨⟨(R Z669 u69 69),Z4104,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u27 Z1404 27),Z5176,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2350 u38 38),(R (R Z6254 u34 34) u98 98),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u57 Z3117 57),(R (R Z7643 u34 34) u98 98),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4328,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1546,(R Z5412 u56 56),Z1546,Z1546⟩,⟨(R u121 Z2525 121),Z6590,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3274,(R Z7817 u119 119),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3550,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1109,(R Z4659 u56 56),Z1109,Z1109⟩,⟨(R u101 Z1896 101),Z5661,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u101 (R u85 Z2736 85) 101),Z6927,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨(R u80 (R u72 Z399 72) 80),Z3817,(R u80 (R u72 Z399 72) 80),(R u80 (R u72 Z399 72) 80)⟩,⟨(R u72 Z1246 72),Z5040,(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨(R (R Z2168 u74 74) u98 98),(R Z5869 u56 56),(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,⟨(R u121 Z2943 121),Z7335,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u80 Z701 80),(R Z4175 u56 56),(R u80 Z701 80),(R u80 Z701 80)⟩,⟨(R u85 Z1475 85),Z5242,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2381,(R (R Z6453 u34 34) u98 98),Z2381,Z2381⟩,⟨Z3173,(R (R Z7688 u34 34) u98 98),Z3173,Z3173⟩⟩,⟨⟨Z913,Z4400,Z913,Z913⟩,⟨(R u27 Z1572 27),Z5457,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2571,(R Z6710 u119 119),Z2571,Z2571⟩,Z3301⟩⟩,⟨⟨⟨Z149,Z3596,Z149,Z149⟩,⟨Z1132,(R Z4720 u56 56),Z1132,Z1132⟩,⟨(R u37 Z1962 37),Z5735,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2794,(R (R Z6995 u34 34) u98 98),Z2794,Z2794⟩⟩,⟨⟨(R u10 Z482 10),Z3864,(R u10 Z482 10),(R u10 Z482 10)⟩,⟨Z1348,Z5090,Z1348,Z1348⟩,⟨(R u44 Z2229 44),Z6014,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2976 121),Z7372,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u80 Z751 80),Z4248,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨Z1509,Z5338,Z1509,Z1509⟩,⟨Z2427,(R (R Z6533 u34 34) u98 98),Z2427,Z2427⟩,⟨Z3197,(R (R Z7743 u34 34) u98 98),Z3197,Z3197⟩⟩,⟨⟨(R u27 Z954 27),Z4464,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1630 u16 16),Z5498,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨Z2606,Z6795,Z2606,Z2606⟩,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3390,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1016,Z4544,Z1016,Z1016⟩,⟨(R Z1786 u36 36),Z5578,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2676,(R (R Z6844 u34 34) u98 98),Z2676,Z2676⟩⟩,⟨⟨(R Z298 u69 69),Z3692,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u85 Z1186 85),Z4959,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R Z5775 u36 36) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2899,Z7084,Z2899,Z2899⟩⟩,⟨⟨(R u80 Z608 80),Z4052,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R u91 Z1390 91),(R Z5149 u36 36),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2313 101),Z6126,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3074,(R (R Z7527 u34 34) u98 98),Z3074,Z3074⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),(R Z4299 u56 56),(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨Z1533,(R Z5377 u36 36),Z1533,Z1533⟩,⟨(R u80 Z2465 80),(R (R Z6557 u34 34) u98 98),(R u80 Z2465 80),(R u80 Z2465 80)⟩,⟨Z3247,Z7770,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3508,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨(R u85 Z1072 85),(R Z4608 u56 56),(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R (R Z1870 u98 98) u108 108),(R Z5608 u36 36),(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,⟨Z2695,Z6889,Z2695,Z2695⟩⟩,⟨⟨(R u72 Z386 72),Z3776,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u72 Z1233 72),(R Z5013 u36 36),(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨(R u121 Z2102 121),Z5844,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2930 121),(R (R (R Z7135 u34 34) u98 98) u119 119),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u10 Z677 10),Z4120,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u91 Z1424 91),(R Z5183 u56 56),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2358,Z6291,Z2358,Z2358⟩,⟨(R u121 Z3137 121),(R (R Z7648 u34 34) u98 98),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z887,Z4348,Z887,Z887⟩,⟨Z1550,Z5417,Z1550,Z1550⟩,⟨Z2542,Z6625,Z2542,Z2542⟩,⟨Z3283,Z7845,Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3566,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1113,Z4672,Z1113,Z1113⟩,⟨(R u101 (R Z1904 u69 69) 101),Z5690,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2758,Z6951,Z2758,Z2758⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z3824,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5069 u56 56),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u44 Z2175 44),Z5954,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u57 Z2947 57),Z7347,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u80 Z711 80),Z4188,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u85 Z1487 85),Z5293,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2389,Z6462,Z2389,Z2389⟩,⟨Z3179,(R (R Z7693 u34 34) u98 98),Z3179,Z3179⟩⟩,⟨⟨Z924,Z4416,Z924,Z924⟩,⟨(R u91 Z1590 91),(R Z5464 u36 36),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2582,Z6727,Z2582,Z2582⟩,Z3305⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3615,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1139,Z4909,Z1139,Z1139⟩,⟨(R u37 Z1972 37),Z5745,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2800,(R (R (R Z6999 u34 34) u98 98) u119 119),Z2800,Z2800⟩⟩,⟨⟨(R u27 Z522 27),Z3874,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R Z1356 u74 74),(R Z5098 u56 56),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u44 Z2236 44),Z6030,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z2980 121),Z7387,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u80 Z755 80),Z4256,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1513,Z5347,Z1513,Z1513⟩,⟨Z2432,(R (R Z6537 u34 34) u98 98),Z2432,Z2432⟩,⟨Z3201,(R (R Z7747 u34 34) u98 98),Z3201,Z3201⟩⟩,⟨⟨(R u91 Z980 91),Z4480,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u80 Z1642 80),Z5509,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2623,Z6801,Z2623,Z2623⟩,Z3341⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3420,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1027,(R Z4560 u36 36),Z1027,Z1027⟩,⟨Z1813,Z5587,Z1813,Z1813⟩,⟨Z2681,Z6848,Z2681,Z2681⟩⟩,⟨⟨(R Z323 u8 8),Z3727,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1202,Z4980,Z1202,Z1202⟩,⟨(R u72 Z2052 72),(R (R Z5783 u36 36) u56 56),(R u72 Z2052 72),(R u72 Z2052 72)⟩,⟨Z2903,Z7092,Z2903,Z2903⟩⟩,⟨⟨Z640,Z4072,Z640,Z640⟩,⟨(R u27 Z1395 27),Z5158,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2322 101),(R (R Z6132 u34 34) u98 98),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R Z3099 u108 108),Z7540,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u80 Z822 80),Z4304,(R u80 Z822 80),(R u80 Z822 80)⟩,⟨Z1537,(R Z5381 u36 36),Z1537,Z1537⟩,⟨(R u80 Z2476 80),(R (R (R Z6561 u34 34) u98 98) u119 119),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R Z3262 u119 119),Z7804,(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3515,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z4624,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u37 Z1885 37),Z5641,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2699,Z6897,Z2699,Z2699⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z3786,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u72 Z1237 72),Z5021,(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨Z2117,Z5850,Z2117,Z2117⟩,⟨(R u121 Z2934 121),(R Z7150 u119 119),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z681,Z4144,Z681,Z681⟩,⟨(R u91 Z1428 91),(R Z5188 u56 56),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2371,(R (R Z6363 u34 34) u98 98),Z2371,Z2371⟩,⟨(R u121 Z3144 121),Z7656,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z899,(R Z4356 u56 56),Z899,Z899⟩,⟨(R u27 Z1558 27),Z5431,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2556,(R Z6666 u119 119),Z2556,Z2556⟩,Z3291⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3574,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u85 Z1123 85),Z4688,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u101 Z1939 101),(R Z5703 u56 56),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R (R Z2777 u38 38) u56 56),Z6977,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨(R u65 Z450 65),Z3835,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5076,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2217 u108 108),(R (R Z5989 u34 34) u98 98),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u57 Z2951 57),(R (R Z7356 u34 34) u98 98),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z722 u74 74),(R Z4216 u36 36),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1501,Z5316,Z1501,Z1501⟩,⟨Z2401,(R (R Z6493 u34 34) u98 98),Z2401,Z2401⟩,⟨Z3186,(R (R Z7733 u34 34) u98 98),Z3186,Z3186⟩⟩,⟨⟨Z930,(R Z4432 u36 36),Z930,Z930⟩,⟨(R u91 Z1598 91),Z5479,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2590 u98 98),Z6740,(R Z2590 u98 98),(R Z2590 u98 98)⟩,Z3310⟩⟩,⟨⟨⟨Z191,Z3620,Z191,Z191⟩,⟨Z1148,Z4914,Z1148,Z1148⟩,⟨(R u101 Z1986 101),(R Z5749 u56 56),(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2804,Z7011,Z2804,Z2804⟩⟩,⟨⟨(R u91 Z541 91),Z3880,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1377 27),(R Z5117 u36 36),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u44 (R Z2247 u36 36) 44),Z6055,(R u44 (R Z2247 u36 36) 44),(R u44 (R Z2247 u36 36) 44)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7504,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z765,Z4267,Z765,Z765⟩,⟨Z1517,Z5351,Z1517,Z1517⟩,⟨(R u44 Z2436 44),(R (R Z6545 u34 34) u98 98),(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3205,(R (R (R Z7757 u34 34) u98 98) u119 119),Z3205,Z3205⟩⟩,⟨⟨Z999,(R Z4500 u56 56),Z999,Z999⟩,⟨(R u80 Z1649 80),Z5519,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2644,(R (R Z6819 u34 34) u98 98),Z2644,Z2644⟩,Z3355⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34630 ok34630)
