import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s38245 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178761) (lf 140748226822176) (lf 57349)) (node (lf 11208532131) (lf 8264852997332330070040) (lf 11208532131) (lf 11208532131)) (node (lf 35738222010417) (lf 1080973874214862906) (lf 35738222010417) (lf 35738222010417)) (node (lf 57731273482311) (lf 9126920200) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 7379454317793767399558) (lf 3473719) (lf 8560226107782356140102) (lf 7379454317793767399558)) (node (lf 128104984289445) (lf 9150341751067296202780) (lf 128104984289445) (lf 128104984289445)) (node (lf 1794255) (lf 9150621011627589025888) (lf 1794255) (lf 1794255)) (node (lf 139104127639781) (lf 8707556834106585333772) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 14429708439) (lf 3285391) (lf 14429708439) (lf 14429708439)) (node (lf 132503030849709) (lf 7084324435803647606824) (lf 132503030849709) (lf 132503030849709)) (node (lf 6510272537) (lf 120958292295694) (lf 6510272537) (lf 6510272537)) (node (lf 16712114389) (lf 738678302235164686) (lf 16712114389) (lf 16712114389))) (node (node (lf 120957017759884) (lf 1008900884195442732) (lf 120957017759884) (lf 120957017759884)) (node (lf 8120705081) (lf 963880282963492908) (lf 8120705081) (lf 8120705081)) (node (lf 53332690051153) (lf 974908) (lf 53332690051153) (lf 53332690051153)) (node (lf 1153060609606975724) (lf 8191147086930162090010) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 1335443) (lf 3326223) (lf 9445624768634053771300) (lf 1335443)) (node (lf 125905424130211) (lf 6862999526919656341528) (lf 125905424130211) (lf 125905424130211)) (node (lf 106115288670369) (lf 8855446067257749012544) (lf 106115288670369) (lf 106115288670369)) (node (lf 66527500754985) (lf 8117306057544056471560) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 94568470126724) (lf 3162439) (lf 9445795924111591833670) (lf 94568470126724)) (node (lf 15772115117) (lf 8855274910680699322396) (lf 15772115117) (lf 15772115117)) (node (lf 1513271053890756686) (lf 2023475) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 70926084186161) (lf 8191093036038052151308) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 101165338640520) (lf 3391869) (lf 101165338640520) (lf 101165338640520)) (node (lf 7084346957107568115856) (lf 9150395800859894513704) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 6376087579) (lf 936847139119169562) (lf 6376087579) (lf 6376087579)) (node (lf 2039929) (lf 1062939679260966926) (lf 2039929) (lf 2039929))) (node (node (lf 855771900802187414) (lf 1135009370343440442) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 11585104751533025091634) (lf 9150666019036560490540) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 6510223393) (lf 13959299123) (lf 6510223393) (lf 6510223393)) (node (lf 70927023841401) (lf 114359544709146) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 1006706695) (lf 3244321) (lf 8117459201921619902512) (lf 1006706695)) (node (lf 6912598055) (lf 1080973871933161496) (lf 6912598055) (lf 6912598055)) (node (lf 14228717700) (lf 1117010368754810966) (lf 14228717700) (lf 14228717700)) (node (lf 132506789159081) (lf 8191246156226359771144) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 936836693155217544) (lf 3227993) (lf 8707863122861712195676) (lf 936836693155217544)) (node (lf 59927477723149) (lf 8855446047466539712540) (lf 59927477723149) (lf 59927477723149)) (node (lf 1008921229322158224) (lf 1062924286098300936) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 141303419117745) (lf 8191246158425383026700) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 981886983818403986) (lf 756688309945958424) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 4094107701) (lf 1144024267790204968) (lf 4094107701) (lf 4094107701)) (node (lf 123709890978005) (lf 1044933530578911264) (lf 123709890978005) (lf 123709890978005)) (node (lf 8523833403) (lf 1044943972181000206) (lf 8523833403) (lf 8523833403))) (node (node (lf 87046201075363972919820312) (lf 1008922874427998292) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 35738221977629) (lf 9150620984139798331438) (lf 35738221977629) (lf 35738221977629)) (node (lf 1153045214564843680) (lf 1153043562411065438) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 70926621089857) (lf 8707601881097975398432) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 9740061028098481635332) (lf 3457325) (lf 8707908134668730171440) (lf 9740061028098481635332)) (node (lf 57728185999397) (lf 9298239960631389061144) (lf 57728185999397) (lf 57728185999397)) (node (lf 128107132035271) (lf 1135043458961997944) (lf 128107132035271) (lf 128107132035271)) (node (lf 2056427) (lf 129751499767816) (lf 2056427) (lf 2056427))) (node (node (lf 10182836931263069306884) (lf 3391845) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 1360121175547961382) (lf 9297915704756752678942) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 1761367) (lf 999897532962947084) (lf 1761367) (lf 1761367)) (node (lf 2023603) (lf 9445732841830971326476) (lf 2023603) (lf 2023603))) (node (node (lf 33537319477261) (lf 864777999537930270) (lf 33537319477261) (lf 33537319477261)) (node (lf 1564851) (lf 9298275998224501112872) (lf 1564851) (lf 1564851)) (node (lf 53332690001951) (lf 12013830180) (lf 53332690001951) (lf 53332690001951)) (node (lf 70926889558109) (lf 15570108430) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 123705863938193) (lf 6198808653873847435288) (lf 123705863938193) (lf 123705863938193)) (node (lf 8523358271) (lf 1117002670831239220) (lf 8523358271) (lf 8523358271)) (node (lf 13134604257418583777378) (lf 7674476113383164837896) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 141304224555201) (lf 8117504229121800667168) (lf 141304224555201) (lf 141304224555201))))) (node (node (node (node (lf 548869) (lf 3293449) (lf 8117360116132747804708) (lf 548869)) (node (lf 1859747) (lf 6641584554839210524696) (lf 1859747) (lf 1859747)) (node (lf 70922862567457) (lf 9150593969139103825978) (lf 70922862567457) (lf 70922862567457)) (node (lf 128108608413863) (lf 7674539163777948139528) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 221195) (lf 3391803) (lf 8191345269503022563398) (lf 221195)) (node (lf 101716705222793) (lf 7084324429206577840156) (lf 101716705222793) (lf 101716705222793)) (node (lf 1695823) (lf 9298276029010826690656) (lf 1695823) (lf 1695823)) (node (lf 139104396091565) (lf 7305631306099873546252) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 2214797321) (lf 3391859) (lf 2214797321) (lf 2214797321)) (node (lf 132504104607919) (lf 9150359772062875484200) (lf 132504104607919) (lf 132504104607919)) (node (lf 8120868889) (lf 129749620252686) (lf 8120868889) (lf 8120868889)) (node (lf 16980549813) (lf 936836688792256526) (lf 16980549813) (lf 16980549813))) (node (node (lf 18144022421519) (lf 864786795630952494) (lf 18144022421519) (lf 18144022421519)) (node (lf 94300641436780481642561560) (lf 1135017068803883052) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 8657838175) (lf 1112510067527876678) (lf 8657838175) (lf 8657838175)) (node (lf 1153060609204256988) (lf 990876586591354906) (lf 1153060609204256988) (lf 1153060609204256988)))) (node (node (node (lf 73733) (lf 3277077) (lf 8191345250811324891172) (lf 73733)) (node (lf 125906229469349) (lf 8486313005409049673752) (lf 125906229469349) (lf 125906229469349)) (node (lf 869299194036617376) (lf 9371981922920320254016) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 66528037642281) (lf 7305703361494888349704) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 9961593105864873598986) (lf 3342663) (lf 8707854109065387671632) (lf 9961593105864873598986)) (node (lf 128655344107682) (lf 9298023790048298139676) (lf 128655344107682) (lf 128655344107682)) (node (lf 1513271053890756686) (lf 1112477078017802248) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 62129454063665) (lf 7305703363693911605260) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 17044376608787) (lf 3383707) (lf 17044376608787) (lf 17044376608787)) (node (lf 8855301943827363070096) (lf 9297996775047603634216) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 14832853147) (lf 1062947928685772826) (lf 14832853147) (lf 14832853147)) (node (lf 8121032761) (lf 990888681219162126) (lf 8121032761) (lf 8121032761))) (node (node (lf 999903581619609750) (lf 1080969473349779520) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 1126004372998078618) (lf 6862999539014284247086) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 141302345490653) (lf 1153035865829670992) (lf 141302345490653) (lf 141302345490653)) (node (lf 70927023808609) (lf 8560289133987883630618) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 4764852231) (lf 3522851) (lf 108863462883376) (lf 4764852231)) (node (lf 15503532199) (lf 7896161310237346398232) (lf 15503532199) (lf 15503532199)) (node (lf 1630279) (lf 1135030264822464608) (lf 1630279) (lf 1630279)) (node (lf 8855486620552901755048) (lf 8117504215927661133832) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 7674638256168252833928) (lf 3195229) (lf 127558113624156) (lf 7674638256168252833928)) (node (lf 15906250925) (lf 8855464061865049227292) (lf 15906250925) (lf 15906250925)) (node (lf 1728595) (lf 12013600776) (lf 1728595) (lf 1728595)) (node (lf 1153054011597390000) (lf 9445624755439914237964) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 18143888236557) (lf 109961364504600) (lf 18143888236557) (lf 18143888236557)) (node (lf 101167217918116) (lf 8855446054063609479208) (lf 101167217918116) (lf 101167217918116)) (node (lf 139103053766813) (lf 1153019921635999776) (lf 139103053766813) (lf 139103053766813)) (node (lf 16980599003) (lf 990906273405468686) (lf 16980599003) (lf 16980599003))) (node (node (lf 88521357631641) (lf 1135024763506229334) (lf 88521357631641) (lf 88521357631641)) (node (lf 68723839311901) (lf 8264979113515059462196) (lf 68723839311901) (lf 68723839311901)) (node (lf 6913024035) (lf 16577790056) (lf 6913024035) (lf 6913024035)) (node (lf 141304359002361) (lf 8117360113933724549152) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 110511187370119) (lf 3178801) (lf 990900775847247932) (lf 110511187370119)) (node (lf 57728185999369) (lf 8855148809891132719132) (lf 57728185999369) (lf 57728185999369)) (node (lf 14027399305) (lf 8855401042256591503444) (lf 14027399305) (lf 14027399305)) (node (lf 68726792478821) (lf 936825693675831308) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 10182981059645553131524) (lf 3457383) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 1450033) (lf 8855220868584682405918) (lf 1450033) (lf 1450033)) (node (lf 5839052823) (lf 12013633548) (lf 5839052823) (lf 5839052823)) (node (lf 1859795) (lf 129751768203276) (lf 1859795) (lf 1859795))) (node (node (lf 6241361933) (lf 783718703803252776) (lf 6241361933) (lf 6241361933)) (node (lf 1564823) (lf 900818893063749676) (lf 1564823) (lf 1564823)) (node (lf 105785658228184424664121374) (lf 1112497971423395888) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 68727329366109) (lf 17180917774) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 123708011454617) (lf 7084252369413516525592) (lf 123708011454617) (lf 123708011454617)) (node (lf 8523341871) (lf 8855446060660679245876) (lf 8523341871) (lf 8523341871)) (node (lf 15369789605) (lf 8707493781512778776584) (lf 15369789605) (lf 15369789605)) (node (lf 9482770506747171700928) (lf 9445669802431304302624) (lf 9482770506747171700928) (lf 9482770506747171700928))))) (node (node (node (node (lf 286739) (lf 3244301) (lf 891802890870947876) (lf 286739)) (node (lf 29140078370853) (lf 6641602569237720039448) (lf 29140078370853) (lf 29140078370853)) (node (lf 96718788228421268288241712) (lf 9298239979323086733370) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1108013067185733798) (lf 84671522357256) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 1206988891270258698) (lf 3309885) (lf 9445723866517553774662) (lf 1206988891270258698)) (node (lf 8560118009301034123428) (lf 7084333436405832597532) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 6375989319) (lf 9150621013826612281444) (lf 6375989319) (lf 6375989319)) (node (lf 1135039063399415980) (lf 8560009903114404757516) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 204809) (lf 3408249) (lf 204809) (lf 204809)) (node (lf 132503030833321) (lf 8264925063722461151272) (lf 132503030833321) (lf 132503030833321)) (node (lf 12691900407449786155032) (lf 417806) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 991351) (lf 10737680398) (lf 991351) (lf 991351))) (node (node (lf 34636696870927) (lf 864790094165835828) (lf 34636696870927) (lf 34636696870927)) (node (lf 16711622837) (lf 9150539918246993887276) (lf 16711622837) (lf 16711622837)) (node (lf 70925010329633) (lf 13288128563) (lf 70925010329633) (lf 70925010329633)) (node (lf 141304358985951) (lf 8191246166121964421146) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 303109) (lf 3195163) (lf 122056797306916) (lf 303109)) (node (lf 8412526040113757855906) (lf 900822190256504856) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 9445602264933327044768) (lf 9298276011418640646208) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 136904835916005) (lf 8707655911099364409352) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 97317584773261) (lf 3178833) (lf 8707863116264642429008) (lf 97317584773261)) (node (lf 26941055082509) (lf 1080973872201596956) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912858284177) (lf 135798813327368) (lf 114912858284177) (lf 114912858284177)) (node (lf 132507057856721) (lf 8707655913298387664908) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 85232590957988797898440714) (lf 1080956277062393896) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 417827) (lf 9298023796645367906344) (lf 417827) (lf 417827)) (node (lf 14698569883) (lf 806234503990509600) (lf 14698569883) (lf 14698569883)) (node (lf 1153058410315284712) (lf 11811553294) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 53328528793629) (lf 116561655496788) (lf 53328528793629) (lf 53328528793629)) (node (lf 68723839311931) (lf 9297969756748374245422) (lf 68723839311931) (lf 68723839311931)) (node (lf 141302345490593) (lf 14765416540) (lf 141302345490593) (lf 141302345490593)) (node (lf 70927023611969) (lf 127553684439066) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 13355901063) (lf 3260709) (lf 114361021104176) (lf 13355901063)) (node (lf 15503581351) (lf 8855401009271242670104) (lf 15503581351) (lf 15503581351)) (node (lf 1035945575865450695) (lf 1117018065336205412) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 1925227) (lf 8560280116893024223240) (lf 1925227) (lf 1925227))) (node (node (lf 10403111059) (lf 3342685) (lf 127558247841886) (lf 10403111059)) (node (lf 97318390243469) (lf 9298239962830412316700) (lf 97318390243469) (lf 97318390243469)) (node (lf 14430134419) (lf 806229005090111500) (lf 14430134419) (lf 14430134419)) (node (lf 111830139851395718072385586) (lf 114358605185036) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 4093878299) (lf 774704907478728732) (lf 4093878299) (lf 4093878299)) (node (lf 516153) (lf 8486529186987256873000) (lf 516153) (lf 516153)) (node (lf 139103053717661) (lf 936847139790258212) (lf 139103053717661) (lf 139103053717661)) (node (lf 17114816699) (lf 1044956066809085966) (lf 17114816699) (lf 17114816699))) (node (node (lf 88521357598865) (lf 1144039659342381156) (lf 88521357598865) (lf 88521357598865)) (node (lf 95507501207548606221221916) (lf 8265006135112823734324) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 15772475619) (lf 1153051258992459884) (lf 15772475619) (lf 15772475619)) (node (lf 141304358969585) (lf 96767761055776) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 92919001391241) (lf 3375413) (lf 1044956066809086012) (lf 92919001391241)) (node (lf 89464347826477860678582280) (lf 6641584557038233780252) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 647235) (lf 9150666041026793046100) (lf 647235) (lf 647235)) (node (lf 68727060930605) (lf 1062926485121253388) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 5838725143) (lf 3309929) (lf 5838725143) (lf 5838725143)) (node (lf 62125695688745) (lf 8855301933377975222302) (lf 62125695688745) (lf 62125695688745)) (node (lf 1108007568553951382) (lf 98417028366350) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8389599349) (lf 84666422083598) (lf 8389599349) (lf 8389599349))) (node (node (lf 121506840682651) (lf 963862688898400296) (lf 121506840682651) (lf 121506840682651)) (node (lf 2023575) (lf 9150395803058917769260) (lf 2023575) (lf 2023575)) (node (lf 9371954918371161194702) (lf 1112518862144634928) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 114852675792889672121417788) (lf 6493992588950267789338) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 8265006124671624773784) (lf 8855139800492854706200) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 17114341567) (lf 9150666023434607001652) (lf 17114341567) (lf 17114341567)) (node (lf 134705812644005) (lf 738665108095483912) (lf 134705812644005) (lf 134705812644005)) (node (lf 9482761497348356702400) (lf 9445723845626832846880) (lf 9482761497348356702400) (lf 9482761497348356702400))))) (node (node (node (node (lf 1204357) (lf 3162383) (lf 8117459195324550135844) (lf 1204357)) (node (lf 88255274378863047984037892) (lf 8412490000317058220056) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 96718788228420168508112928) (lf 1117002671636545600) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 66527500755045) (lf 87970057289736) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 774704907479523460) (lf 3440961) (lf 8707908146763358076998) (lf 774704907479523460)) (node (lf 8560118009301034107016) (lf 8486313007608072929308) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 14966989007) (lf 9298276037806919712880) (lf 14966989007) (lf 14966989007)) (node (lf 70926084186217) (lf 6493992581253686394892) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 101715631349897) (lf 3539321) (lf 101715631349897) (lf 101715631349897)) (node (lf 106114751733905) (lf 7084360464600666636328) (lf 106114751733905) (lf 106114751733905)) (node (lf 6376104027) (lf 806232304564568090) (lf 6376104027) (lf 6376104027)) (node (lf 2040055) (lf 891802890870751246) (lf 2040055) (lf 2040055))) (node (node (lf 105014166282395) (lf 1080962876280012852) (lf 105014166282395) (lf 105014166282395)) (node (lf 12416524441) (lf 9298167914032467279916) (lf 12416524441) (lf 12416524441)) (node (lf 70925010313297) (lf 990906279244038224) (lf 70925010313297) (lf 70925010313297)) (node (lf 1153061709118619838) (lf 9445624763136495632410) (lf 1153061709118619838) (lf 1153061709118619838)))) (node (node (node (lf 11074117765) (lf 3440927) (lf 140748495257636) (lf 11074117765)) (node (lf 8412526040113757855876) (lf 9297996766251510611992) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 15369674953) (lf 1144030867007455316) (lf 15369674953) (lf 15369674953)) (node (lf 136905372803301) (lf 1044909887320457224) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 114909770817673) (lf 3293521) (lf 9445777915210640457808) (lf 114909770817673)) (node (lf 59926672416781) (lf 8855392004271011168284) (lf 59926672416781) (lf 59926672416781)) (node (lf 123709085524113) (lf 1112510063367127048) (lf 123709085524113) (lf 123709085524113)) (node (lf 132507057660081) (lf 1062926485121630220) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 120409073885339) (lf 1135030259721961483) (lf 120409073885339) (lf 120409073885339)) (node (lf 1466531) (lf 1026930677478359080) (lf 1466531) (lf 1466531)) (node (lf 12839366271999406669852) (lf 1112503467907874848) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 1153058410315186360) (lf 491534) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 53328528777241) (lf 131954818285680) (lf 53328528777241) (lf 53328528777241)) (node (lf 33539064438813) (lf 8486367060699206123566) (lf 33539064438813) (lf 33539064438813)) (node (lf 141302345375905) (lf 1062971569863491678) (lf 141302345375905) (lf 141302345375905)) (node (lf 70926889525345) (lf 738678303845810208) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 22541666164743) (lf 3408169) (lf 120958090969136) (lf 22541666164743)) (node (lf 31339370061861) (lf 8855446045267516456984) (lf 31339370061861) (lf 31339370061861)) (node (lf 1035945575865442438) (lf 1144040762612105318) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 15906726115) (lf 8707863076682223829000) (lf 15906726115) (lf 15906726115))) (node (node (lf 3557007385) (lf 3277151) (lf 129757942218856) (lf 3557007385)) (node (lf 1062946280693858444) (lf 9372080982320913285148) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 761941) (lf 1112485874379390988) (lf 761941) (lf 761941)) (node (lf 2007251) (lf 120955675049996) (lf 2007251) (lf 2007251))) (node (node (lf 51131384569883) (lf 963856091828633628) (lf 51131384569883) (lf 51131384569883)) (node (lf 1564857) (lf 9150620980841263448104) (lf 1564857) (lf 1564857)) (node (lf 1135028616763703452) (lf 1062947929356861476) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 2072701) (lf 1044957166320730126) (lf 2072701) (lf 2072701))) (node (node (lf 88521223381137) (lf 1144046256412147824) (lf 88521223381137) (lf 88521223381137)) (node (lf 1564735) (lf 9371810779537410097204) (lf 1564735) (lf 1564735)) (node (lf 1876069) (lf 5903588682303826657288) (lf 1876069) (lf 1876069)) (node (lf 141304224751857) (lf 10737909792) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 6198790635083801870468) (lf 3522869) (lf 15838576700) (lf 6198790635083801870468)) (node (lf 97318121824393) (lf 7895963154052764991516) (lf 97318121824393) (lf 97318121824393)) (node (lf 745539) (lf 8855464093750886432854) (lf 745539) (lf 745539)) (node (lf 13429788191944845590572) (lf 693631312455745548) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 14429659287) (lf 3244397) (lf 14429659287) (lf 14429659287)) (node (lf 11216124826914795126824) (lf 8486511167091189219358) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 6510272597) (lf 98418102239246) (lf 6510272597) (lf 6510272597)) (node (lf 7852564565) (lf 1044919782924828686) (lf 7852564565) (lf 7852564565))) (node (node (lf 990879889489084556) (lf 1080956279210246184) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 3825639465) (lf 9297996777246626889772) (lf 3825639465) (lf 3825639465)) (node (lf 9371954918370892693662) (lf 16577331248) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 141304224719069) (lf 90170288537626) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1335331) (lf 6641539518842936737816) (lf 1335331) (lf 1335331)) (node (lf 12819226783) (lf 8855301948771138011194) (lf 12819226783) (lf 12819226783)) (node (lf 15906676901) (lf 990866690986328072) (lf 15906676901) (lf 15906676901)) (node (lf 3318163) (lf 9445732852826087604256) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 90117) (lf 3211529) (lf 792723698397610020) (lf 90117)) (node (lf 1351843) (lf 8855148807692109463576) (lf 1351843) (lf 1351843)) (node (lf 35738222010401) (lf 1144024268998164538) (lf 35738222010401) (lf 35738222010401)) (node (lf 57731273252903) (lf 6051225685288554807304) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 7379454317793767399556) (lf 3522871) (lf 8707800060372300988486) (lf 7379454317793767399556)) (node (lf 101716168319113) (lf 9297915703657241051164) (lf 101716168319113) (lf 101716168319113)) (node (lf 1925327) (lf 9150666047623862812768) (lf 1925327) (lf 1925327)) (node (lf 130307900350637) (lf 84671790792716) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 14429642887) (lf 3375473) (lf 14429642887) (lf 14429642887)) (node (lf 97318524493969) (lf 8264916056523206393896) (lf 97318524493969) (lf 97318524493969)) (node (lf 8120885273) (lf 122057803939854) (lf 8120885273) (lf 8120885273)) (node (lf 16712114357) (lf 792721498568917006) (lf 16712114357) (lf 16712114357))) (node (node (lf 1302559) (lf 1080958478233501740) (lf 1302559) (lf 1302559)) (node (lf 3825541145) (lf 1008916279237279788) (lf 3825541145) (lf 3825541145)) (node (lf 70925010329693) (lf 2023484) (lf 70925010329693) (lf 70925010329693)) (node (lf 1153060609606975708) (lf 8560081968405024210970) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 89070240841860) (lf 3178773) (lf 8117504231320823922724) (lf 89070240841860)) (node (lf 125905692565667) (lf 7084360455804573614104) (lf 125905692565667) (lf 125905692565667)) (node (lf 141300197695665) (lf 9150593972437638709312) (lf 141300197695665) (lf 141300197695665)) (node (lf 66528037642341) (lf 8191093033839028895752) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 43433863667727) (lf 3211591) (lf 140750776959046) (lf 43433863667727)) (node (lf 102266259734690) (lf 9150422815860589019164) (lf 102266259734690) (lf 102266259734690)) (node (lf 184724396580942) (lf 806221308240166920) (lf 184724396580942) (lf 184724396580942)) (node (lf 62129722499121) (lf 8707601870102859120652) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 828750302635278472) (lf 3416479) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 8855301943827497320616) (lf 9297969753449839362088) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 14967087323) (lf 990890334647713818) (lf 14967087323) (lf 14967087323)) (node (lf 8121131113) (lf 11006148622) (lf 8121131113) (lf 8121131113))) (node (node (lf 999887088878043286) (lf 109964048859200) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 94905178124558541550665754) (lf 9298239971626505338924) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8657838113) (lf 13960110160) (lf 8657838113) (lf 8657838113)) (node (lf 70927023841393) (lf 8560280126788628873242) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 4764803079) (lf 3277089) (lf 8191246178216592326704) (lf 4764803079)) (node (lf 11342766243) (lf 1117002668952191000) (lf 11342766243) (lf 11342766243)) (node (lf 15302459524) (lf 1144031966519083094) (lf 15302459524) (lf 15302459524)) (node (lf 136904835670185) (lf 8560181037701221892104) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 936845489248239752) (lf 3277145) (lf 122060555403356) (lf 936845489248239752)) (node (lf 11068532865974057410596) (lf 9150593952646429409308) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 1080978823360086160) (lf 1062947927477813256) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 1153054011597586640) (lf 8560181039900245147660) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 981886983952621714) (lf 774702708455473176) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 3825639461) (lf 8855392010868080934952) (lf 3825639461) (lf 3825639461)) (node (lf 139103322218715) (lf 10737836064) (lf 139103322218715) (lf 139103322218715)) (node (lf 8255266875) (lf 1062958370958917646) (lf 8255266875) (lf 8255266875))) (node (node (lf 10625756967207516225564) (lf 1080980468466057300) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 68723839311925) (lf 9298194936729743179822) (lf 68723839311925) (lf 68723839311925)) (node (lf 1153045214430625952) (lf 1062977067421630568) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 70926620958785) (lf 90170691190816) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 1188972293469052932) (lf 3359023) (lf 127555160834096) (lf 1188972293469052932)) (node (lf 57727112224777) (lf 6641539521041959993372) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912455614601) (lf 1144050658216755320) (lf 114912455614601) (lf 114912455614601)) (node (lf 1941613) (lf 9445795890026731372552) (lf 1941613) (lf 1941613))) (node (node (lf 10182981046451145162756) (lf 3539301) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 11879702695) (lf 6641602572536254922782) (lf 11879702695) (lf 11879702695)) (node (lf 6376054867) (lf 1044933529236733964) (lf 6376054867) (lf 6376054867)) (node (lf 2056419) (lf 8707908114877520871436) (lf 2056419) (lf 2056419))) (node (node (lf 51129505521677) (lf 109961767157790) (lf 51129505521677) (lf 51129505521677)) (node (lf 1466535) (lf 9372080988917983051816) (lf 1466535) (lf 1466535)) (node (lf 69825498701855) (lf 16577232932) (lf 69825498701855) (lf 69825498701855)) (node (lf 70926889492573) (lf 1153049056546455566) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 123708011454621) (lf 6346382606463792283672) (lf 123708011454621) (lf 123708011454621)) (node (lf 4228341791) (lf 1144024268595511348) (lf 4228341791) (lf 4228341791)) (node (lf 107598678076773038304280612) (lf 8117197971152999383048) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 141303956250817) (lf 8191291205416773091360) (lf 141303956250817) (lf 141303956250817))))) (node (node (node (node (lf 155655) (lf 3326217) (lf 8191147092427720228900) (lf 155655)) (node (lf 1351717) (lf 900812294651707416) (lf 1351717) (lf 1351717)) (node (lf 35737953509409) (lf 9298167921729048674362) (lf 35737953509409) (lf 35737953509409)) (node (lf 1108013067185963206) (lf 8191047997842755108872) (lf 1108013067185963206) (lf 1108013067185963206))) (node (node (lf 1155085) (lf 3506491) (lf 8560280150977884684358) (lf 1155085)) (node (lf 128104984289417) (lf 900814493943431196) (lf 128104984289417) (lf 128104984289417)) (node (lf 5436465223) (lf 9372063005305799114848) (lf 5436465223) (lf 5436465223)) (node (lf 139104127590573) (lf 7674566187574735667212) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 3825475609) (lf 3539315) (lf 3825475609) (lf 3825475609)) (node (lf 132503030849681) (lf 9371720700947792756776) (lf 132503030849681) (lf 132503030849681)) (node (lf 8120967193) (lf 129754385448974) (lf 8120967193) (lf 8120967193)) (node (lf 16443547861) (lf 999887084514967566) (lf 16443547861) (lf 16443547861))) (node (node (lf 34636831121423) (lf 1008901983707070510) (lf 34636831121423) (lf 34636831121423)) (node (lf 12953526453) (lf 1144024268058640428) (lf 12953526453) (lf 12953526453)) (node (lf 6510338081) (lf 999907980940656710) (lf 6510338081) (lf 6510338081)) (node (lf 2089087) (lf 1044919782925107226) (lf 2089087) (lf 2089087)))) (node (node (node (lf 2483101701) (lf 3293461) (lf 8707854084876131860516) (lf 2483101701)) (node (lf 125905424130181) (lf 8855247886883911794712) (lf 125905424130181) (lf 125905424130181)) (node (lf 1153027620231119024) (lf 9150666030031676768320) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 13282160193960349040680) (lf 7674638242969750470664) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 88520417976457) (lf 3162443) (lf 120960238452816) (lf 88520417976457)) (node (lf 128655344124066) (lf 963880281889751068) (lf 128655344124066) (lf 128655344124066)) (node (lf 184725470445649) (lf 806234502379896840) (lf 184725470445649) (lf 184725470445649)) (node (lf 70926083956785) (lf 7674638245168773726220) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 32437673631771) (lf 3441023) (lf 32437673631771) (lf 32437673631771)) (node (lf 1466419) (lf 8265006128515753967656) (lf 1466419) (lf 1466419)) (node (lf 14967070931) (lf 10335182874) (lf 14967070931) (lf 14967070931)) (node (lf 113643749955258445950943288) (lf 999895880608120846) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1318945) (lf 1116998270368809024) (lf 1318945) (lf 1318945)) (node (lf 35738222026805) (lf 7084360467899201519662) (lf 35738222026805) (lf 35738222026805)) (node (lf 123710025212065) (lf 999920075568562268) (lf 123710025212065) (lf 123710025212065)) (node (lf 70927023808577) (lf 8707863086577828479002) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 10134560903) (lf 3178789) (lf 8117504237917893689392) (lf 10134560903)) (node (lf 11745419427) (lf 8265096191712208519192) (lf 11745419427) (lf 11745419427)) (node (lf 12027736550504854511682) (lf 1144037464077221984) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 9150634525732254580904) (lf 8560226073697495678984) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1204243) (lf 3244381) (lf 129757136912476) (lf 1204243)) (node (lf 11611185293) (lf 9150611967044938924060) (lf 11611185293) (lf 11611185293)) (node (lf 102157552558725185994768402) (lf 9127780360) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1153054011328954544) (lf 8117504218126684389388) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 33537319477275) (lf 1008889889079164952) (lf 33537319477275) (lf 33537319477275)) (node (lf 134152768102578) (lf 9150593959243499175976) (lf 134152768102578) (lf 134152768102578)) (node (lf 139103322218709) (lf 806241101328810020) (lf 139103322218709) (lf 139103322218709)) (node (lf 16980598971) (lf 1044949469739221006) (lf 16980598971) (lf 16980598971))) (node (node (lf 88521357631633) (lf 1080987065535823968) (lf 88521357631633) (lf 88521357631633)) (node (lf 33538661785629) (lf 8855274923874838855732) (lf 33538661785629) (lf 33538661785629)) (node (lf 15504023779) (lf 15838576691) (lf 15504023779) (lf 15504023779)) (node (lf 141304359002353) (lf 8191147090228696973344) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 110512261111943) (lf 3211569) (lf 1044943972181000252) (lf 110512261111943)) (node (lf 89464347826477860678582308) (lf 9150296715071022415900) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 15638012041) (lf 9150548947436481200212) (lf 15638012041) (lf 15638012041)) (node (lf 68726792478765) (lf 990868890009583628) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 10182981059645553180676) (lf 3539303) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 26941189365801) (lf 8486313008707584557086) (lf 26941189365801) (lf 26941189365801)) (node (lf 122609976631495) (lf 9396215820) (lf 122609976631495) (lf 122609976631495)) (node (lf 1859763) (lf 140746884644876) (lf 1859763) (lf 1859763))) (node (node (lf 6241624093) (lf 810740301567524904) (lf 6241624093) (lf 6241624093)) (node (lf 2023615) (lf 7896017206044386557996) (lf 2023615) (lf 2023615)) (node (lf 140202833862871) (lf 936847140595564592) (lf 140202833862871) (lf 140202833862871)) (node (lf 68726792364093) (lf 720660606801412122) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 123708011454609) (lf 900805697581842456) (lf 123708011454609) (lf 123708011454609)) (node (lf 12953575611) (lf 9150593965840568942644) (lf 12953575611) (lf 12953575611)) (node (lf 15906709733) (lf 76974940848136) (lf 15906709733) (lf 15906709733)) (node (lf 9482770506747171569856) (lf 8191345248612301635616) (lf 9482770506747171569856) (lf 9482770506747171569856))))) (node (node (node (node (lf 548883) (lf 3260685) (lf 1062939679261163556) (lf 548883)) (node (lf 55528894308389) (lf 7084324427007554584600) (lf 55528894308389) (lf 55528894308389)) (node (lf 96718788228421268288241696) (lf 963880284305670208) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1108012517094375590) (lf 7674566185375712411656) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 9887652997285959254020) (lf 3350935) (lf 8560289158177139441734) (lf 9887652997285959254020)) (node (lf 8560081976655523119240) (lf 8264925057125391384604) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 5302181903) (lf 9150666049822886068324) (lf 5302181903) (lf 5302181903)) (node (lf 1135037413930598572) (lf 8707583855704349605900) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 466969) (lf 3424633) (lf 466969) (lf 466969)) (node (lf 106114751766673) (lf 9150368779262130241576) (lf 106114751766673) (lf 106114751766673)) (node (lf 1549304248956272664) (lf 1466382) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 1040503) (lf 1153009474127265806) (lf 1040503) (lf 1040503))) (node (node (lf 52228882915343) (lf 109963243552820) (lf 52228882915343) (lf 52228882915343)) (node (lf 12953526441) (lf 8855401020266358947884) (lf 12953526441) (lf 12953526441)) (node (lf 6510321745) (lf 13289021510) (lf 6510321745) (lf 6510321745)) (node (lf 141304358756543) (lf 8560181047596826542106) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 9463472261) (lf 3244315) (lf 9445732855025110859812) (lf 9463472261)) (node (lf 8412490009117514285188) (lf 8264979098121896673304) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1153027619828400288) (lf 9372062987713613070400) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 128108608659625) (lf 96766150443016) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 114909770817677) (lf 3211601) (lf 122059750096976) (lf 114909770817677)) (node (lf 59926672416805) (lf 1117002669220626460) (lf 59926672416805) (lf 59926672416805)) (node (lf 132506252353743) (lf 891811141637423112) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507057856689) (lf 96766418878476) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 102815008792731) (lf 1008923970718318603) (lf 102815008792731) (lf 102815008792731)) (node (lf 417811) (lf 9371810772940340330536) (lf 417811) (lf 417811)) (node (lf 16846119067) (lf 1112485875721568288) (lf 16846119067) (lf 16846119067)) (node (lf 9445854497302812360888) (lf 108856349261838) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 53328528793625) (lf 117661167124566) (lf 53328528793625) (lf 53328528793625)) (node (lf 33539064504365) (lf 7084387489496965791790) (lf 33539064504365) (lf 33539064504365)) (node (lf 141302345474257) (lf 14764925020) (lf 141302345474257) (lf 141302345474257)) (node (lf 70926889590897) (lf 129752707727386) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 13356032135) (lf 3309861) (lf 8191345257408394657840) (lf 13356032135)) (node (lf 15503515783) (lf 9150548914451132366872) (lf 15503515783) (lf 15503515783)) (node (lf 963883583378350214) (lf 1144039663100477540) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 7315742819) (lf 8707854069482969071624) (lf 7315742819) (lf 7315742819))) (node (node (lf 14161240211) (lf 3162463) (lf 9445777922907221852254) (lf 14161240211)) (node (lf 130304007577765) (lf 9372026939125384740892) (lf 130304007577765) (lf 130304007577765)) (node (lf 981902380739747986) (lf 806234502648332300) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 2023669) (lf 9445669791436188024844) (lf 2023669) (lf 2023669))) (node (node (lf 6241361947) (lf 783712106733486108) (lf 6241361947) (lf 6241361947)) (node (lf 466983) (lf 8855464068462118993960) (lf 466983) (lf 466983)) (node (lf 1135030266232520916) (lf 999897534573559844) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 16846250171) (lf 1062970465587003406) (lf 16846250171) (lf 16846250171))) (node (node (lf 123705863954585) (lf 1144040758854008934) (lf 123705863954585) (lf 123705863954585)) (node (lf 95509714830349899919622172) (lf 8855301945472603127860) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 15504007331) (lf 17180917811) (lf 15504007331) (lf 15504007331)) (node (lf 141304358969569) (lf 990879885126238240) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 110511187435657) (lf 3391797) (lf 14764703804) (lf 110511187435657)) (node (lf 89464347826477860678565896) (lf 6862945485923151052828) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 745551) (lf 8412724221582542372950) (lf 745551) (lf 745551)) (node (lf 13429788193594314408036) (lf 9395355660) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 10268893331) (lf 3441003) (lf 10268893331) (lf 10268893331)) (node (lf 62126769446959) (lf 963880282023968798) (lf 62126769446959) (lf 62126769446959)) (node (lf 1108003719927611542) (lf 135800423710734) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8121131109) (lf 891797393312530446) (lf 8121131109) (lf 8121131109))) (node (node (lf 121506572230797) (lf 1008898685172187176) (lf 121506572230797) (lf 121506572230797)) (node (lf 9076653869361316282518) (lf 9297969755648862617644) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 8265145767599913156766) (lf 11811577904) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 114852675792886373586534460) (lf 7674584209669826576410) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 8265006124671624773776) (lf 9150287705672744402968) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 12819325103) (lf 9298239976024551850036) (lf 12819325103) (lf 12819325103)) (node (lf 15638241445) (lf 792708304429236232) (lf 15638241445) (lf 15638241445)) (node (lf 3162371) (lf 8560289137286418513952) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1335429) (lf 3211535) (lf 8191246171619522560036) (lf 1335429)) (node (lf 88255274414891845003001860) (lf 8855211858086892765208) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 106115691323553) (lf 1144024269400817728) (lf 106115691323553) (lf 106115691323553)) (node (lf 57731273498665) (lf 738665109706276872) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 85771571798148) (lf 3473729) (lf 127556637229126) (lf 85771571798148)) (node (lf 12550791341) (lf 8855247889082935050268) (lf 12550791341) (lf 12550791341)) (node (lf 14966972615) (lf 9372063014101892137072) (lf 14966972615) (lf 14966972615)) (node (lf 62129722695761) (lf 738667308729532428) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 828750302635278472) (lf 3187075) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 132504104607913) (lf 8264952085320225423400) (lf 132504104607913) (lf 132504104607913)) (node (lf 6241869907) (lf 806234503587856410) (lf 6241869907) (lf 6241869907)) (node (lf 2089207) (lf 936838887815544846) (lf 2089207) (lf 2089207))) (node (node (lf 122606352326811) (lf 1135006071808557108) (lf 122606352326811) (lf 122606352326811)) (node (lf 16711622825) (lf 9371954890327439704108) (lf 16711622825) (lf 16711622825)) (node (lf 53332555735073) (lf 999913478498795600) (lf 53332555735073) (lf 53332555735073)) (node (lf 1153061708849987774) (lf 8117504225823265783834) (lf 1153061708849987774) (lf 1153061708849987774)))) (node (node (node (lf 1155205) (lf 3490079) (lf 1062946276330930224) (lf 1155205)) (node (lf 3154452519) (lf 8855301930079440338968) (lf 3154452519) (lf 3154452519)) (node (lf 15369576581) (lf 1008923977697722454) (lf 15369576581) (lf 15369576581)) (node (lf 132506789388489) (lf 9127297032) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 114910844559497) (lf 3342673) (lf 129756331606096) (lf 114910844559497)) (node (lf 33538124849165) (lf 8265105201110486532124) (lf 33538124849165) (lf 33538124849165)) (node (lf 132505178546321) (lf 999897532694511624) (lf 132505178546321) (lf 132505178546321)) (node (lf 141303419314385) (lf 9395732492) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 837756402579759250) (lf 1135030259721961539) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1466515) (lf 1035937876733116456) (lf 1466515) (lf 1466515)) (node (lf 12839492374438441861148) (lf 990890335050367008) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2056315) (lf 936857579513495566) (lf 2056315) (lf 2056315))) (node (node (lf 53330676293661) (lf 136352864796792) (lf 53330676293661) (lf 53330676293661)) (node (lf 68723570860077) (lf 9298023799943902789678) (lf 68723570860077) (lf 68723570860077)) (node (lf 1153045214564942032) (lf 14898937907) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 70926889525313) (lf 7674584212968361459744) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 9740061028098481635332) (lf 3424553) (lf 8560289146082511536176) (lf 9740061028098481635332)) (node (lf 26940786647049) (lf 9150593950447406153752) (lf 26940786647049) (lf 26940786647049)) (node (lf 14027399367) (lf 1117024662405972080) (lf 14027399367) (lf 14027399367)) (node (lf 16846266603) (lf 122054918258696) (lf 16846266603) (lf 16846266603))) (node (node (lf 5704491033) (lf 3318163) (lf 140753058660456) (lf 5704491033)) (node (lf 1433647) (lf 6420223629252828135454) (lf 1433647) (lf 1433647)) (node (lf 14832804051) (lf 98415686418444) (lf 14832804051) (lf 14832804051)) (node (lf 2007219) (lf 8560289126291302236172) (lf 2007219) (lf 2007219))) (node (node (lf 2214830093) (lf 1008892088102420508) (lf 2214830093) (lf 2214830093)) (node (lf 1515687) (lf 9150666016837537234984) (lf 1515687) (lf 1515687)) (node (lf 1135030266232471708) (lf 1062939679999754276) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 70926889607261) (lf 1062971565098647566) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 106113677893785) (lf 1135043455203901560) (lf 106113677893785) (lf 106113677893785)) (node (lf 4362592315) (lf 963880283500363828) (lf 4362592315) (lf 4362592315)) (node (lf 57731139264549) (lf 6051162634893771505672) (lf 57731139264549) (lf 57731139264549)) (node (lf 141304224751841) (lf 7674737335355692335136) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 7379382255801213173892) (lf 3359031) (lf 17180917820) (lf 7379382255801213173892)) (node (lf 128104984289447) (lf 8264898035527627112476) (lf 128104984289447) (lf 128104984289447)) (node (lf 876611) (lf 9150666042126304673878) (lf 876611) (lf 876611)) (node (lf 13429788193594314358828) (lf 8117261023746805940236) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 10671546515) (lf 3260781) (lf 10671546515) (lf 10671546515)) (node (lf 11216124835161333678124) (lf 9150593953745941037086) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 8120885333) (lf 12012978190) (lf 8120885333) (lf 8120885333)) (node (lf 7852564533) (lf 1062934181702746126) (lf 7852564533) (lf 7852564533))) (node (node (lf 120957017759898) (lf 1116985076229275688) (lf 120957017759898) (lf 120957017759898)) (node (lf 8120639541) (lf 8265006130714777223212) (lf 8120639541) (lf 8120639541)) (node (lf 9371950412022486253726) (lf 129754385449020) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 141304224653533) (lf 7305703371390492999706) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 2617548835) (lf 6862900447727854010392) (lf 2617548835) (lf 2617548835)) (node (lf 17114325167) (lf 9150449853951027707962) (lf 17114325167) (lf 17114325167)) (node (lf 16443547813) (lf 999873890375286792) (lf 16443547813) (lf 16443547813)) (node (lf 3326211) (lf 8707908125872637149216) (lf 3326211) (lf 3326211)))))) (node (node (node (node (node (lf 155653) (lf 3227913) (lf 7305703376888051138596) (lf 155653)) (node (lf 15235063971) (lf 9150296712871999160344) (lf 15235063971) (lf 15235063971)) (node (lf 35738221944865) (lf 8486511182484352008250) (lf 35738221944865) (lf 35738221944865)) (node (lf 13208400238713586335782) (lf 6493947543058389352456) (lf 13208400238713586335782) (lf 13208400238713586335782))) (node (node (lf 106507) (lf 3211577) (lf 114362497499206) (lf 106507)) (node (lf 128105521160357) (lf 6420241642551826022428) (lf 128105521160357) (lf 128105521160357)) (node (lf 1925339) (lf 9298240000213807661152) (lf 1925339) (lf 1925339)) (node (lf 139104396091621) (lf 6493974566855176880140) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1253401) (lf 3482023) (lf 1253401) (lf 1253401)) (node (lf 132503030849705) (lf 8412490009113151242280) (lf 132503030849705) (lf 132503030849705)) (node (lf 8120967253) (lf 127555362160654) (lf 8120967253) (lf 8120967253)) (node (lf 16980549861) (lf 87964957016078) (lf 16980549861) (lf 16980549861))) (node (node (lf 18144022454287) (lf 1116987275252531244) (lf 18144022454287) (lf 18144022454287)) (node (lf 8120639529) (lf 1080973873275338796) (lf 8120639529) (lf 8120639529)) (node (lf 53332690051105) (lf 936857586157355078) (lf 53332690051105) (lf 53332690051105)) (node (lf 1153060609606910172) (lf 96767358402586) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 1089541) (lf 3195157) (lf 8707800041680603316260) (lf 1089541)) (node (lf 99517413531813) (lf 900818891721572376) (lf 99517413531813) (lf 99517413531813)) (node (lf 141300197695649) (lf 9298167925027583557696) (lf 141300197695649) (lf 141300197695649)) (node (lf 62129454227497) (lf 8707601867903835865096) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 9961593097067773902854) (lf 3227975) (lf 8191345275000580702288) (lf 9961593097067773902854)) (node (lf 128654538801314) (lf 8265006121918684200988) (lf 128654538801314) (lf 128654538801314)) (node (lf 184725470322766) (lf 98415417606152) (lf 184725470322766) (lf 184725470322766)) (node (lf 70926084153425) (lf 90169349013516) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 101165808427144) (lf 3539325) (lf 101165808427144) (lf 101165808427144)) (node (lf 8855234388183685070992) (lf 7084387486198430908456) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14832853203) (lf 999897533902471194) (lf 14832853203) (lf 14832853203)) (node (lf 8658034793) (lf 891809487940616206) (lf 8658034793) (lf 8658034793))) (node (node (lf 8191210140627843104918) (lf 963875883037933632) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12819325083) (lf 9372026947921477763116) (lf 12819325083) (lf 12819325083)) (node (lf 70925010214945) (lf 13959618640) (lf 70925010214945) (lf 70925010214945)) (node (lf 70927023841345) (lf 8707854079378573721626) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 1543626759) (lf 3326241) (lf 8560181059691454447664) (lf 1543626759)) (node (lf 11745435815) (lf 1135017067461705752) (lf 11745435815) (lf 11745435815)) (node (lf 125358554284164) (lf 1080987069293920352) (lf 125358554284164) (lf 125358554284164)) (node (lf 9150666052579048063176) (lf 108860778528776) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 936845490254913676) (lf 3293529) (lf 9445732885811436437596) (lf 936845490254913676)) (node (lf 11879686309) (lf 9298167905236374257692) (lf 11879686309) (lf 11879686309)) (node (lf 1080987069898670224) (lf 1062924286836965384) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1153054011597586608) (lf 8707754992490189996044) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 1286173) (lf 810731505474502680) (lf 1286173) (lf 1286173)) (node (lf 4094074917) (lf 8855401018067335692328) (lf 4094074917) (lf 4094074917)) (node (lf 123709890977949) (lf 12013797408) (lf 123709890977949) (lf 123709890977949)) (node (lf 17114833147) (lf 13288128526) (lf 17114833147) (lf 17114833147))) (node (node (lf 10625756967207516225560) (lf 1135023663994601556) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 35738221912093) (lf 9298276001523035996206) (lf 35738221912093) (lf 35738221912093)) (node (lf 6913040483) (lf 15570108467) (lf 6913040483) (lf 6913040483)) (node (lf 70926084087873) (lf 9445471644047699640352) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 84122371432583) (lf 3440943) (lf 129754184122416) (lf 84122371432583)) (node (lf 57728186064937) (lf 900806797361922076) (lf 57728186064937) (lf 57728186064937)) (node (lf 128106595147913) (lf 1144052857240010876) (lf 128106595147913) (lf 128106595147913)) (node (lf 62129722712165) (lf 140746616209416) (lf 62129722712165) (lf 62129722712165))) (node (node (lf 10182981059645553180690) (lf 3408231) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 12819243183) (lf 8855211861385427648542) (lf 12819243183) (lf 12819243183)) (node (lf 5839151175) (lf 1062947927746248716) (lf 5839151175) (lf 5839151175)) (node (lf 2056403) (lf 127552744914956) (lf 2056403) (lf 2056403))) (node (node (lf 51131384602653) (lf 1008893187614048286) (lf 51131384602653) (lf 51131384602653)) (node (lf 1466519) (lf 6862999537914772619308) (lf 1466519) (lf 1466519)) (node (lf 69825364418591) (lf 98418102337584) (lf 69825364418591) (lf 69825364418591)) (node (lf 70926889492541) (lf 15838576654) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 106113677861009) (lf 6641530511643681980440) (lf 106113677861009) (lf 106113677861009)) (node (lf 8523341883) (lf 8855401024664405458996) (lf 8523341883) (lf 8523341883)) (node (lf 15638241507) (lf 8190984947447971807240) (lf 15638241507) (lf 15638241507)) (node (lf 141303419248833) (lf 8560226086891635212320) (lf 141303419248833) (lf 141303419248833))))) (node (node (node (node (lf 286727) (lf 3178765) (lf 8707655926492527198244) (lf 286727)) (node (lf 55528357404707) (lf 8264898033328603856920) (lf 55528357404707) (lf 55528357404707)) (node (lf 70922862469153) (lf 9150620990736868098106) (lf 70922862469153) (lf 70922862469153)) (node (lf 1108013067185963174) (lf 8559982879317617229832) (lf 1108013067185963174) (lf 1108013067185963174))) (node (node (lf 1206980094170578948) (lf 3195197) (lf 8707854103567829532742) (lf 1206980094170578948)) (node (lf 128105521160329) (lf 8855211860285916020764) (lf 128105521160329) (lf 128105521160329)) (node (lf 6376005711) (lf 9372081019704308629600) (lf 6376005711) (lf 6376005711)) (node (lf 1135039063399416036) (lf 8117288045344570212364) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 270361) (lf 3252619) (lf 270361) (lf 270361)) (node (lf 106114751766697) (lf 6641611585233067819048) (lf 106114751766697) (lf 106114751766697)) (node (lf 1549304248956272724) (lf 129750358917134) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 16443547829) (lf 1044923081459761166) (lf 16443547829) (lf 16443547829))) (node (node (lf 52229017165839) (lf 1080959577745129518) (lf 52229017165839) (lf 52229017165839)) (node (lf 12416622761) (lf 8265096202707324796972) (lf 12416622761) (lf 12416622761)) (node (lf 70925010329681) (lf 1044943977214443590) (lf 70925010329681) (lf 70925010329681)) (node (lf 14093889002893577470014) (lf 10335256602) (lf 14093889002893577470014) (lf 14093889002893577470014)))) (node (node (node (lf 106501) (lf 3326229) (lf 120957285662756) (lf 106501)) (node (lf 125906229502117) (lf 9297969744653746339864) (lf 125906229502117) (lf 125906229502117)) (node (lf 1153027620231119008) (lf 9298239982621621616704) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 13282196226605860028456) (lf 8117360100739585015816) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 97316510998665) (lf 3195211) (lf 9445723872015111913552) (lf 97316510998665)) (node (lf 1417261) (lf 1008916278163537948) (lf 1417261) (lf 1417261)) (node (lf 123709085573321) (lf 806241099449761800) (lf 123709085573321) (lf 123709085573321)) (node (lf 13577380161132188991536) (lf 8191147079233580695564) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 85231410240267290920763402) (lf 3277185) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 434227) (lf 8855301938875533361192) (lf 434227) (lf 434227)) (node (lf 16846151899) (lf 12013748250) (lf 16846151899) (lf 16846151899)) (node (lf 141303956283625) (lf 1044931877552914446) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 18144022470681) (lf 1135012668878323776) (lf 18144022470681) (lf 18144022470681)) (node (lf 35738222026797) (lf 8486313017503677579310) (lf 35738222026797) (lf 35738222026797)) (node (lf 141302345490641) (lf 1044956071842349148) (lf 141302345490641) (lf 141302345490641)) (node (lf 70927023743073) (lf 122056126218266) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 11208302727) (lf 3195173) (lf 8560226095687728234544) (lf 11208302727)) (node (lf 15503515811) (lf 9150539907251877609496) (lf 15503515811) (lf 15503515811)) (node (lf 12027664488512300269574) (lf 1035953272043389028) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 9150666052579047833768) (lf 114358336749576) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 221203) (lf 3277149) (lf 140752253354076) (lf 221203)) (node (lf 15906218149) (lf 9298194926834138529820) (lf 15906218149) (lf 15906218149)) (node (lf 14430150867) (lf 16577003528) (lf 14430150867) (lf 14430150867)) (node (lf 9445818463007429755056) (lf 8560226075896518934540) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 51129505521691) (lf 1080947483117223960) (lf 51129505521691) (lf 51129505521691)) (node (lf 1098979476296319140) (lf 9298167911833444024360) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 123709890928797) (lf 98417297031204) (lf 123709890928797) (lf 123709890928797)) (node (lf 17114816747) (lf 13959299086) (lf 17114816747) (lf 17114816747))) (node (node (lf 106113677910173) (lf 1117015862554853472) (lf 106113677910173) (lf 106113677910173)) (node (lf 68723570810925) (lf 9150422829054728552500) (lf 68723570810925) (lf 68723570810925)) (node (lf 15772459235) (lf 15839158380) (lf 15772459235) (lf 15772459235)) (node (lf 141304359002337) (lf 8560081971703559094304) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 84122371432581) (lf 3244337) (lf 13288128572) (lf 84122371432581)) (node (lf 89464347790445215167578120) (lf 6346436651858344083484) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 128107132035209) (lf 8855446078252865290324) (lf 128107132035209) (lf 128107132035209)) (node (lf 68727060930661) (lf 999876089398542348) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 2080579607) (lf 3211625) (lf 2080579607) (lf 2080579607)) (node (lf 35737416622125) (lf 9150395795362336374814) (lf 35737416622125) (lf 35737416622125)) (node (lf 122609976533143) (lf 16577036300) (lf 122609976533143) (lf 122609976533143)) (node (lf 1728691) (lf 738675003700232206) (lf 1728691) (lf 1728691))) (node (node (lf 51131384569869) (lf 864783497096069160) (lf 51131384569869) (lf 51131384569869)) (node (lf 1368215) (lf 8264952087519248678956) (lf 1368215) (lf 1368215)) (node (lf 123710025162911) (lf 1112503468981616688) (lf 123710025162911) (lf 123710025162911)) (node (lf 114852675792889672658419772) (lf 8117288053041151606810) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 7084274890716363292816) (lf 7895909108658213191704) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 12953575599) (lf 9298167918430513791028) (lf 12953575599) (lf 12953575599)) (node (lf 130307766132901) (lf 9445363544462503018504) (lf 130307766132901) (lf 130307766132901)) (node (lf 9482770506746634698944) (lf 8707854082677108604960) (lf 9482770506746634698944) (lf 9482770506746634698944))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293453) (lf 11006345252) (lf 77978150488493595035746308)) (node (lf 88253503491431971867082756) (lf 7822194189957278826520) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 96718788228421268288176160) (lf 1008916280579457088) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1908841) (lf 8191075019440519381000) (lf 1908841) (lf 1908841))) (node (node (lf 86321394720901) (lf 3375425) (lf 8707863110767084290118) (lf 86321394720901)) (node (lf 8560118005452542083208) (lf 8855220867485170778140) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 6375989263) (lf 9298240002412830916708) (lf 6375989263) (lf 6375989263)) (node (lf 1135039063399366828) (lf 87970325725196) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 2214797321) (lf 3449251) (lf 2214797321) (lf 2214797321)) (node (lf 132504104607917) (lf 9297942731852075089960) (lf 132504104607917) (lf 132504104607917)) (node (lf 1549304248956256280) (lf 2023438) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 974951) (lf 792723697592205326) (lf 974951) (lf 974951))) (node (node (lf 86441664369572614550798358) (lf 963869285968166964) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12953526425) (lf 8855446056262632734764) (lf 12953526425) (lf 12953526425)) (node (lf 8657838173) (lf 16577511494) (lf 8657838173) (lf 8657838173)) (node (lf 140204578693311) (lf 8707755000186771390490) (lf 140204578693311) (lf 140204578693311)))) (node (node (node (lf 11074084997) (lf 3277083) (lf 127554355527716) (lf 11074084997)) (node (lf 8412526037914533249156) (lf 8486340027006813945880) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 581699) (lf 9372081002112122585152) (lf 581699) (lf 581699)) (node (lf 132506789404873) (lf 891787497708158984) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 114910844559501) (lf 3244369) (lf 9445732879214366670928) (lf 114910844559501)) (node (lf 33538393350157) (lf 1144024266984898588) (lf 33538393350157) (lf 33538393350157)) (node (lf 123709085573265) (lf 936847137911209992) (lf 123709085573265) (lf 123709085573265)) (node (lf 141303419347153) (lf 891789696731414540) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 120407194837147) (lf 1080987063388209163) (lf 120407194837147) (lf 120407194837147)) (node (lf 1482931) (lf 963880282695057448) (lf 1482931) (lf 1482931)) (node (lf 1810525) (lf 135800423940128) (lf 1810525) (lf 1810525)) (node (lf 1153058410315284664) (lf 120952453562382) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 53330676293663) (lf 123158725263456) (lf 53330676293663) (lf 53330676293663)) (node (lf 33539064504349) (lf 9150422825756193669166) (lf 33539064504349) (lf 33539064504349)) (node (lf 123709890896033) (lf 16577691740) (lf 123709890896033) (lf 123709890896033)) (node (lf 70926889590881) (lf 140747824168986) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 891803995751907463) (lf 3326245) (lf 8560280138883256778800) (lf 891803995751907463)) (node (lf 1384489) (lf 8412724187497681911832) (lf 1384489) (lf 1384489)) (node (lf 1035941177416278150) (lf 1080990367828803686) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 8255283307) (lf 120955406614536) (lf 8255283307) (lf 8255283307))) (node (node (lf 945853788618670227) (lf 3211615) (lf 129757271130206) (lf 945853788618670227)) (node (lf 130304007577741) (lf 9298275991627431346204) (lf 130304007577741) (lf 130304007577741)) (node (lf 1744981) (lf 792710503654096908) (lf 1744981) (lf 1744981)) (node (lf 2056437) (lf 8191345237617185357836) (lf 2056437) (lf 2056437))) (node (node (lf 33537051025421) (lf 864776900026302492) (lf 33537051025421) (lf 33537051025421)) (node (lf 93696104730989123072213014) (lf 9150611973642008690728) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1008927827197329564) (lf 1044933530847346724) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 16846119099) (lf 14764703758) (lf 16846119099) (lf 16846119099))) (node (node (lf 106113677910161) (lf 1117024658647875696) (lf 106113677910161) (lf 106113677910161)) (node (lf 95509714816837451367415836) (lf 9150449850652492824628) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 15772442787) (lf 17181335680) (lf 15772442787) (lf 15772442787)) (node (lf 141304358969537) (lf 999887084515196960) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 110512261177481) (lf 3424565) (lf 14898937916) (lf 110512261177481)) (node (lf 92919941079177) (lf 7084306414808068325404) (lf 92919941079177) (lf 92919941079177)) (node (lf 876623) (lf 8855446079352376918102) (lf 876623) (lf 876623)) (node (lf 13429734148749317144620) (lf 1152998479010840588) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 10671562903) (lf 3539307) (lf 10671562903) (lf 10671562903)) (node (lf 35737416605737) (lf 1144024267119116318) (lf 35737416605737) (lf 35737416605737)) (node (lf 1108007568553853078) (lf 98417296834574) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8121131061) (lf 936833390257324046) (lf 8121131061) (lf 8121131061))) (node (node (lf 121506840682637) (lf 1026913083681701928) (lf 121506840682637) (lf 121506840682637)) (node (lf 1515577) (lf 7084387488397454164012) (lf 1515577) (lf 1515577)) (node (lf 9371954918371161194654) (lf 12013928496) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 141304224768221) (lf 8117306067439661121562) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 8265006124671624741008) (lf 9297861658262689251352) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 12819325087) (lf 9298276004821570879540) (lf 12819325087) (lf 12819325087)) (node (lf 16443613413) (lf 74770817335304) (lf 16443613413) (lf 16443613413)) (node (lf 3195139) (lf 8707863089876363362336) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1204359) (lf 3244303) (lf 8707755005684329529380) (lf 1204359)) (node (lf 88255274414894044026257412) (lf 9150359763266782461976) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 141300197744817) (lf 8855401031261475225664) (lf 141300197744817) (lf 141300197744817)) (node (lf 66528037642343) (lf 7305649318299359805448) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 94567664820356) (lf 3522881) (lf 9445777909713082318918) (lf 94567664820356)) (node (lf 15772016813) (lf 9150395794262824747036) (lf 15772016813) (lf 15772016813)) (node (lf 122059751022790) (lf 9372081028500401651824) (lf 122059751022790) (lf 122059751022790)) (node (lf 62129722695729) (lf 7305649320498383061004) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 87971199107208) (lf 3219847) (lf 87971199107208) (lf 87971199107208)) (node (lf 132503030800529) (lf 8486313014205142695976) (lf 132503030800529) (lf 132503030800529)) (node (lf 8255152219) (lf 98416625942554) (lf 8255152219) (lf 8255152219)) (node (lf 2023655) (lf 990882084149297166) (lf 2023655) (lf 2023655))) (node (node (lf 122606352326807) (lf 864793392700719162) (lf 122606352326807) (lf 122606352326807)) (node (lf 16711622809) (lf 8486529189186280128556) (lf 16711622809) (lf 16711622809)) (node (lf 70925010313249) (lf 1044949474772582480) (lf 70925010313249) (lf 70925010313249)) (node (lf 1148555360443547838) (lf 8191291202118238208026) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 1351813) (lf 3178785) (lf 11811651632) (lf 1351813)) (node (lf 6912548903) (lf 963880281621315608) (lf 6912548903) (lf 6912548903)) (node (lf 15369674885) (lf 1035945575461994582) (lf 15369674885) (lf 15369674885)) (node (lf 132506789388457) (lf 7674737322161552801800) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 114910844690577) (lf 3227987) (lf 140751448047696) (lf 114910844690577)) (node (lf 59927477723173) (lf 8855401011470265925660) (lf 59927477723173) (lf 59927477723173)) (node (lf 132506252353681) (lf 1044933528968298504) (lf 132506252353681) (lf 132506252353681)) (node (lf 141303419314353) (lf 7674737324360576057356) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 981871590655615122) (lf 702645114417414168) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1482805) (lf 1080973873006903336) (lf 1482805) (lf 1482805)) (node (lf 12839492372788973043740) (lf 999897534305124384) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 8389615723) (lf 990900775847247886) (lf 8389615723) (lf 8389615723))) (node (node (lf 10625612834976808796184) (lf 138551888052348) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 68723570860061) (lf 1144024268192858158) (lf 68723570860061) (lf 68723570860061)) (node (lf 1013431976714698912) (lf 14899634270) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 70926889394241) (lf 8117306070738196004896) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 1188963496369373188) (lf 3457321) (lf 8707863098672456384560) (lf 1188963496369373188)) (node (lf 57727649128485) (lf 9298194924635115274264) (lf 57727649128485) (lf 57727649128485)) (node (lf 15638012103) (lf 1135039060915486832) (lf 15638012103) (lf 15638012103)) (node (lf 1941739) (lf 8707908112678497615880) (lf 1941739) (lf 1941739))) (node (node (lf 5704687641) (lf 3342687) (lf 140753327095916) (lf 5704687641)) (node (lf 26941189316623) (lf 7084306415907579953182) (lf 26941189316623) (lf 26941189316623)) (node (lf 16443482325) (lf 1112497969007476748) (lf 16443482325) (lf 16443482325)) (node (lf 2023651) (lf 8707863078881247084556) (lf 2023651) (lf 2023651))) (node (node (lf 4093911069) (lf 1080949682140479516) (lf 4093911069) (lf 4093911069)) (node (lf 1515671) (lf 9298239969427482083368) (lf 1515671) (lf 1515671)) (node (lf 1826911) (lf 1112518861339328548) (lf 1826911) (lf 1826911)) (node (lf 68727732019293) (lf 14898937870) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 123705863938201) (lf 1144050654458658936) (lf 123705863938201) (lf 123705863938201)) (node (lf 4362592303) (lf 1008916279774150708) (lf 4362592303) (lf 4362592303)) (node (lf 59930430971941) (lf 630578718649188360) (lf 59930430971941) (lf 59930430971941)) (node (lf 141304224751809) (lf 8707755003485306273824) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 7379454313395251101828) (lf 3408183) (lf 8117504250012521594950) (lf 7379454313395251101828)) (node (lf 128104447402121) (lf 8412471988117571960860) (lf 128104447402121) (lf 128104447402121)) (node (lf 876635) (lf 9298239994716249522262) (lf 876635) (lf 876635)) (node (lf 132507057873125) (lf 8191048000041778364428) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 14429642899) (lf 3309933) (lf 14429642899) (lf 14429642899)) (node (lf 11216124835161333661736) (lf 6641602578033813061672) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 5839167513) (lf 108863664209934) (lf 5839167513) (lf 5839167513)) (node (lf 16980582645) (lf 10334978062) (lf 16980582645) (lf 16980582645))) (node (node (lf 990879889489084556) (lf 864785696119324716) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 4362543145) (lf 8855301941074556616748) (lf 4362543145) (lf 4362543145)) (node (lf 1843297) (lf 491571) (lf 1843297) (lf 1843297)) (node (lf 139104664527069) (lf 7674638252865355120666) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 6644080675) (lf 7084261376612771282968) (lf 6644080675) (lf 6644080675)) (node (lf 17114325151) (lf 9298023806540972556346) (lf 17114325151) (lf 17114325151)) (node (lf 9003074085041039229092) (lf 1044909887320080392) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3547567) (lf 127554087092256) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 286725) (lf 3260681) (lf 7674638258362913259556) (lf 286725)) (node (lf 1368227) (lf 9297870665461944008728) (lf 1368227) (lf 1368227)) (node (lf 70922862567473) (lf 8855446063959214129210) (lf 70922862567473) (lf 70922862567473)) (node (lf 128108608643271) (lf 693629113432489992) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 122891) (lf 3359035) (lf 9445669823322025230406) (lf 122891)) (node (lf 128104447385737) (lf 6641602571436743295004) (lf 128104447385737) (lf 128104447385737)) (node (lf 15705260238) (lf 9372026976508780085344) (lf 15705260238) (lf 15705260238)) (node (lf 132507057823917) (lf 720652910220017676) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1677910025) (lf 3359091) (lf 1677910025) (lf 1677910025)) (node (lf 106114751783057) (lf 8855211866882985787432) (lf 106114751783057) (lf 106114751783057)) (node (lf 6510256153) (lf 135805256138766) (lf 6510256153) (lf 6510256153)) (node (lf 16980549845) (lf 891800691847462926) (lf 16980549845) (lf 16980549845))) (node (node (lf 52229017165851) (lf 1135001673762045996) (lf 52229017165851) (lf 52229017165851)) (node (lf 8120639513) (lf 1117002670294368300) (lf 8120639513) (lf 8120639513)) (node (lf 6510338129) (lf 1112503470458011718) (lf 6510338129) (lf 6510338129)) (node (lf 1139548161054703836) (lf 891797393312808986) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 872488965) (lf 3227925) (lf 114360215797796) (lf 872488965)) (node (lf 125905692598437) (lf 8264952076524132401176) (lf 125905692598437) (lf 125905692598437)) (node (lf 141300197630113) (lf 9371954901322555981888) (lf 141300197630113) (lf 141300197630113)) (node (lf 66527500738601) (lf 90169080578056) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 9961593105863866925062) (lf 3260743) (lf 8560280156475442823248) (lf 9961593105863866925062)) (node (lf 128655344124076) (lf 8855301932278463594524) (lf 128655344124076) (lf 128655344124076)) (node (lf 1513271053890756686) (lf 806229004821676040) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 70926084153393) (lf 792710504258076684) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 1269787) (lf 3359103) (lf 1269787) (lf 1269787)) (node (lf 8855301943827497287824) (lf 8855274917277769089064) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 16846135515) (lf 1044933530176258074) (lf 16846135515) (lf 16846135515)) (node (lf 8658034745) (lf 936845484885409806) (lf 8658034745) (lf 8658034745))) (node (node (lf 999903581619609754) (lf 1008911879311720512) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 16845856923) (lf 9372062976718496792620) (lf 16845856923) (lf 16845856923)) (node (lf 123710025212113) (lf 16577593424) (lf 123710025212113) (lf 123710025212113)) (node (lf 70927023808625) (lf 120956614574106) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 2617368583) (lf 3457315) (lf 8707755012281399296048) (lf 2617368583)) (node (lf 11342766215) (lf 1144024266716463128) (lf 11342766215) (lf 11342766215)) (node (lf 15302557828) (lf 1117015866312949856) (lf 15302557828) (lf 15302557828)) (node (lf 9150666052579048063144) (lf 9445624753240890982408) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 936845490254913672) (lf 3178845) (lf 8707908158857985982556) (lf 936845490254913672)) (node (lf 11879686285) (lf 9371954881531346681884) (lf 11879686285) (lf 11879686285)) (node (lf 1080987069898621072) (lf 9127223304) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 1085497268139327664) (lf 108861046964236) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 2214830107) (lf 864774701003046936) (lf 2214830107) (lf 2214830107)) (node (lf 93091568025198314593337380) (lf 8486511172588747358248) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 139103053766869) (lf 16577200160) (lf 139103053766869) (lf 139103053766869)) (node (lf 16980599019) (lf 1153030364848504846) (lf 16980599019) (lf 16980599019))) (node (node (lf 10625756967207516209176) (lf 1080981567977685078) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 68723839311917) (lf 7084387492795500675124) (lf 68723839311917) (lf 68723839311917)) (node (lf 7181492323) (lf 15570722920) (lf 7181492323) (lf 7181492323)) (node (lf 116061638501487749844697152) (lf 7674638256163890004000) (lf 116061638501487749844697152) (lf 116061638501487749844697152)))) (node (node (node (lf 110510650499207) (lf 3506479) (lf 140749300564016) (lf 110510650499207)) (node (lf 57727649128457) (lf 8264852999531353325596) (lf 57727649128457) (lf 57727649128457)) (node (lf 15638077641) (lf 8265105231896812109908) (lf 15638077641) (lf 15638077641)) (node (lf 68727060930667) (lf 738667307118739468) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 10182981059645284696068) (lf 3424615) (lf 10182981059645284696068) (lf 10182981059645284696068)) (node (lf 104465417232550) (lf 7084333437505344225310) (lf 104465417232550) (lf 104465417232550)) (node (lf 6376054855) (lf 9395658764) (lf 6376054855) (lf 6376054855)) (node (lf 2056371) (lf 9445777877827245113356) (lf 2056371) (lf 2056371))) (node (node (lf 4093878285) (lf 1080950781652107294) (lf 4093878285) (lf 4093878285)) (node (lf 1564839) (lf 7084360466799689891884) (lf 1564839) (lf 1564839)) (node (lf 105784551419033653416149022) (lf 891811144321777712) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 70926889361469) (lf 1153051255569743886) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 123705863905425) (lf 6862891440528599253016) (lf 123705863905425) (lf 123705863905425)) (node (lf 4228243487) (lf 9298122882434240004148) (lf 4228243487) (lf 4228243487)) (node (lf 15906676963) (lf 8559919828922833928200) (lf 15906676963) (lf 15906676963)) (node (lf 9482770506747171700960) (lf 114359947362336) (lf 9482770506747171700960) (lf 9482770506747171700960))))) (node (node (node (node (lf 548871) (lf 3195149) (lf 96768029491236) (lf 548871)) (node (lf 55528894275619) (lf 8855193843688383250456) (lf 55528894275619) (lf 55528894275619)) (node (lf 96716463925156082222497824) (lf 9150666026733141884986) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 9076843046387410583718) (lf 8707556831907562078216) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1206988890263601156) (lf 3277117) (lf 120959567364166) (lf 1206988890263601156)) (node (lf 6789194545579406164104) (lf 9150359765465805717532) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 5436465167) (lf 8855473108646722584676) (lf 5436465167) (lf 5436465167)) (node (lf 1080994218402152620) (lf 8191075021639542636556) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 3825410057) (lf 3375481) (lf 3825410057) (lf 3825410057)) (node (lf 97318390276241) (lf 7084333443002902364200) (lf 97318390276241) (lf 97318390276241)) (node (lf 1549291054145634328) (lf 135805524606990) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 16443416757) (lf 1062937480237678606) (lf 16443416757) (lf 16443416757))) (node (node (lf 17044242358287) (lf 837768496401563700) (lf 17044242358287) (lf 17044242358287)) (node (lf 12416622745) (lf 8855392013067104190508) (lf 12416622745) (lf 12416622745)) (node (lf 53332689952801) (lf 1062958375723958342) (lf 53332689952801) (lf 53332689952801)) (node (lf 115457138711704186634616894) (lf 7674737332057157451802) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 2483134469) (lf 3162395) (lf 8707863092075386617892) (lf 2483134469)) (node (lf 6641602578041397330052) (lf 7084387477402337886232) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1153027620231053472) (lf 9372026958916594040896) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 132506789404901) (lf 8191147077034557440008) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 114908697043081) (lf 3260747) (lf 8560289163674697580624) (lf 114908697043081)) (node (lf 33538393350181) (lf 1035937875927810076) (lf 33538393350181) (lf 33538393350181)) (node (lf 132505178595529) (lf 98415417982984) (lf 132505178595529) (lf 132505178595529)) (node (lf 141303419347177) (lf 8560081960708442816524) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 85232590831888008332066826) (lf 1080956277062172683) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 483379) (lf 9150449844055423057960) (lf 483379) (lf 483379)) (node (lf 14967070875) (lf 1153019921233346586) (lf 14967070875) (lf 14967070875)) (node (lf 141303956185273) (lf 1062946276330831886) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 35736342749213) (lf 1144019868133081152) (lf 35736342749213) (lf 35736342749213)) (node (lf 35738222026781) (lf 9150395804158429397038) (lf 35738222026781) (lf 35738222026781)) (node (lf 123710025113761) (lf 14764703795) (lf 123710025113761) (lf 123710025113761)) (node (lf 70927023743041) (lf 8707908122574102265882) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 13355786375) (lf 3227941) (lf 8707800048277673082928) (lf 13355786375)) (node (lf 11745419399) (lf 8265105198911463276568) (lf 11745419399) (lf 11745419399)) (node (lf 12027736546106338197510) (lf 1080989268317175908) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9150666052578913616040) (lf 8191345235418162102280) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 679955) (lf 3293533) (lf 8707908159957497610334) (lf 679955)) (node (lf 15906218125) (lf 9150666010240467468316) (lf 15906218125) (lf 15906218125)) (node (lf 14295916691) (lf 98415686041612) (lf 14295916691) (lf 14295916691)) (node (lf 1007733) (lf 8707800028486463782924) (lf 1007733) (lf 1007733))) (node (node (lf 1946378253) (lf 711654512695427100) (lf 1946378253) (lf 1946378253)) (node (lf 134152566751396) (lf 9371954888128416448552) (lf 134152566751396) (lf 134152566751396)) (node (lf 139103322218653) (lf 891811143516471332) (lf 139103322218653) (lf 139103322218653)) (node (lf 17114816731) (lf 1153035862406725646) (lf 17114816731) (lf 17114816731))) (node (node (lf 123705863954589) (lf 1144037460319125600) (lf 123705863954589) (lf 123705863954589)) (node (lf 68723570810909) (lf 9297996781644673400884) (lf 68723570810909) (lf 68723570810909)) (node (lf 15369789603) (lf 16577822828) (lf 15369789603) (lf 15369789603)) (node (lf 141304359002305) (lf 8707655924293503942688) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 110510650499205) (lf 3309873) (lf 13959299132) (lf 110510650499205)) (node (lf 89464347826474012186542088) (lf 6420223628153316507676) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 1044949476249747592) (lf 9150593983432754987092) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 62129722662957) (lf 1044912086343335948) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 5838675991) (lf 3228009) (lf 5838675991) (lf 5838675991)) (node (lf 35737416622121) (lf 8265006123018195828766) (lf 35737416622121) (lf 35737416622121)) (node (lf 1108007568553951430) (lf 98416625664014) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9224480056518695862450) (lf 792718200033984526) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 88521223397517) (lf 109962438246440) (lf 88521223397517) (lf 88521223397517)) (node (lf 2023591) (lf 8855247897879028072492) (lf 2023591) (lf 2023591)) (node (lf 140202699579599) (lf 1044933531652653104) (lf 140202699579599) (lf 140202699579599)) (node (lf 114852675792889672658288700) (lf 87971265249306) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8264866511433774596240) (lf 8264843990133075312664) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 12953575583) (lf 9150620987438333214772) (lf 12953575583) (lf 12953575583)) (node (lf 16443580645) (lf 693629111150690312) (lf 16443580645) (lf 16443580645)) (node (lf 9482770504547611443392) (lf 120957017227296) (lf 9482770504547611443392) (lf 9482770504547611443392))))) (node (node (node (node (lf 1106053) (lf 3326221) (lf 7674737337554715590692) (lf 1106053)) (node (lf 88255274414894044227608610) (lf 8264916047727113371672) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 96718788228421268019740704) (lf 1080973874617516096) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 62129454243941) (lf 8707583853505326350344) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 95118293082253) (lf 3408193) (lf 122059079008326) (lf 95118293082253)) (node (lf 8560118009301034123400) (lf 7084360458003596869660) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 14027448519) (lf 9150666050922397696102) (lf 14027448519) (lf 14027448519)) (node (lf 1974385) (lf 9445453618654073847820) (lf 1974385) (lf 1974385))) (node (node (lf 88520954929289) (lf 3473785) (lf 88520954929289) (lf 88520954929289)) (node (lf 132503030833297) (lf 6862999535715749363752) (lf 132503030833297) (lf 132503030833297)) (node (lf 1794139) (lf 140749501890574) (lf 1794139) (lf 1794139)) (node (lf 974935) (lf 90163980304398) (lf 974935) (lf 974935))) (node (node (lf 88521357615255) (lf 1008905282241953844) (lf 88521357615255) (lf 88521357615255)) (node (lf 16711688377) (lf 9150593961442522431532) (lf 16711688377) (lf 16711688377)) (node (lf 6510321697) (lf 1153057307581481030) (lf 6510321697) (lf 6510321697)) (node (lf 1153061709118619870) (lf 108861986488346) (lf 1153061709118619870) (lf 1153061709118619870)))) (node (node (node (lf 1122437) (lf 3326235) (lf 129753378816036) (lf 1122437)) (node (lf 8412526040113556504708) (lf 9150422813661565763608) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 680003) (lf 1080980472224153684) (lf 680003) (lf 680003)) (node (lf 132506789404841) (lf 990866690986704904) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 97317584773257) (lf 3260753) (lf 127557308317776) (lf 97317584773257)) (node (lf 59927477755949) (lf 8265096193911231774748) (lf 59927477755949) (lf 59927477755949)) (node (lf 132506252353737) (lf 990890333439754248) (lf 132506252353737) (lf 132506252353737)) (node (lf 141303419347121) (lf 990868890009960460) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 102814874558611) (lf 1080987063388209219) (lf 102814874558611) (lf 102814874558611)) (node (lf 1532083) (lf 1008916278968844328) (lf 1532083) (lf 1532083)) (node (lf 12839492374438441861204) (lf 936847139521822752) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 1121531563521933496) (lf 127550328635406) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 35736342732825) (lf 126457260146790) (lf 35736342732825) (lf 35736342732825)) (node (lf 68723570860085) (lf 9297996778346138517550) (lf 68723570860085) (lf 68723570860085)) (node (lf 141302345474209) (lf 1044957171353976926) (lf 141302345474209) (lf 141302345474209)) (node (lf 70926889590849) (lf 6493992592248802672672) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 1122313) (lf 3375401) (lf 8707854091473201627184) (lf 1122313)) (node (lf 22542605918217) (lf 8486511163792654336024) (lf 22542605918217) (lf 22542605918217)) (node (lf 1035945575462789254) (lf 1117019164847833190) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1630370142566047842) (lf 8560289124092278980616) (lf 1630370142566047842) (lf 1630370142566047842))) (node (node (lf 3556974611) (lf 3244383) (lf 140752387571806) (lf 3556974611)) (node (lf 130303739076749) (lf 9372062967922403770396) (lf 130303739076749) (lf 130303739076749)) (node (lf 696403) (lf 806241099718197260) (lf 696403) (lf 696403)) (node (lf 2007267) (lf 8560280119092047478796) (lf 2007267) (lf 2007267))) (node (node (lf 51129237069837) (lf 109961632940060) (lf 51129237069837) (lf 51129237069837)) (node (lf 1515699) (lf 8855473075661373751336) (lf 1515699) (lf 1515699)) (node (lf 1135030266232520860) (lf 1062939679261089828) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 9372081034554964132026) (lf 1153042459476590606) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 123705863954577) (lf 1135039057157390448) (lf 123705863954577) (lf 123705863954577)) (node (lf 95509714830349899516968988) (lf 9298023803242437673012) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1053968771944571042) (lf 630578715562180616) (lf 1053968771944571042) (lf 1053968771944571042)) (node (lf 141304358904001) (lf 1062937480237908000) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 110512261243017) (lf 3473717) (lf 15570108476) (lf 110512261243017)) (node (lf 128104447402149) (lf 900812294920142876) (lf 128104447402149) (lf 128104447402149)) (node (lf 647179) (lf 9150593984532266614870) (lf 647179) (lf 647179)) (node (lf 13429788193594314407980) (lf 5903651734897633214476) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 10268893319) (lf 3195245) (lf 10268893319) (lf 10268893319)) (node (lf 62126769446953) (lf 8265105202209998159902) (lf 62126769446953) (lf 62126769446953)) (node (lf 9076798001593970114710) (lf 135800692178958) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389566517) (lf 990876586591076366) (lf 8389566517) (lf 8389566517))) (node (node (lf 87971467575436) (lf 1035920282936459304) (lf 87971467575436) (lf 87971467575436)) (node (lf 4362543157) (lf 8855274919476792344620) (lf 4362543157) (lf 4362543157)) (node (lf 9371954918371161129118) (lf 11812134960) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 139105067180253) (lf 8707601877799440515098) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 8265006124671490523280) (lf 6346391613663047041048) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 17114325179) (lf 8265006138411358617658) (lf 17114325179) (lf 17114325179)) (node (lf 134706081079461) (lf 891787497707782152) (lf 134706081079461) (lf 134706081079461)) (node (lf 3227907) (lf 122056528871456) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1335431) (lf 3260687) (lf 108862657576996) (lf 1335431)) (node (lf 88255274414894044227608580) (lf 9297933715856727310360) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 141300197744801) (lf 8412724209487914467392) (lf 141300197744801) (lf 141300197744801)) (node (lf 62129454243881) (lf 7674584199774221926408) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 94568470151309) (lf 3547567) (lf 129755660517446) (lf 94568470151309)) (node (lf 12550774947) (lf 8264979100320919928860) (lf 12550774947) (lf 12550774947)) (node (lf 1712209) (lf 9372081032898448162936) (lf 1712209) (lf 1712209)) (node (lf 70926084186193) (lf 7674584201973245181964) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 101165808427158) (lf 3375485) (lf 101165808427158) (lf 101165808427158)) (node (lf 132504104607889) (lf 8855247895680004816936) (lf 132504104607889) (lf 132504104607889)) (node (lf 6241869851) (lf 891811142845382682) (lf 6241869851) (lf 6241869851)) (node (lf 2023639) (lf 999889283538255886) (lf 2023639) (lf 2023639))) (node (node (lf 122608365609119) (lf 1080966174814896186) (lf 122608365609119) (lf 122608365609119)) (node (lf 1531963) (lf 9150611975841031946284) (lf 1531963) (lf 1531963)) (node (lf 8657838161) (lf 1062963873282097232) (lf 8657838161) (lf 8657838161)) (node (lf 2105473) (lf 8560226083593100328986) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1105927) (lf 3211553) (lf 7674737344151785357360) (lf 1105927)) (node (lf 6912532515) (lf 1008916277895102488) (lf 6912532515) (lf 6912532515)) (node (lf 15302557896) (lf 1080981571735781462) (lf 15302557896) (lf 15302557896)) (node (lf 136904835899561) (lf 8117459179931387346952) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 792721505079361672) (lf 3211609) (lf 8560289170271767347292) (lf 792721505079361672)) (node (lf 59926403915789) (lf 8486511165991677591580) (lf 59926403915789) (lf 59926403915789)) (node (lf 1080987069898670280) (lf 1112516660436992008) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 132506789224625) (lf 8117459182130410602508) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 981886983952629915) (lf 711652313672171544) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 33538930286629) (lf 1117002670025932840) (lf 33538930286629) (lf 33538930286629)) (node (lf 12839492374438441811996) (lf 1044923081459916832) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 8389615675) (lf 999907975236206606) (lf 8389615675) (lf 8389615675))) (node (node (lf 10625756950164884652056) (lf 139651399680126) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 35738221977645) (lf 8486511175887282241582) (lf 35738221977645) (lf 35738221977645)) (node (lf 9445746397716005126304) (lf 16577708126) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 70926621089889) (lf 8191093047033168429088) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 1188972292462395396) (lf 3522857) (lf 122057602613296) (lf 1188972292462395396)) (node (lf 31338833158153) (lf 9150666008041444212760) (lf 31338833158153) (lf 31338833158153)) (node (lf 13490512009) (lf 1144046260170244208) (lf 13490512009) (lf 13490512009)) (node (lf 1925347) (lf 127552476479496) (lf 1925347) (lf 1925347))) (node (node (lf 5704687645) (lf 3514795) (lf 5704687645) (lf 5704687645)) (node (lf 34637904994319) (lf 8855193846986918133790) (lf 34637904994319) (lf 34637904994319)) (node (lf 134155184283858) (lf 936847138179645452) (lf 134155184283858) (lf 134155184283858)) (node (lf 2023635) (lf 122055186694156) (lf 2023635) (lf 2023635))) (node (node (lf 6241394717) (lf 1116978479159509020) (lf 6241394717) (lf 6241394717)) (node (lf 2023609) (lf 9372026945722454507560) (lf 2023609) (lf 2023609)) (node (lf 69825498701911) (lf 11006271524) (lf 69825498701911) (lf 69825498701911)) (node (lf 68727731888189) (lf 1062977062656868366) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 106113677893777) (lf 5829873772398985314328) (lf 106113677893777) (lf 106113677893777)) (node (lf 4362592287) (lf 1080973873812209716) (lf 4362592287) (lf 4362592287)) (node (lf 64328477483045) (lf 7305541231908302716936) (lf 64328477483045) (lf 64328477483045)) (node (lf 141304224686273) (lf 108862389141536) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 7379454317793297612932) (lf 3424567) (lf 8191291226307494019142) (lf 7379454317793297612932)) (node (lf 97318121808009) (lf 8855193845887406506012) (lf 97318121808009) (lf 97318121808009)) (node (lf 12175328519692063621130) (lf 8855464099248444571744) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 139104396091627) (lf 8559982881516640485388) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10671546503) (lf 3342701) (lf 10671546503) (lf 10671546503)) (node (lf 106114751783085) (lf 6862963506918730334248) (lf 106114751783085) (lf 106114751783085)) (node (lf 8120967255) (lf 114361222430734) (lf 8120967255) (lf 8120967255)) (node (lf 16712114405) (lf 1153006175592333326) (lf 16712114405) (lf 16712114405))) (node (node (lf 120956816408716) (lf 963864887921655852) (lf 120956816408716) (lf 120956816408716)) (node (lf 4362543129) (lf 9298023798844391161900) (lf 4362543129) (lf 4362543129)) (node (lf 6510338141) (lf 1466428) (lf 6510338141) (lf 6510338141)) (node (lf 9445872513900345131228) (lf 8117360110635189665818) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10699552943005363372067) (lf 900806797093486616) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 1581121) (lf 9371810782835944980538) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 1062924286097997832) (lf 1892455) (lf 1892455)) (node (lf 3383707) (lf 129753110380576) (lf 3383707) (lf 3383707)))))))
set_option maxRecDepth 524288 in
private def p38245 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f7c202923f015e492416d8df70146491c202883f037a0424722525f859645926fbc4751e8637dc33b88f711f62474480886b111e0bf41e9825b073e3c64165925d84060a8a924c40508ea492291fc40508ea420c33b88f711f62474480886b111e0bf41eb8255067a0d1491f525b822a071a744c203045d23f6744923308ee11d484f867711fa236c40a80911d8d496648e888ca4af2ca41d58b22a4ab0e542145253872610aa928c8fb12022334927c4d90a79493623b8475213e3b1c8f2908ea407480c722524b82ba3f7a924c2fb10d6491e48e88f70cee427a922c4850555478e23b84752106478c75e524384ba177410c52418596452a91fd017247b00e491dc203244548e62978142a46f0d1480e4e8982ce057474452359202223a919c2b7056a3b12918c5f3046948be4498816a42311dc908519f88ee11cc8cf522d85960282421c901108548ae48e88c8a453123c7a25203a13e480c76352278b4212aa912c8fb225a14ea911c2cb045d48862918576a43f148c2d48576a43b0adc84f521b8e0e1e0290cc1650a75485e01d92158be6110a901c0272405484e2cf84aaa4230584048520f8a5e04f2906c817112622ec255520b96fe025c4d6520982ea026a903c027011d481625582fd23a222e2901c47523d1480638f871b0af547fe38f871b0ae147f615c82c1207947ee1018022a3f30d8c375860ca3ef0cf411a51f5804e017a8f9c149239203348ce4835920220d28f8c203055547be01b807ea3db013c22f8454a267097489951eb840608ca8f4d1db011d479e2ec84d5088947963b582c102da478e33b90f5012147868df88cea3bf107c2128372a3bb0cec19c8022a3b743d433b51d984b608528ebc5930b423faa8eac5931da9474e2c98e4ea3a3236c43751cf9176234425184730a7147368e691cf0b0e164c86251cfa39a42b42bf90b4a39b16242cf85952149472e00c80a0a3930214016815b0119471e03e807b0732047a8e2c0370885470e2cd84aaa38300b404990f50ce946fe46d88fca37b00f422245798732048a2bac579090215d28ddc483090a15ca8dcc0fd09e146de3a58780a36b0cd41c7834a9033017440c891b100146ce2d58556a363023c8d7c4a3235b205c44988baa3570fc4215513d8e3244f28d4c90d10091ce638c8738a34f247447b51198e3244621d1c32f074546961ae83590341249e4948926a2ef45dc20851a38a42064c09751a183be10ba8cfc0cd025d467609790f9101944f6321913ca33713342794875922a21d2443c929110d45ce124860e87371c641cd9172a3331aac35090baa32f1c648b95143865e0f8c0958711070e03b48a151958e0a1a143bf51938dca1e0a8c0c705230146461c983f1063610aa883c26b06aa441c42b5143832a0d548a1883890f305ac73d47fd8ffa21e28c7c71b0e8a1e5a8c6c33507161c241a5485d920a21728c5c6890f09462644c8913922a244a8c3c7050f050d3e19a834ea30b1d143c05183866a0e2c1a551818d0a1e020d3c8731221068e0d18369034d45fe0df917d901e45ee48e883e913b1ff444e48e9920a23a2483c7190e060e4439947ff8ffe241c36851798b96183a8bbc89710e7248c439487b8ffe21ec1aa51759132216e48a885aa2e71bf439951718e8a1bba8b7c70d069945b619b871b0ea21bba1a6c335069945ae39f83a1865e0e828b4c7450f31459e32e916584060a9250ec39914a9285650e85051429295607c81208cdf285c52c866f14a920a648088288f1314a409e4349866a0d223c2c7890daa1e128b1ca7516320ed45924a3b8e3e03e426684f0945728ec51583c113e1458638c86ff1499457e382878722b31b8c2fe4a4f8e3245622e9c7070f0d10ce38c8a4e849b1c7412685d30c19049636a86e509bd0476092835d023910be2198359085d45765998b2b0f522cba8adc77b0fe2154c8acc39b0e021cda8abcc27190e1f046455155985632643d28c9aa2a705d48a8c03b0135453e1cc829691e3108c20e83728ff31fe4478514d85ae452e01c809ca2930d9c2155147872e1ce28a2c03b0885450e48a887ea2831c6489e513f8076027289ec39b0e710a6614c83690f3544ee47b891d11d9294e168809c85331c6c27886e50f2d0a4e149835b053129361cd87369497292c5268a5309f2296a89cc39d0e71293e1ce87369497292452784fb1495292627f8505149144de12885cb0c1944d637f8730a26700bc158808f05f244c6407891d10d544be409912d92022332895c02b04c6017a894c65d090d449e10486eea24b0b3c34751238d721312429c8db10a5448629586eea1e700bc879808f810a023a88fc0b52225447612d911b8086017a88cc6fd0e69445e167809ca22b021c0535113858e0272888c28b00f9443e1cc82909213248c48448a192362282886c05f22172134884c91d1005441e494887aa20b04240df51038092029a880c28700f943fe40690fd9236206287dc11706e543e648d882ea1ef20c448e881aa1eb23f446d8814a1e70864878c811109f243442750ef8bba19d2876c483098143ae1fb8751075108ae110822b004543a61cc80f909e6438c090849b009e01dc22a50e7872a076c08f4c9787be06d420b4b59a1ce325c3128b58a1cf185c30d8b5aa1cb092430650e381f213c2870c3770756104286fc5c50c09) (ReplayFast.packedGroup 6 0x13d28b3c6e123f1458616691668c7f18fc8b052f789aa155246cc90111b14676042814f019a467404952f580420a7c0a052f3816e4bc6027803504fe4bbe22f807ca5db0b148b252eb858a08ca974c22f0e1a460a973c281046539ee047880f901e247473d52e5807a1374971c5fb088d49a62939268a5c31c944ea51fb806a47ea96fc2c5045d4b761d386eea5b7139c23f844d115a247445152d98bca17bc377442188de110a077c42125a9029e0248087086a200c40d88a300ba017c05280a7089a03bc1f3823b220d4b5e3a582a8a5ab012c96a52c190024b02963c085258d4b3605592cca5ab01341b9520981624822883d1f500ba0e0c88352d38162454a968c35510fe245443282e0a59f00a496052cd82ea4b2e019809aa58f009c963480b9126202a964c725188d4b1e0468817902e224c45d84a4a58b05c43c452c3901e247440192c182220172041c28b0103020400b8082a57f1c143c052bd8b66131295dc76b0a754ae602191f4921304542cb81c690fb010c945428586aa1b44484887c84730a141b942318472006c11852b78e0a1e1a934c5250ddd48a69349228a56b478433c428d851a0dca959c345204d220e1aa889f110520c648e8830a2f7071c464d17b11913f4e327864d0b96184a743cfd31d0e39e40a68eb69fa73f4c0a481631f113f4e7e981571ed54ac675d907302c63f62957c26724e54ab640192ab923a203a954c22705254a9e08a811d12994a96014911aa547010c950c02925154a7e01e8442a4ff009c93f4ef782d6054477b50eb866e43aa94ec5230aa94a5e3b58676a263009c133808f22620bf27b6cb61169a1ea45b14e7b900601721fac3ef252e06a21d4c33707ea0ea273bce7702c2052c0b28e7a9cef3db40b681591ced3db674681551ed9489623a84730ed648924d7c9af134e1ea44d5529b8b3a14ea94cc33707514a5e1ae8428a52b1d943b58f5689e71c7c2795293853a121a948d2411c4d4a3e20282faa51b203c48e88032517045402e40a38146124c2458f4ca5130b2c943c2030551239e48a88e6a50b059c0b58ecaa50704140715281899a1bba912d2250ced49fe133911aa417482c55448df803e08ca41dc8df107549a624890b2a4cb176433a526189b214e2919c1870b164412916c10d038d484629c91e3a45622ca8e1c5d909aa111a47bc8f7123a22ca7eec817112622ec8e140a3814641b2446c39508520da409040a3911a028c9304f959006209648e8824945f119c93440a3814628ba436c3690851018e133802900c60bf4402c805121a21b278cc041247d28be84b84951e8921be4098843038d20be0868a588bab00f422340a3a45a22343ac85a70a46155c0a280a302ea05cc2ea8f431fba3e540c28405233e20bc48d883d021a06f22eac5a70eb2148c2ab817302ea051424487651fbe10142ea8f471f3206149338e47104f02bc8f145d58eb2169c29185530aae05d47ef840502e605142448f970076137426d810d0baa060c93245d5a40215cc27980fd0ba911de08680e2814722349169233213e1d642d385230aa613542ab8145145e101423b84751d8e484401691c1021a205440788110bb2236c48e890d10de20fc41382fd05f606f4075825501460cf41a28f19007a49c293dc5710e3e040427945d5a40215cc2bb84f30f220d9408186ef090e17540114a2f8eb2169c291855309aa155c0a284891fbe05c426e84db145e060c0e5908308d211dc7cb919f019a20bc48d880d104649e404980e30222377a93cc02d0052377a517c5a70eb2148c2ab81710eca0ba424492010ae615dc279835d06ca0da407c834b21d649ec39a842b24f207d451780b90222391a93dc4890b4e148c2bb927b07620f0c93c87d1179549f64868826a4f712242d385230ae648043ac8553099a13cc07c85770aae49ec05c81df145e04447224a2f94460edc517527b898a1f5c0fa527987620f0c5e48a210a162f3293bc26724eb0444939c02900c549c61018234a4df197c243526b8cc249aa936c48724d7197c37752698d7612fa933c10924cb467c0de9263905e246c41e5261a13e1dac84751b38a4646ca928c15d248d493645d8845912621128cdc71f233549263b3908ca48f10140e151dfa3be0dcc39787f0a45342148a5c48d212d2236446906c91fb066c90748cd819a0382446d229111a23f446651098b2a14da841c5b5098123f615682af056e48cc841901d0166452a466c88d245a23f4466910908ea11cc84f908f0cee05ac9285109816605d404d8025006600e423a8e45213e491c020867700be442447b48cd88ea11cc7a1867711f62404466924b24923cf2925c0b322a549260b5924ea47f099c02f522da4524212901c39f055137de297813e91fb223491488fd1bee48b49015237806a04641418082a45b1224926921d8b6a478e23484c09bef48a444688fd0172480a47ecebd02ce478a446d24b1119223e01c922c911b487447e84751bee3f7c2029241111e247447b888d0cee48dc1eb488f91fa37dc7ef9229247e101444780a3210a4904244883f10d6070c17e857d09824924236901f04ba426a924c8fd1bee3f7c202886b05fa4904923ce4504b6407a447c4751e86490433b8f1911f62404447834507ad48fe202847505f621ac48e88f7111a19dc1eb9241246d37de47e922908ea)) (q (ReplayFast.packedGroup 6 0xde44388346a7ff061c290812ea7fb056c9ba928aa7f70b4c11853f9a75e121a9fbc51f030a04bc9fad263037d4a36020928ca7e7007c11a53f190f6215c138447789b211da9f7c18d0b164fb69ee93eb837e4fa6421881ea7cf00d403d807f04fe03129f2c05306e54f7624a93dca7c703049f0c11d1279467e0c2919f01494f7e06680e2a7bb063405253db8092124c0c2814921ff029487f808ca5d7080c975511b84c6446a9ecc11522954f5e40193d5a55647229e9c3f305cd4f462c18536a79f00ec9e6c2cf01414f2e01d80a0a79300cc055809aa78f0b5c01c80a0a78b02349e1c82910254f063048456a77f0ac404753bd8412175a107c20f01d14e66381939891eb064c47a53bb8bd64712041c0b701050b8e17182a4a773008c9dbc4cf09bd4ed62db8556a767081c01153b1a556023a9d7c65b275b196437753aba2c2080c15483f305ce0d6c12285f6a7531c341a753a7819a053c47045f7845e08cc2fb834aa74b1adc3bd8690a74702dc01b85f905a609fc223823104661c3c00f807902320d2a9d0c8a511954e7e34786930ef61b2a9cec533074e05029cdc2c90d1d4dc624a9370a7330e4439a5397852625ba9cac5f9253d4dce158825b26e64ae29c9c39106954e4687e938fa68a440a9c0c2b104b64e029c6c2b104b64e2e90392ad23e94b0e9619206a7130b6c9c3c65d05920a929c2c00d21e54e0e156808ea703481c9bfc811235249d29bec041101d4dee29886eea6f3010c40753778d5e1e0a407c02702d20444407808ca6eb4ab40465373a55a481a9b8c19301494dbe32e82c9266d4db632e868ea6d700cc9b4c0ab222d4d3e166934ea66700dc99953678ef61a329a3c45f0bf2471213cc0b7009e00dc22f9333238a110403e85e70bd609e43069346a6cb0b3c89f5363871a1c3c1a553618162152616a913e8a8b152429185270a8a1e743f6535f901a024a9aec03d0bf2111a9adc7f10fde1d143ce535987ee1d443ce53578b9618329aac4830d1d23a64748354a6a713342785351855a4d3e01e85f90cba080c99f823704664d361c6834aa697146429c50fb823243ea98ec51926394d26917808ca68f240422b534585b645829a1c3f325314d062b3912791b2229a09cc1390a6214cc89382a8a67f17d43498707088d4cf63838782a677148c24d9128a673228440053378d6617ac34753358d261544223409980720b4404c533388be013c03d40ff819a054c09740fb86e603ec07f8022a66343f4052532f906a207c052532d8ec61a8433d532b84b600ac993c041264d4ca601593278222016a992c7f31002017a991c2db22294c86220931f8e1617f298ec57f0a714c6e018821f238603a298cc4d901d14c5e0278022a4cb499422153158d2e19d2989c7630d4219da988c0ab2609480e066851f010e4c4416d9115103620c400a91f903f2480a988c2a5054e07e41cf87f7106604c2987c02b04b6017a986c81b10620334097530b89ce2004450844ca61322ac465530781624c16163913ea607109c05b81f4a6031c840828510a5ff02dc14583269113104c4448896a5fb19dc97dc47d0a754be62f485fb0ddd1b4644e86d0a5df15fc29d5267822e0a22914c037009e4bba911c169012124ae423892a802743e428f8131002621228fdc4d90a7d47e628f80cd02612b162ca8ac481df106c07751f3804e02328e0c0410149468e15c9206a33b0ae4874514b80820172107c20f0fe5450e0209114a20f4aac874c02d011d438604780012229437e0248a4989ce1132496c19311c224a600580a4851309e41448372924701242264921901a43f488a491d809e47ea48dc027220d245601c9222921b02248f9490b828e499a482c0852381240626690e891eb00b48ce48f389161292477c1ad2285238604491a285331c6c14c48db8a1629223c7c71521bd181638a86048e571c4439547138e261e3a3c6c7130f1904b6044812c82630224098444b886a112a227c435089d04be044812e8153021c0544347865a0d1a052c0870149113621a844c91a70f6c870408d810a0232048c0850121024e0428092913f48a4449c48b22951fd644f87f490bf227c42f4847922a211a3fdc8930ff521564498854906f224c41b482d912620b2410c893104121fe48e887e802b247400a484d923a21320ffc90503fd218648288609187248c49048c192462382444c9231111218e49488629123236c44848bd920224b2457c9011185132e48684ca8fef24343fb48ad921a23ba455c90d1181229648688a49093246c42447f392361fca442c91b11a51b4648586d08caf23d432b488191e6195a265c8bd099511fe457847e90ff22b423f4849915611fa1c4c88507110d564408354908f21fc1aa41ff908e07fa3fac84903fd00563fa80148ff71fec00a47f78fee00523f9c7f30029440e2498087220545ce38e9172a37313448dc51698e3645a28bcc71d22f146463eb9190a2731c6489c51358e3244d28a3c719228d293638c8a4ca26f1c7489b47978e361e5a3cec71b0f391e6638d87988e6f1c6439b47338e321cca398c7190e611e6e38d879a81ab0cec06a47358e321cd21a5c3350695183e38e860e8c271c74309460b8e3a182a872c71d21c9183638e860c8c231c7430850e38e3e438a277c71f09dd13de38f84f689e31c7c27844f58e3e) (q (ReplayFast.packedGroup 6 0x4fcc03c5549806e111aaa3c493124554fe24784a2aa53064c8e0551182ce51c615d80929d47152c383877e9cf713cca3884f0870f1c441c380ed108d2dfe97c85d4967754a459f861d16752de602094b100bd2dd6246951096e754fc7514b679d723ac25b2cb6516fe2dcc1d58b7896cb2d945ba83b716cd2d961d883c316c930560138e7a9827305407bcc1909fe304a079c0f701e6008aaa2c48f2229206624780411032445267ec041008633f2aa1ccf5008232aaaa0c25d16a554fe15c8eb8aa7b1a6c252492da1f243f424a892caa7720d445b5539811e54de34d8816aa6b09741a2821eaa6703f4011503b840600d411a501381b22f7a753c70f069931de63b8ea6a0070b0415f90029d733ae481d82bb20193ae615a82b120253a8e50f8eb9130b0abc751497f930225fc27f8984aa631de4385855a882f0f74177823b082d54bea979531147e13fc52155318a061404623552f987628f42858c40aa5b123c054552b8b0e513e24684a89d37099c12e8e24943f0ae450cc2b3056e3a6a336ca1f143619b450c49258dea513a3fec7fd124954a6314861f18ad520e2478f249d3301240208e289b1f161c7ad4c77857a3a62637c48f094931ae028845498cf0104a704bdb80aa4772525c4e7068a2f6a17dc2fb01464744a4148e1a1ee238246dca4b11b6319c28084fd18dd319e635850718ed236e28488db0a06319a628cd0b2206363a627d2d500fd2ce659c8c51189e189c62d4c518c4a18a46284b39967a2cfc3118b38aa4f1aa4479552589b2546aa91c6a3094d54863338848a6630104998880ca92b19aca4a84a6aa3f060c2b9551d925204baa8dc16929f254668978538aa2f46bc8e455158a32123443f55138092113aa88c5870945543e2c984a2a857051ca15550d82920ae404854ffa55643f4a7f808ca88700cca21550b8032026aa84c3990529476e8ed8092aa0f14bc0cd857281ff147c07f5505859e540e32e82a88ccb136498e447f8cda199423f5501a35a129a48dc0270082450c05291f500ba0f9c07682eb0476246aa7fc001014953f645994fba55653e60168169011953de021844ca85b04240a380cd01c6208c87e90f92859105e1be84168c87190c526517584a21832125c02323ba092c1b9441784e245d420b47498e8e1d2424354f583a206a23c6c3e90f1953ce00b801f046d53c60ba8554a9df18fc5278444a9db1fbc3f686fd149943d601785dd21e953ae2da84c4a9d30fac94c54e78e121d2c94c835907e645841a654e587be104a626cc4d167e2cec30c8b38989b539431386211899539662b861b18a1538e35188f2a9c3123c25288212229537e05a809ea9bb125c230843f088218bc00b8454a9b702c404f52e7807a080c2f992e6884300f421054d9805e0afc04754d791e6208488154d5a91623caa69c2c504061214294852722ca0aa41729298a9a30b44050548982c65224a4854cf855a024aa66c7590aa5532e32887590d21294e01c8a52a993120c8dd857107fa1e62a63c85d10ed5316242868ea98705c4a60c5290aa952d6359803b05aa17aca5a54bfa35a5242a5ed22f239d52ee01394b982c60232a5bd48d094552d605084470aa21a52a59c529028152c6998880088ff11fca57d12d0a6d52b638c8646a75b1a543478747275952ae3fb8810a95300b40a780cd011a203440894a7914249f4a52c44d2852140407154a3907606528fbd1f701cd526e955949b1166128aa50c553293f196c32c84dd293b136c377549b8086203440888a123521134280805ca93304440715497884e0ca2a49c48f2926128a410c8211175525642488b0a92722c487e91c0a923166c251485590aa23faa47c69b0056446c479948d901622ea9fec02727f952163bd8552a7f717e49fd44218bf21082a40c815101a214c450844f0c3e185c10c53b18916009ca4093b12909522e45288b4a91346b404654858086200c4519484a90f478c29f5485889e187c95c54839172129287ac67521ea023aa40c02728ff23cca3ed1ad011d51ee28f887ea8f343f443454778b9e172c011845708aa126c8dc54758b52155aa39c49b147551c624d8454a8df43f4a2c546d803a01faa35c52f035151a626d84f0a8cf051444754658432003402f546388ba485aa30c46f2289517e8858218a8bb0954192542f8a5a50baa2dc52d0a5650d2a2cc04909260292a2bc82127b9509608a9424a77711ac9dd545589da471aa29c173013551463b1859d0a7d513e1bd872aa897512c071544d8aae155438387470ddd512e005805ca89303349ff54478af616a4a22c75107ee1e62461c8c30ed9510e056944185aa0272a1fc8af114d50f626684dea87706342c293eca87314cc2989434a86f20a4403805ca86b179c2fa86eea86714741425431a6964f7441088d0a85f1984243542d8082467aa15c02900824a2c4018801106243f48cf542989f21132a13c1732845509602093eea8470b1c050542189ce30faa0fc03b015a444aa0ec8a51065506e19e8255045d506608084f4851b09f414647058e0a17f2a0bc82d11a14e7e166939ea82b13f40df541389a213ca9a5c5852695504600580e2a81f4aaca06c02d0119502ea02887ca81321f4021930b89224c2aa03c5230aa5501640192ab23e5500e27584d2a803009c9eb887ca73b4e7437748718ffe) (ReplayFast.packedGroup 6 0xb40b3962486570ab4650832b2d7a357cb5f8d9108c6013c24b8453123a134401a9589238a089c97c91ef285e28eab5fc2ad2d7a357c1668dcb010e10d4024802d29570ccc19894ab2b295af60438333066200bcb5e8d91086a0124a0256bd88c600bc198832d011e2054429821d0bb24712b5dcd2b23f236ba41ac333065e4f146738835025a0614688483580660ccc1968833106a49f445b80e101ca00c426a8d5f2ad61104b2c935d0be611a46c88dcb1b8a59146d053c586660cb401693c4ad73122cacc5267892e575a144c28900f6499c03e4289809a012c87d828901015ade005883f2d6b209407156b38b16139c2488566ad63169c26256af801a113237fc6b90985192639a86d70dfe184c32456ad873a1cd2b55d5f7235a5852b54c03708d64442b53c6a929ad5a96247950ead471a5c63756a18b4257b2b4fc5a12b5d5a7624b8452ad3722cc9159260aa775954a9d9448ab0b02bc019804f092e118cac25699859e5712b4bc49b090d5a5605792ca8a87150c2435693891a16042515655891a595248fc04127b91ffe28c853a8edf1ffc48f876ead2314a42435449828e5122b47c2d70d255a368e7880b105a512ab45c14727bd5a2624b845b09855a1e3808730ad0b48ac8d385392d0711f433a5681801a0862b3fc4672cf559f624580272936023aa2ec2db28b959ee2f9929ea4ff009c93f92ad2b2959e6454880b259d59de2ec843eaceb122cb39d1a9116a543ab38c0b50a9159be0218a48acdb148cb35c499225159a6aff8810accf119c2f58442accb010c40688a11491598e29c848d2acf44b4ab35661ab5e597ea469274a97b164ca7c816909b252f2b2ec65d0549596e24b9128acb300dc22f8440acaf098cafd53fd80824ff2a6fc2c729bd59562c784a2aca7009c9ec5651891e5242b27c4950149593624c84c4ac97056ca125649899a13bab23c4690985591634d88f2ac87123ca9e56418562024a9f6c18d27d957be24c95ee834f58d40d3892494931244524563f8b7202cc2624fd582d2059c71b4f6b81f2047a743cf6b03263f5273bce771d0d58f638791b4ac771bcc3138713870a1caa1f2c3e50e2558e63808642ac6f1bc4314872aac6b1bd41a3563387161c241a651198fba0e5c88c56318dfa1cc2751c1251d4558be2479331a66247cab16c6ff086543c6878821ca80b52ac04741f18b5607c23a0c0270082501402f4229871a1c34114834c8e271d042b1871287231c0c1c8562b89aa0334074439187221cdab14c3910e060d32b13c70f230558960709623a786024a9e2d3c501c146ae3e491188fab0e5c3ea91aaab8b02bcae256218e4a2732b0fc395023d58763808432833f1e4c0cf8576ac3726ecb0cd13922820202b0bc249052158560b18090ac2705cc0505611856a05b4048560f8b26129ab06c02f277d572e247804104ce572ab02c52309325812b05c25b05620bf2b04c8112c0f46a493b56058b4e15dab01c1670125580615795a8abff46a4967490b82a206142028109121554a624a9528abfb096cafdc02b2b9d51e6a3c82f89217242c0de93e9238157e6059809aabef166c25355f5880a2422882c15f220957ce015887cab9b010cae655f186da0a3aaf7c5af09815736ae688f286930e3c1a455ed821a06faaf5c04f00f957a62d084a0abcf0e7c94451e3a3c614eaaf2d3d5095501160228189014952c6a58805cabc7060c08281f0936313644d855e180824a829ead3d51165577e0888a0a98331ec460c48df802e237aaeec01f049a115288dc02b2235576e01a92eaa22702ec0199112abb3125c23195d7809e1152305c5cb0c15575603095d39f2a0382a7ed4fd094957461a2899aab9f123c02084a52b9b523402f55cb894a52348fa52b991e6523495c55c991e6571e45a91a925415716019809cab8705cc965419781a2065c09e55c1871a0d22adfc275040208baaded12f012156ee13f80b7065156e6a8094f8ab6f1604a274445806e1112adac32f07c6220aad9d1dd006e2952ad8d14d03c24f1aad7c6a90955248e2498922ab5b168408a9558ab571ac42615287859a4a1aad4c40505f9515e86f804928ae22a2ad3c0b514a5569628f814d025d568e0b285850a324aeaad0c16101251a0e33e8683160d567e47b8674ab3b167c251559b88d64712a8fc45b087d248e45090fd0092248c05284e12a3d5666021844eab2f169c26055958572023aac9d42f0ddd56462f385f524d2154aac7c475057e19d2ac6c14525ed502e01381632815562e3179136ab13116c220558781664902ac2c07b08a603e48e355838a764d269a488d0ab0302f426344d381a6134aabfc5ad0d6a12faabec70709bd55862d081152ac212aa90ac45d2429521629185a929095466a8c8090aaf711749ca53e5804e55629e0c0532781014602893e4aaf300b404691ad11e555deaba836d229d55d60388578aae701cc0ec811caae30d141578a868953167c2544fd782ce056c7eb556f8a46126c2b852538632494aab6c155125955ae01d8446971b2e5c2848b8caad3210cab3c8b7094546be8d7808caacb01049675563868a2792ab0d48d24e5557e18182a2aabb114c25a849b0b81556e0f39152aab301042479557a96e017260ac04118295556227948b0949554e189842eaaa3122caa7c5a1094555360108234aa97)))) (q (q (ReplayFast.packedGroup 6 0x2dc1445477806254d236ec6dd28ed467e0a3919e8273121409c53f7829a4fda870c48f21c1515e2499456a9f7122ca4848f58a4223d287ac2bf21e9479604291e492031c7c4804d5f88da357a31bc04f0c6d069e1bd81a6a9eb1aa4ae5419f8b62067aa55c7b32c6d437e24990dea85b009cad0540d805250b2801c2b920051fd61fc94f489970cc43fa41ff866207fa21bc437099550161bd9634a78b00d4adf53bf8926544a9dec4992afd4b9e16292e6a3f3054c8fc52878cba4a1a9c1c03b08814cbe32f93bc9d4f0e3c753531981f2466a8dcc71f237134460098d10a247118489152678a52596a891c4972b55444605e9122a21b12642d791229ba7125c23184c29b9714a40b885568dff02ec37f4dc5916636ee2d0953e825b02e40964daf8cba1a426c8c5190acd35f60c181429abf02ec8884d2b89ce32863928c408653066420d81f2825b125c23190828027004c67383290026339c096940c82634b5403d412d8262331c0968da10026339c043880d102249f46508d2a88e3172c2384d2b806e11a422084d506660cc4196802d01ce1fcc082810d007e01ec05c8d429943204493e8131198e00dc0968da108d2110426a91c506660cb400484351b22499c02785cb01ce04148f784718c664392098c01319ce0ccc1968027026236bca7c8169102249f4197c11101c104c6020801319ce0ccc1978ca11a8611c428b85290a4634ac6dd814f026212540c9932e9943009c0ad910d1052204c8e444718026339c238814502224f12238c12d1b4216d40098ce7004e0104199832d0aaa135408880e7065720a440392ce825b004c673802d025a22cc955808d0653059c6be412d8026339c0968d7308e237146d793191a86123c1958ca1094612942be86972b3a161c6e98dbb084e148c9c18cc7016e56ec1948d5f05160afc8ad8dcaa70700b4199832d00820444967880325562094046958d01cd4c660098ce7005a0ccc19691c902b6204493e810d01c1441e29185ab0aa937160968d730026339c1958333065a441c45993191abe00b4a7c8169102249f407484d526ba372c97396431b894c66238801319ce0aec6be51bd8b32129a883c01329f6339a238c01319ce441c23848358ab21d6433d48338be646f2238c8b3091e004c67384711b9654f46e2812d1ae60cac198832d005a43a4a0288151b22214c973845d1abe0874b1282550bb20cb42528b690d2e58a432744718cba04b46b9848f065611c434884a30b26167c6d7877b1ba511c634b86b7094e167c6e9412d8026339c1958331065a11c46e5865d025a357c01782b1277e20549558853116608742ec96a30d1d04b62388dcb0cba004c673848f10663714354812d094920ce2388dcb0cba004c673848f065617b434786970d5e374c2cf84a7025b22cc45892ab21fa04b415a8d7c88e31a8c238847ba55622cc637447180264674673412d891e004c673832b2c1a43846af82db22c9004e9c18d73065611c46d08013004a00a466380a1227e05140558d43025a36bc2cd8d7d080a0ccc196810d09b203940e38479a4fa2102096c14502e620d4695401388e236842478333065e5aec0a296c1002636bc0b981751a56350c0c2932f0259004eb6096bb028a11c46d0848f27060cac0438333065e0cb489f8479198e031c419816f08f634ac0098823263111e689f8333066211e40558d911a8610d4a55447986660cc4196913f2cb202ac26a8d4301d2166c411927d0fe6232c23c8538ad835aec0a284711b42123c9c18d7306560ccc196804900823644663913f2cb202ac26a8d4301d220a445b96c11b5e57dc35186a91b964eec6e256c18082331c0a2817302ea34ac6a18835821a20d2238c32b27960cacae28cc7005201049c18d73010e0ccc197832d028a20cc23884351b2200ec89f9589016613546a180e9021220ac4118829112243f4403911500b635f417782eb07a15afe05a913ea7074e0c0148031198e357cb5ec0ad14a54e0e195938300825af29c1c32b27065af66639437815a44fa9c1c32b2d76051489f80b11a860424a1b910c90670ccc19887f30fee208c4199382ad770cac9e554ab8fe622c4a485383865e05148868d4302ea05bcb5d510d86660cb41eac10901c10cae1958d7307aa331c020910d055a48d601392c2a21b0b1c67343d5865635cc1ea82c51abd0f561958d73221a0f528ecc45f238944361958d73058e339c01782ad06620cb4886881510a6476410e510d865635cc1638ce7005e4e0a427c46923890f561648dca86570cac1658d5f00620cac1678dcb0596357c1568d7d221a331c8ec832f06620cb410e8851246a0f543b58daf259a350c202815d07a10f5642788f910a248d4197832d0cf60f5435181452d2a368231bc45f006602bc933807d0c6e5a228ecc5d90bba566c6e2510d808200ac12d910d23b148562d984be86570ab40438ce70656331c0209215102a481a90ac027055a214c8ec8d5f059a372ca559595086a20446c891a9007a47d413392151b894766198832d23b10cae6738d7d055a0cac40a90e886570ab41958d91005a50160248435010e0ccc1989404ac4b0cc419696be86570ab4195962510a60cc4196804f006e117c03f82552d7a357cb5fc02f04295af622f8da105d20cb41668287044a372c36386a317bd5896199832d020a) (q (ReplayFast.packedGroup 6 0x4eb43be8694afc7098c93957e1907a06fabe3c1652f8d0dce3f887ed0e5e1e4c1b957df88ba59ea2e8c5d10c1942d6856858521695f760a194450aed54dea9b91c8ab4300bca3f512fa25e14faa44c02f291152b6a5693ae917b12042ac47c78f8e22f445b5515aa2a5682ae4c0432b915f6e01f844c8ab70e3c2ad57d988de1102a66d2e5007a111c2ec85e90ce649a4a6657d78eb214fabeac77b2c692a1e1a282c9150d083610687f2afa70d145ef57d1a936023abe7d2690b52154c3f684db0f221bbabe6c5eb087d5f2e2a8868cae431684b9057c982d65f1e3b5853eaf8b1c241a7492b880624aa41bc837289155468e492ab11665542be1c16924465f068978664af7f00dc8ee56dd805e51c24cac8b72b6d23761a284e7132920deb6e883711b932062cf8c80a74b120c9d257bd89aa5522bddc02f28f91b0e2ee86c2af731b943c057b780620574bd4c34501c157a62738c74aa2f03e427a50f1a55622ccaf448d7868a0872456c5a12a2d22960b3834521e2024a315c62b115a22d2097c4e7030e5b74290814b11aa235c41888a52f5204babdac0352f2d5ece0c0813c90a320a44284b9f8b3616047474b9d891a3b7a582c6a51dd50d261a480808d872e745828621173d07de0fb86c2af6337346e78372a3271b648c941f7884e16dc0fb57af8d4a40e2862c59b218942962ce90a498ab54040474b3b9676316c62a8621167956362cf958ca5d309fc01a820325d232faad2c5952b1924a60c289292b495a7602784632d395c7e0fc971eaf5b0db4bd5c35b023d5ea60058a4880b30854005805901c15e9e3bd85b72c695e963a88798a5af4b5c9a157758932169cbba57a385921a4277ac1871de9526e245949a8c93131cbcc85b30c923f4abd0c7670a7d517624a94b0a53b169c94e510d817a44326e2c46508a506e69558dc4836306c40dc94b090c7218c1704b4f98de1a5c993945d22852cae5a48b4f0f5e2caabcfc18d28b15e761ce811e89f313e4aa3579bac063f62bccc71d0e321932bcbc335067208baaf5c4632bd54af636092bcaf2b118424b84c2af27202c8a5576fa3524f620d9c08f255622cc40690fd091e5dbc8e081b32a7d5e46450880caf1f1e840d341ad891e22cc45888b5255643f48d491f3238206b48a5578d8b4238624d7c78b135e1eac3d889cca9db109c35e92fea6b70cdc19c82aa949b4d6ca768a4d0daa1e72bc5c51702855c1eb838814a36b1c348da5789a25a14f2bc3c04f08ad576e303932e997f09fcaed4cbd997e32f41b957858b6a155abc1c16720dd5e060b39076a9630104a58577f8a3214dabbec4b70d85246e87e91a912355dee23e8536aef3120426157778eca275abbac52312455dce34f976aaee32284a14576fa40e4ab48a5576d8e321c6c3f7576b891e51f2bb4c1671e6d5d9e3ac87f0aec71b04bb15765ac3a1fc2bb1c0bd2eb95d8645090deaebf4dec0a1575d8b72131abadc81d114a437abacc2c506454a6e0b1876325355d5e35d92bcaeab29044a484bd147d5d4e3c987eea80f169ca03541589f250528fbc01103f247daba8c149037d1ffe2c287feae9f05c4b6c41ff847e07faba6c1690ec6476ab14c4912c515d2e34e90b6ae931a5c33d5747881a071a564c627159154862948142889f002c2274661aa4214ea152c66105495d1640b90e8ae87123486a5101806a4402ba0c11102a6038aaf3d5e723f15cfe8f0867aae7b54acb9dd48b14915ce647b84a0ae6f1c7c38d8574ae6b0adcb99c76b0cf55cc614690fb01015cbe3b581590a755cb63e791688ab758f41a587090ab55cae2c389caae5323dc33d572787da10aa466c14b02120d1446657258ed65b9a8bdc5852b4605948bd53ff90624ffaaf3c6512bcd5b7e08696deae470fc43cd5721a96e21f2b8fc34504295c7635182b72b515c6e10285d6ae331de42a957178296071ab8ac5811c294bde29192f6a8eb148ca3a43d3873e0f4ab89c2ef03895c46947825505b65c3433a85d923d55c3e12a91eb80720b2c8f5570d8ca2497ab85c2b70ed64bf60b292fcae13163c76e5707a37e19eab82c3c3034d03460688022ae070d6408f5701866a0ce411a56ff8916123482156fd8b36414ab7dc0052b495be611295c0adef0d145b456f5850609d41b956f389ce5b72947c2b7251d5bc634d9062addf1aa486c56ed8b7a3112b75c9c700e62942b74c14b248d4a5e15b9296adc7147cb7156e7838e232429f486b90d619eab72c01101d15b8e0a6853884ef03d40688788847309dc11c56e182e614a42ac56df82ba071ab6ec1870a42159a435c2fd234e21aab6dc1732db314a409f5629811258a2b6bd44d090d5b561f78428ab3f567ca2756d382ca1614ad188c9248d5b460b081c2ad9f147c0ab853aad9b121434856cbad8e05540b68fa6ad93166486b56c79f1a055c83956c59fb205b47f756c38a3e146470556c1891a430ab5dc42720f551f6a3e84a4a73719749cd56a389163f7a7fcc5810b323fe2b2dc71d08b158de0b1934aac6b1a342428552ac5314844244f9d8a3e14647ce562586760cdc0a050c58b1e169486256238cba1a32ae5d62301d14dee299937aa6870aa49a182a4ab7f053c04654e7846e539c349544f8b1e513aad0c8b32b6d56363928514aaff5404046553589061a4aa56c71d2959544e07a811e8513) (ReplayFast.packedGroup 6 0x329498b8d8c80d321a42478059199e601403491c1005e51f43548d7480d30d8c1ab93bb04160a4466b825d00de117c376836509e61b6c9dd83570e6e0ce419d897112f6008c03485031281333e4348059300a471410593bb06c60d5c1488ccf19ae09743548b3d0d0e36e266bccd119ad333e8e0802f011e203487e976b0d524c5c6b38ca5a1e2440a434c05919ca342c67c8869194a4eec68286a919a2333c67d8cf521e244ca67dd39519f601acbdf486990d23344667486999f20ce419d91c110d2092c68282672fde4e2a434c05719fa47049c5825519f659f44344d7b866e4a1a6b2d4a9235d21a64348d6699f70ce419a85f904693396c028dcc849717ac22e844280b300ec012824b00b23394667811121e2206202cc24b007a01646ac8cf51a9a123c0b3924523e5016612580251aca023c40a881110a646a493e8d7b19f60d140b38059259d4b0e0cd814280b3003402c4d7ba586359615882bb1aca60146bd52c38496010401292c2a48b203487e914321e30b6c661c65d26b5092e01b8cc306c60d84c02865d05ce4d6a09dc34515f9049e174836306ae0ce419a82ad0566334c01e8237045e17cc14b411b824e33a4922811b049633c468582b921e222cc95580912a1a051409d8ceea1e3046c922824b1a161a8c9138cf08497491408d8dcd0d460ae46a290f1011e54340008009049634b2878c48f21e1438645988b1255643f487054ff8d5244caa35c5eb0d19491608d82e90672197419b82ab06c20d8c17351c1855a36e619c83372a05362e1e08b169a530b2c65d4d1f828e5a8268ec6a32b9932ee1b1836106720cdc17382a2996700a44cec6a904ce57324c8c337066a0bee4c8899d076e26b2093ccd102363514174836106ae10a41b18339066e049c3288d7f05f60b9c15182ad059632cc3518d611a2636ec45991a70cea17642ee959b1b8d32ce1b1836106ae0d94bd842fb82361014174849f06c60d5c17d82ad05960a3c65d8c519992096c6b048699966096c6a742fb818e44fa093ccd102363514174836106ae10a4330803f06720cdc15582db024e35ec35194e119f5049e19c833705560b6c15482ad2512198401f82e906c60d5c2028127051e32ec17d8d590d464a3c43490fd2a8a33d217dc25b1991049e16d89f905f61a8c685812718a10bee202849f05f5334619c83372a0932ee19b83351602458c04b896c994f031c9204b4f87860ec45e5492180760b5cc0746e188fa14f208dcd751a8a589408d46618076477208dc11b1a2506c601395388237123c08d81b1030a05246dd81b9916653fc45841b1823632ec21a8049036206e40d98ca70496330a0dcc1b1023606e468e8091028a04ea125c48f010e0cdc19d813b028a02444068813255643f489688b3014a4f740c18ce102861984c0541b199760124224811b091e0ce419b82ad0362092c6948cc302765ed40a28d59054600bc16d89210119092e15682bf04965ed46b0424b86c60d841ab83390dc20d9419b833b00aa32ac151803d049506c6045848f093e015c01380c1035a2d3c25181b123e532ee08d8cd11976329c01395ac9977334408d848f010e04ec0a291c9101a204c95590fd108644b44598d8b1a3e06cc65d800f1b72060cb504db9866e0cec6708143196e198628b859b0cc257da65dc337067632ea0d9c0270365362e66180412c5e4f740c18ae29a3f0ab4664848f06720cdc8a182db0545334608d8cd1101a347409d8145011a0244012802f055a4c5cbda8d4e9a3b34a4a6c8d1b2f6a0ab468e81610121338619b833b2a41334687e848f066e0cecc0980a527ba060cbf88cd095c70cdc19d8d29247236e208dcae3283e046a668cd1f2472362a657c2d12f69046e66890fd195e046c2478ce1196e0104c0691c099c32b8c668848f06720cec6709245007e00ec0115245a1fa0ce419b833b014a44540c182db248a050a670c11b194e0104ae3965099a332bc40088b119a25944af08cb699a3507c57148d78062235a657cae302365fe4a0f97f5194d2b8e08d848f19a2338409d814515c643f405291c130292b8e41e96a093f751ac458965093f300cc98b4127a1fa22c46dd411b86c20d9409381a119d2046ca15941f1985046e0c289f914a6507c1ab8365066a046c49f8109195e32ac1638ae293f3051c0c2835706720d9419b80ad023627e416880392abe5e5a4fcc0ad066e0cd4c0b80971afe2b8c655810913f627dc1d989f895c70d1415e8ae2b02f0cd453189df021232bc1a28caab02b328cc09c03f2f7d5896c028d74a8d743f487c892899c3060c19b833b199e33440c681430a5e338209dc36106ca0cdc19d813b28d65892c08c2d32f6951bea37880cb01f0ce419a85f9046d60369ee8183301532ee9ee80a52fe632eac05c3370676348c91c8daab013140425149c58ed62712c03c34502222892ae8c76b2ba1601619c83370592540a918c339066a48c2c01c3e704760e0cc00c0ed25a12d3e013848f101a204495590fd235222cc5a757b584fe5ed2bffc14502d2053c69d97e91a315ff61319274aff71174be655e58b4257928d7c02d235d4c5e19c833b262d5fe60b997e8afef122c02195c729215fd601495acafe7060c91c57f1809e5efabf7c03f00455fb625197ebabfe22d2037c06700de4772bf4c5292c495f9e04b8a10afcb))) (q (ReplayFast.packedGroup 6 0x10d40219324b14300ec16793cd313f44fc0ba80c6b13b4f74410944ea23b00ac88e589b806e117c027807eb05760acc4cc25b312f099c81a582b9c72097470d53f5830e4fd2c0cc78b3031605e3d59816ab7f00b4adf5629886a58a2ba5c6a32e955bbe35196eeade31a8cb784ff98b363fe2633c69b18cd53c62d594f0afff02cca2456b182b65ffa918c03d246152ae24c96b083ff17240ff5413870a52aa3fac0f50fe90406080982a81fb03f4a094d37823634da6cfc0591b3d480e0a99202814f124c053420f8062083a8add76d22b5575601495d4a89700a4a25544d890a5132c4ac74d090d624e0b795f8b1231fe44045411a4fa504402d536384664d8c11b588f821a4fbac46c5972a31622e392961ab1134a34a5d588789b24984a0b9740a4c3164c9305885828a54fac41d2ab116656bac40c70b09bd61fe014859302225562c3ec0b72d5161ee40092ceb0f3009cc3bd49b23e55c862459720a9e3148ca7844f9914213e2c3ac58720e95c162479704b0e7124402191278b0e449aa24c5af2c99003e24a808721fa212400793dca7eb51242c7814702124fd2c38c5ad20e961beb0a986da35a5a92a90c0b92a4161ae25384d5242161a6016976ab0cf17cc8ec5865856251f2c31c00b08ef057c23b5101809e4402c30c46b242d24a645989291161617e01993ccb0bb0b3c349585b8076092ac2cc6b70ef65b349da585782ea223ac2ac59b00520424aab5853894a52348a55851805656b2a2fc02b28be4c9ac27c2670d52558268ec25b1a39555e2459556aa7f00a42c981112a7d613637485fcb097131c3439144b093051429f58478076599ac22c40d20f5610e8e280370bb2110433c84d50dc16106241868cb07f00ec88f583d8dd21b5c26f583b8092203ac1cc49708b6420ac1bc54d270560d622d9394b06716cc26355c3815e570ac18c5cd305f1a14382582d8d7e02faa68c45118d64d4a0f7c1ef29a207cac15c56d26a560a605c846d0d765d72c13d819303a306ac12c72518b5608e273869d18e960860c992f6a007006400e807c9d73400c75c581f803e006c03e581d993a455464fcc9d193d6066c0e9155193a6062c0ec7a70f5e1e8c618581b8dd2438a64fc7bb193d32763e087ab193960663d387a1185932763db8c9cb02f1e843d48c24b02b0d9437684f0a8f351e488a55ed8b1657b2a1dc15f2875604e0c980ff21ee5162be0d4f902d25f02b3cc0432cf259bac07d63702c650c44688001245e52e2c06d1d908be013c36e94d4ae77053c8d75127ae76128a524ca49224e5aca931d2632891602e25597f1916a5fbe8d49564afd3056c8bf91c8ae8f02b4ae1570b82e60b549e557058b0e128cb53d48b21bd4ed63bd93b4916f06342c085190a72231c468912d21fa211445b80a903860bccadb568d82de4f22b27c5d92ad552de2d094b7251558be01b91c508821c2ca82465b8cb6120c02796591aaa1334229562b8cba589629795c78932121aacbc1811bed557e2979696aa7f1364b464929906243f449455398936013c22a847100f9548623495ee80a7005c0299357088554362349502aa0b197c2fe55038932565aa7fc19b2589536e2cd86a32bee22cc91591a72e154a6e15c9615102a204c8df912d262611f494d54d5a3b24c7cb2c54d1872a0482a63c02701254fce0c29458a683024440a8813237e44b4991d2fb0cf14bde24a84e72682551a961c701287949163148924a3831edcb82513383d20e547b550f1868e531c1374eb78c7244d273cc5f9109d1f1673c87c518461ebc64547c58f5a1f146194e798f821efc3d38c269af73adc0a98e789adf0db41ad81209acf1a7c83d4d55a86a47626a5d07b0d4a41da685c821095533f601a93f300fd33ee2fc803d046533e601a8233071a5bd496a80d082ab055415a809299cb1674ba34cd789a203f406a4cd180725342667c2c729b53296020964e92d325e44b682f312d1328ea6a96b88a8b344c2a28ca306720cdc19d848f18de22cc45892ab21fa329466794e1014a0b6c0c1935b054612141568143012235340aa8d1a999f00fcbdf9542994b329416d8cad86720cdc16282a2994b00f463788b121fa123c19c833b2fde4452651c0590d3635846e38971807a0a04918454580b225c434b869f1a26016415f802f011e4aac459953f02363754213857d00b20afc017808f102249f4331811b0dce1b6c6bf854519461e1c0378d2d02ce0d1406688f501d24bdc6de4ca38afa046c37383610fda1e742c991b31b6115166bf857d02361b9c1b0814519461fb43ce881d0b2634b46d885450aa60d14b154ca3828a35fc02c866302361b9c36d878700de34b41a280cd01d2141c070497180b20afc017976b1a25250634d802f057e43d423a947c90d3123c8a1481d8a5e0cdc19d92c2903300fc991406f82e25fa2034c0290222206202ccdcd10d20164034806f0082123c1b1833906ca0cdc19d9287300a33446dc8cc300460ab416d8055222a092c40d881d255646a44a08d551a9653d46694941808200ac895808f19c501be1b1836106ae0ce41b2833b1af632acc028cd11986008c6568ca305b60154a7f824b197901a6434805900d201bc67d980519864c5c6a582db2d4e353a037d3bb066e4a1c6aa4069a77601a46688ce3300a4eec0348d6f10d20164b06880d21fa) (q (ReplayFast.packedGroup 6 0x1e046bf87651661243e664802723d21d946bf4713880e35fa218c36306c20b9c0e68339066e1c4c218890f0d761ac465d82ab090611b46ea89271a8a10344d180af05b1249e6ea836106ca0d8c1ab97b108da1b9c36d80b921061dfc4de8db0921f0d8c1b082e7039a330c3f2c6eb0db61f8e2fe884e886307343ec836306c20b9c1ab8dc708da1aec21880b9010207a4876935a8e27073402b87d9006a0f94bcb86871b8e082c1b1836105ce1b9c36d8357066e0cd435d863908561e0438987e3161e2eac5d98bb917760de437b87e48fc70cdc19a890f06fa249c5d88bb7178a2f0c1d586f50fc5249e1be8337066a249c5e08bb5175e08f41d886f721e1249e19b83350f6e470483d83b11751243e5868b1323822c52389c71305de36a46bf471386c21b9c3cc8337066a1c4c6198bd9186a2ffc6148b33070a1bc43f2c3b70fc708f487847138fc61c4c4d68c31097a605c6ea471384760cdc19a871317aa2fec1bc86f7076e43c2389c6f12d8e1e8442f89190e251f8e19b833516322c945978b31076e5e3a3ecc7d906ae0d8c14887e3044e32ea3f1c1cd0fb20d5c1b1884f052d1f660e6863d2cfe0d8c1ab884f051d07366d18363039a0d5c02c86630d8e18f4320959b2cf60a3a0e6c6971b46073402c811b1a26123c252836306c20b9c19c833711664aac8d390e9055633a432892cd0cee36c43b58d7e87cb00d4b8041cd9b46016433186c71aea07349188c50839b35ac37386db066a368c08d80590cc61b1c30a87d91afe243c105892705b205d43c38da9039a495c3f187e503b60d145908b1b0a1628220e6cda907ca07345984927866e0cd457f8afd07560edc58083e50399243e9188d608fb318546bf8337066a1f648b187e3039a243c1db83bd14e1243e19b8335162e0f3c53947d9866e0cd43ec83af1b151f6619b833514e20eac53943e58fc61f6459841cd8f3e0d841ab8337066a1f5c3ef87e508522d8c5948b2316c22d341da89251506243c0e6892707ca2b8292bc337066a2c641db8b249b530cdc19a9257066e0cd41d883c3162d35ae364866300b236a46b5836106ae0cdc19a8db9085641bc344840716322c941db8b30b1cf116c8a258e3a59a638ac72c6db0dda4b3426f57458db61bb42349383306e137a4bbc48b2e8918664bd89770c3225d2c1bd695104e11a4c1b58e38db61bb426f956ab1c362641b1836106ae0d9465e825d1955637e088824eb1bb123cc6dc02728f963664cd83ab134123de47b9522b0130f9c076887a889b01042478803114622cc8a5980908994fe62fa93f8981330240958afab0a7013403e4a77956629dc3148ab09af73f2c6bd8fc8aa0b19f4a8253c386ce0a4236fc6df09bd080601a8200a76743f44114275805a4f0a127c48f30a5081e9d98207049e0a8a100c27504014f0e0b494f9278603aa3f0c7e1085d5b1e1c2823b04dd21e643c8ab2a3af00841554d7b8b0a16047e34d678b0e475a649c167207932460b38f3487df41ec83a858d20dd06961f781a4955f2abc3d987a115a508061008232895b12b4b6384ad1af509ee24b827a96b341e46b3906e95b30b1492e4ad5849a5e1a3f3c7190e361f9a557cad115aa1e9c56c487994ee188455746458d3655e2256c16702a221e2123c4ad16b2324c3228c908487091c12155f1873255d403895f0ae8300a426c9740b1af1c9459f57e18ec65f82c6ac9231001522e479948b2a8d5f863928c60aa73061449697e0a66754e499941ad804e06b2c69c45b2b1215342605889804e62224dec76313794bde0c685850a324bda882c18d0b0a247c40f8843220963462d686c4b19f199c3ff58cd8b5a28bac65c8451a3d5ade0c693ef2d6e57b2b9dd26f289952a6a54973aa8bb0634a2e58c9aeea2002c63c529317d631639891350dfa1a32437d4bb02c621ba121c2430045630e35f9580b1831d343cb589789ce162428656f3828a4f32a43c345042d4ffe12282e6a68700f410192ed058a0a9432f8b7fa5f22dfc377870f046d1fee19883330ff54c8e2cd9487292145662a7878491871bd449288c31221402632e82a6843f00ac02d4217843e001c10b47558eaa4d0a7d5cfab2012625c7104fab9f56415412d8e509f5709741318e2c825f12440974a499f56063477d48d58b1614840c384912de6292446a800b27fd323e36a915896af2fb41d58c2496ab0e5c39b4b51a456469c99146458c3e2d52256c4ad0c8a2d4c30c8b568c8b189c3108c8e895b18a430e862316a109ee256864f0c8a09ec3094e879d0e3c12c5fc497090d59362d6964cb17b0d9c1ac828ea7f3516c9fc54c5a8b65312c5dc48f13f519fe33f8486b17300bc15f91b08e83098c3a058b7a55622ccc5ac593095562ce0a293caa9a3172ca685409804e502287bd3a721ee54a2c58d3a10cc9621e066851f0052621ac57c16f111d62b60149720b157057ca9f55578086555abb7c0292ede232ac54c18d2bd9629e2d3916b893212fa3b9c0cd02a2038a299c5330a624b623b8c3df22a91b3e3138213238110663b886cf0ee510561f1916a86a310641a88414b14b1ebc6464bc7879a0eec5e351898b6a12fa3abc48109061d5a8aac411231224925e7c3ad078e0efc5e74c9db032455464e8c2ea667013c22f8037266601f451d84712f0d628eb2a882127b9603601b980ca64b) (ReplayFast.packedGroup 6 0x15342a5842d052a609c68b4295ad6207344af8aaf1a92623c6e04247839a02ec36d836306ae1bb4145864909bd048e6ba8339048e19840918dc712e2119c21d8cab2a860ce40e682951a9e1bac05e94492cf2354a375d4011a610a5619c81cd19ea0cdc19d84972d1212fc05e857d2d6234c40468109101a204c9f690fd21f2210c6a9919f037e5fcc68d41238246332213dc5ad097d048e3308d75048e1c4c2338339039a1bac36d836306ae0d9419b833b024602f4bb195812d12512426197790e6a16d402a827b23ba10f414a8141039e050a14ac9b10529048e3308d75048e1c4c0918338852b36ac68090f71a45048e1b28361024606a43ec82952976165c409912d09b2058c19b833b2c6e14e428b851f0286349214ac36506c206a4b58829519c22074692942b1a052076a128cef24c648ca3ecc36506c206a46788d3d2f8234ec67090f71a31048e23381cd06ae0d9424c98a7097e16b409186db06ae1cd46a2857d005e073419b833b022a1f646808d1702c652ec4378813108644b40df8183103a5b3cac1978b19dd20763dd87b714bd1f6608a857d1b6201042ae81cd066e0cec0b194bb1022204c8d48843043e06fc12a8183030a193c2ec85eb15c60afc9a08763247234ba389c339039a0d8c1b0835706ca0cdc19d8d05197a1c4c24b968908b612fc05e857d1a821f646db98a71b5a058ca5d81151026210c0df8183030a48e469347d99a825ac4a12471386720d5c1b1836506c232f401781cd1b1a1c4c05e94492cf236da389cd051a821c4cc4493d9319236b2389cd41281236da330cd75048e1c4c19c8661122a32d467f8d9d12e21f649b78d9e8fb320746cd8495004e022c19b833b0fb2023c40690fd2286243c65249158a8a0ce2487c18305b6050c242935a91ff14642c095828cc335d412383390a8a19823f2c1df185919866ce86611a411f8e06697408cc325c46a88cb50672009c0a780cd011a204493e906f065f0d1419742479aea198408d8da30c2a459c123443b804e00bc65542959a0234ec65b94251b55091e36d83570c2a1cdc0e68363048e5a2422d8b3b060632b414a42478db60d5c30a8737048e0d9421d42478c2a07341b18357007a091c14a8b3a8cc31f8c05e836306ca0734b4480550cc247723f1c7e30672151465a8d9926fa33fa3f1c33900de151465a8cff1a42009c08887bd829e4dd48a547138236368a361c69b13711986375861506c6183c36d83570e6e073401e82951676091c23746198c3a310221dc36317b5091e234846706c60d5c01e843b052a091a19cc71319d20ce4330836306ca507c02a433980760ce419b833513f21b0cc0282c7260a447c1518cb519fe34dc18383032476354430c942b1a4118666cf86e70db60cdc19a97f90f0e186483746c3839a1b9c36d833501624d8496986c32d12367c3c38d9920de57446a8471399d24c1c08d46c38162294a31ad819303a30d2123c615039a1bac36d836306ae116c39b860f048d186615e8b6488631d8c83341cd886207341568cba88631c4c67481cd0c6a1afc35c87130d861ef421886db0dd6082c2fe83570d821ccc1b086e70f32459c1568339066e0afc6e882a3060a0c2462684b7135e18644e9861b13a11ef667182bf1b8510c60e682ad06720cdc21846c38c6a1ae40e682ad06720cdc3de86c31ab11ef60e682ad06720cdc36187130f7a0732389c635039a0ab4b5f4635b00a07341568339066e18d43898d9f039a1f643f1854519a51f8e0e68d9f057e33a23eccd51057e337a3dec7bd057e0b046a647bd99a60af466d4713839a0ab419c83370d8700f4bcb8305054518d689f843186160a8a0e6c1cd0c6a33220e6c4311b460734361854519d11b0e68981cd0862368c08d80b114a635846bf80590cc61a5c37386db066e0cd4b2b8dc70d7a37543c08765130e266c4d083150756264231ac4311b46073431a854519d200cc02c866302361bac36d98e30bfa18ecc7284408c6b15146578ce88863073436d83570d7e1ae43608733086218d436182c50fc91b0e1b0836506c60d5cbd88dc722ce1bac36d97b50bfa1b0c6b04635839a1afc21886b90dd61b6c13f87e28863073436086bf06ae1b6c39986b91b8e459c3758339066a10c4bbe8713189a18d42fe4713839a0ce419b8712886333240e68339066e10c4389c30506220a8a218c1cd0d7e371c19c83350862098c6b08635807a4b7a218c1cd0d82375435f83570db61ccc1b086e70f321ae4218831516062c2c3d48b08886337541b086e70f321b6c3c0915d1eda1e943db87bd19150f962c28d90839b35d434b81cd0fb218d4218871306c60d841738339066e330c1558dcd09061944ba28ce921ea35841f285d90cea23fc91790e88e271c4c1b1836105ce0d5c1b28cc32f611c4e31a843106c60d8417381cd0d2e1c4c6648339066e33a493f92071b26205424b845b237e115415580170ca24992389c63508621f640e68d290e2617746b047138cc6185436d86eb0bfa63844ba84bb228918d60e691670c5e213c1b081cd22ce1aec358836305ce1a5c1ab833906ca0cdcbd88dd50c6a33a41558651121d18d68b3862f0c6a4512218c1cd08621aec6e344318862371c1b086e70fb20d8c17381cd0d2e1b6c1ab8339066e0cd435882ab0ca237346ea8713121e33a448a8c510856))))) (q (q (q (ReplayFast.packedGroup 6 0x189c1c283c107560efc55a8c0317160a6c5de8bc510be2464b1d879f0f861f046258c5f0a9e462a06fcbe30426318c31385d9070a09540f48bbd047609ac42c885f10e62464a02963b0f3e094406f8231206a1bec32740df98c658ec3cf82130c4e176412a831518be193ca0987bf206a319462582d30f0a45642a58ab501be30e2128c42f11de291c1ca81db0faa2ad41f583b5180507a65f185d904aa07a411882ff053907a61f6821318c6189c2ec8255206a193c32581cd06121c7412881e924aa3edc0868a4683d323bc523839503d243ec471429d87da2f8c631829d11de291c1ca87d491df26fc0f5850b18951f561098627070a10ac3cf963b122e217413980570faa291c0f488e394aa312c27f8c428fab036455a81df137d1ed61c58428853b318c31385d904aa0bfc1f68be304264954523810d0f6a3f3467e864f137e0a6c14e92892aa61aec06447b59f6e40d4184864e8e030a6c5c54271847a09c237dc31f137d178e29185568b8b205c048405180a211622b7c701121d0e8ec4a879882570c7c1f887d71a76554c3ea91a103d60794bd28acd0e8a04ac1d1856f17922a7c06c8a328adf15bc28589e68adf142c51c8a2087472f3451b80d9154504ae5148acd063e0fc43eb8d3b23224684aa981e503aa5e94215837503d61f542b797230e9e1d143a6873b03561574ae38715027e1b2436586630d0e18542ab812b150229ac5658a9d13e608f410985c50df6295c47185e282571ed40958afb1812296c07683a28f6b0ef41da8bf4825729740958aed01b228122b7ca29063e0fc43eb91911a7610ac1ad8acd0e9e1d343a291a12aa607940ea81eb2e461574bd2813f090e15bc17388ef146a2a6483d8abb14021ed45034abb82563e3254cc3bd076a28b252ed07b20de16647c44a3593da13fc4f748ef91de142c51a4a5781da56d251ac503157523be51a88ef0a16140c57b4a35847a09042858b1094530c7c1f887d71a761f548c891a12aa607ac0f281d508565e941ad8acd0dc61d3c3a68bad146a1d14b91855d2b8e0b9c5148a9914ae41ec640906e94532bac5148b1c94af2a6483d8abf14ae1ed452e4abf8a162be45a38bbf180a2afa5d6c79b2d2e184a566c3f10fae1e6254cc3b5076e2b3251cca390f6a0f3c83d4a29975a2fbc54c8a29180b08ec4774a35946a30342858c049a770e2c2154d37a7e64eccb454d35a34a5b52698c5f90d1d34be01795109a4f50bc9364d25891e24a42534d2387ba08ec1be93f09a431674bd04d1b856a41e268cc0370881340e24084c09a03166447b932c82b3147c0ac82bd2e7e14ea62ac48f18a933fe6418c850f6e308267dd2f1301933d6a80960c99e3596426d84dd23b2013c22f80370902149c65a93170dba1bba66dc48d0b1a336a677c59f2b5d338e35182b928f9337e89a9687088d336eaca91ad2a45334e3058c3c99871c94c4b4cbd8eb246ca090c1212a5d32de93496d6996b1c7c38e845096070b3458145138e4a16242894caf817a60e2655c6b1092e118425f4c5189b61bbc96c95da8baf149429392d9087e1374240848524d2181c2eb801f08a930d6af180a49863322c64687b7184d053e0a781671f1930a6b0388b497ff0d741ac81a896130b2c1018b0923d52fee1c5839304692f6e156947c8ce711f43394bd98a321d8c9e84b0f859e1974349803904062c3c8f54bd58e92486a445c36706b20a5a1f1c45d09b610fa1d1c3e30746065441d888a978b08ec177826a9787123c05288212ca121fe915887f299614ea5e0c2d501412eee0868514977305cca6f4bb780565c8202fc04300be187cb5c4bb58b021464b314bb389aa59da5d8c52f2f652ebe027846500fd2eae16493a522512ea601b933296c70acc81e4b61a93e4d9a5a6d2d70d212cce01b91c5258a110426792d896635164410964495732ae454d80dd13e12b8e1228ae3052d2cbe13395ce96534844a9147578a5a1e443ab8576964b54a40c9852126192c8e93a8f952e812c863548ffa96170ae47ff8b0b056217e47e14b19893214ac2434b178a5e3dba58ac4b709762732589c51f0b2a560a585c2ad05620ad432e8fb916161a4a587c237071a2c36384834a96170ba469a865d04064b5c32e9165250e0fcc1018db9272a00f467d82370d1e0e34320824519f20a5a584d34d046d2c0e32e9287040617e401e94e6960359bc9d0931c95ff1c945ad4ae386b20b9a570cb8525522cf2557d21109412a0e16d8a73859e5972538d65f094923ee28c932d0ec6160ca5788fa94131a8ca3f49d38b2646c24e8c0ad132103ce079811e936311acb3d49af82ce46ba4d0d5cf29c21294127825704be22c487e80a507ce60024cdc69b2cad26460bd915092eb0afc9034971909e172ca6a495f808244aa493c467088524561318fc0835f06bca72490f872e1cca07dc3f901f5207637b83c3068d1f6638096ac8f3b0e64af880712aea082c1b681a70c2a0a5a381c7032725040e08195328e27133473d46ebb182463c3484661a78e17e49ae949f0aa25a3a21dc4d52c9d0d8e35f979484fb09f4026804b2e6109f603d807d04fa43ea19cc48f1ce50a5606693f6824735d40918247848e24546d14247806e0ce40e680bb08d25a2426184410932477401f82470dce0d843ce81cd0176131c36d83570dda1cdc26f85b50b66) (ReplayFast.packedGroup 6 0x626a559c44d02225ad20acc76b02b12ab61a296e511ad2a7eadc84732a352a7626a844481d741f42bf907e81cb03ac00280e492bb117c32d955e8fbb267c4ae83b513310faeb9391f085ff1f741cb86fd07d60bfa54cc7c922d118ae2ee862b2c8929ae245955494bb2ce48bc8b3a948f00b45234a5b886a146496d4a579cbe09747134a558a460e5209ac84f026a238a523c14f012528e6249804528b2440c0c592d0946f335451ac69b1662522ca6b80f11469014e24b845b08a6014c2284a3587ce4b42519d29d14531264379476d87861db250ec13d029d2856b5c9791240d281e15e8b62940b0584160809093cf05bc09e49bfa3d63eea4c2d0cb20b21a74864486d86ba21b23fec69d20ed10ae1af836b08551db637b881d0ffa1db2492c39304a2089c9e14921a34a544a48cc28d0c9d222615b8ffe88530d7c1b5842887b7397471c876b1ca10e861ed88890741245e83c8eb9130a2d9a488c7190e361fa239fc35d06da0a5a1f9c3f3250d0e8639f83db07620e82122c245317a0b9a452c0311149240624294c886771aac19d46619242198244ec3c7178d1ebe3d7889c91ff054cc434127824e048a477c499319923a605995ee870b1bf41c248e388d234621f8c3f12e59006e00d9116814f009c0534335866a33e21b9d76d06e5229615d88a491a700b4ba648cdaf323f4a44ec697193d225ec25913e824f0ae409343d580520f5243bc2c525d121d601588cc8b870d5cad9442d855e51da1c5c1931edd0d4e25b85c284e70e2c1f5842c84db09cc1a9826c90e70ff48b4485f86b6452240ec377103921769c4910290b323a430247f582c217123ead4fb116a46a4af047bd86ee45523cec59b1a4909aec04885704d51e5600882148e03096c99246e7a68a535a308c6a921b5173e9d3941d21bd10f60278dc487f750fc2874395806e14ac8e2988108810cf6b53952a86771a7c832424387f60cec08b8119006e10f424d91c508820e5407e84dd099e03540b8819b2e9e46ccb9b85750ea245b48d583f7067a172c0da972d03e601c459d92cd1dca548402b8242887b0cec08b8037238a11041ca84dd099e148c24380d523fe17340b88cb687f716ac1cac037238a110438593b68487184498c8e5f087a136cb0e8701029e136c08b961d087a1c0406a84dd0b560e540ec81db0aa207248dd857521d65cdc12183610dce07343f88798848704643ce83fb0f2a43ec96a824300f90fee37787990b9e0fec155479d8fd61fc43c98791051250d43634701811616ac037819b2e9e5cdc2ba875107ee4be4a1a828905b23ae45c18b8109fe2e1a37dd2ab1a5d1846b0e8105253e110c8e28019004a35bca7f95090c221bec3808e4b1c1a390c6fe814f091601246b247018e023e4c3de8f408e0342dc0a798768c23184462646fba28a3b92379c52309ba136c69346cf8db25ee2344c51f02a64982325c19b1bed183e2488049031a02949f49246825f162c097450586b60d2c9e2441989e2557c27943f9884e03021f6c6a520cd08ee11d815d25610f760b488fe870b1f74487438187020e145cd87a7172d0e565558ab309fe2ab21c2c7ad0f7e2e9a1c0cba1174a1ea45ca4253809e094c3074141a3ae05021a3d66f2f2622a219ec46b16650c569c1914509aa1764b9f853c8613469c91585990ec65dec989429d8e8a1bf43e487808537079492a428387fe1a5c17b896884775b14958816b1d1907a63a5878683772854283850b172106d63e59168835f0a0c01a8081303e0e3c11740d1809603420d3c4190ffa0d1a09ad83d263d04ce1ad935681eb1a2c95b40df98c6037c5f18c4b053a312c282963d1871037e6318c4b01be141461c40df98c6312c60d87c301ea13fc621871f0a16291c18484cd14764c6424d813301be2d0450e8071137d037e63189250c2a1bd419e838101be49143108c5318be316438585cb039a562c3778bbd0a5a069c44c8875068e082ca8284868267318c60d8c4b0a16291c3e180f509fe310c49283090dea0e0409a8873112e04cc0dd8ab504761fac83d413585d218541a3820b04ba2d041cc9617120104ce60d850b148e0c243e1838129ca104c57a83dd07b62ef460189bf03a207a41cc8b4105360bd45c540f598c6306c625850b148e0c2437a87c30702244448c8873113a0d1c0998ab5037606bc2098af507ba0f6c5de8c03137e03d40e8957516820844380413392322274631850b148e0c243e18381026a325c1a8841111a62bd40d583d9026504d663183810dea0c244888873068e246444e850b148e1f0c1748315035606d44df8af50f3a03d45a082ef04222ef45c583f90fea025c06281a1093204d49494315a9ca104c57a83d907b60724099c0f5180604cc0d0430987820f0c55a823b18c90c062a885d28477141461c84ff0aa21c1c11d42ff88560b248db429d8a16291a128c393061a10a211dc4df099a310a0f4c50b09fe291c7b58c42834f0f7420840df97c6084c63186270de60e143678c6503d20d1c0d388770f3e1f0c3e0885d1896317c5e28bbd01be2e2c18086890475037e631862717c6084c0d387c118be0e14379834710ee1f0c62588610f3e0bd406f82c30cc608ee4df84bd0d91037e06f8c1b17c6084c63186270de60e140f48347034e21dc3e0885d18be2f145de830b137d07a63678c650426)) (q (ReplayFast.packedGroup 6 0x2b9e01b827f1a491b9e21c8b6080bf1b9c02f8af5177a00dc573827f1d2a3ff408d8f110092351cb828ff71a7a148c6928fff0d362cc4a70948b03060b6c27092ed15b2120ca2391ba9a4b0b4c9ae85f909b6527c349877704092b9e02f86e715ea2b9a66acb1712452b9e74a8fc3005e2b9c66a82bf1ffd335604792ab11663ff4b228ffe95cf3a547e1802f1e2234f47fe97051fee148c5d590010d4a2b9ca3f49d38916274a65bc587236108d6235828b006e17cc222963d04691b9e5de805f19aa4b9c69d846b006e3c4437391c5088217bc2f284db005a0124245811b1a8e3f0c37794d9057e5c14a54880d1a6646c47fb8f6f21fa1a7c2be83a728b240040c187750ead1b9e2458fef1f86164cc5c405f99aa017c7e88cb71fa22c2c70c8fff1e224eec69286e71a6534f6a5e8fee9a774eec7ff4d33ab423f0a692c6a91ff933e61c780f2849f0d141274cd595ea3a5265bc6a3161625da651c87706412f367fc8ff0869357041a44bad8d3643ba5b4c519155d2bd65b49305179a2ef45b4913f175a0b2c7ef8fd10cc63f0c7ec8af5068a328a5d6cb691759328e2358c65193f0d3c4c948e191c24dc25e6cb69260a2f3264bc8b32d492f367e88c970cc62f345de4c97977a00cc5b49117177a2f347e74c8185b61a5ca704c6589ba17bcab54c638d3659142ee972896d32da40568bbc96d33f445b48fde980b2e9c4594c038a4260825b4cc03093e031c0198f11180a2d1c7ec888916d24b94c308b090bb201247fe8fff2c8a538445982db234e497c62fc6510ce92da624f80c7180a3f647e18b6915eb22245a38ffd1ffe59142ee825d15e92da624f80c7180a3f0c7ec8889168e11acacd85e50bde0d3c601938309b6127c08d8d4724d249ac3778345090e2f7c5b4849d0d92025c62cc5a90eea178a602c033059e19749dd934f267e0d3c7e18fd9055e30147fe48f78d461d942c688f70cf5314e9c888b09887164c5944c398d46122c606cc0d0949306e26c8aae981b22cc91586889807300c7e84c0982d640f2601c49f018e300c5e6cfdf1e225a8c7f78fd9179a22245a396a3094a22cc45891a721fa440c16d8fff1ffa1dac94b867b0ca2177492f8fc2979b3f645a398612b36176425288b3234e3ffc5e69732980b09741a28b6900ea2bf2601c49f018e4eec7ef8f111fb24d3c5e68c03116622c442690fd22060b6c7fe8fc314e600c412e971e9807549c7fe4bf591625a92590c6a316412fbe2c992112d4913e647988b3116248ac29e84f90a752f8e5c2809715612f367ec82af1f851d563aa82a895db177412e8aec978f10ec33d4bc58a32160429d49958a32160429d912d13292efe2ee8158977b017c70c4bad8076445c7ff4ba7904a213498d4b9fa93e2e6e3579366933b232c93e80e48a4b006c539424f869e2da202fc99d00be093c7ef802b0a4a3a524cec24f133a3f7c015804309163c4401d844d104a4b3c08888012aae2284a148fd9068a03940a29422963b0aec83c42698d4a595a02fc26900be093c7ef8e951ffa4ec4573c2bb1fb10cbe5cf8e8c80bf093c4ce8fdf00be2b9c58e82c700860cba58ec99d049e0b5401d8bc1093e015c7888b1d0cba1a442a88b9188de4e0a58ec02b0d2e637a573c05f049e26747ef8043296a0b1c197c32b007600ac9e59613028a41e47b780cd065d0e1e0a88b2480bf09a4127805f1fbd09ae2b094f680bf3c447f7802b09163ff4b2b805f2a1d09a64ce936f1ffd093e4ce8fdf04d6093c1c38ffd0d36328c1748e951a864ae430d82691e210e1e7e1826b00ae127c2108ffe80bf22c445a88a12352017a127c26b15ce3ffc127869b1ff9093e7ef899d04d62b9c7ff82e9049e350c7888b1d0bb209a66338b3107ce328c30188f3116a46a445c87f90e2a28d4170826910ca49cc1c3862c963b09ac02b849f28c1093e6518715049d2b9e1358ae71f85093e47988b121fa34fc7869103049e5162135c99d25ce3f0a127c02919460904ae6824f070609aa292d49b29b1134e29284db09a526767e88b1d133a2d1a5c5d7eb29c52e1e972803b0be62c224cecfd117163f7c9b9899d1d292ba620382fc933b3f7c5c5825b00562ba4ae686970d56046c4ce85eb170e55aa5c5cae91fbe2e2c5c88e85004e526c81e8b9782ce47ca5c8cd330cc23eda5c5cfdf15d2046c59986970d563f0c2fc935d170f351c5b0900096cf17e434a4b1d96663f7a574cfd11fbe2ba40218b1d168f1a8c7ff4ae99fbe2ba45a380290b262d9a5a3ce8d1f92009c58597d095d33f7c5748b471fdd2d9e088955696c70b3cab584d527961a4c0a297d6968f122c7e88b41ace644724cecfd1133a3ff2574cae91f8662149e34b3380862c76bf588f295d32ba47de4b11a91a5a4a587c16d25752bee3b58677244a5ce257cc1110b0e556257bc82501c12686020848f0056268257ac8b31172469c42691d115db19ec10b83c305f92bae1a7813b855e04ea574c5f9161d2b9e02b849f084108161198231040a1c3c3774633acf23af21c6c65d05550cce19883330fe50d36387838d06990926124863322f12b762be866300b21adc3bd85e70bea1f9c9348553293e5e8a56dd27d2dc92b3699091c4957f2afc56e8ae705e22bc255fcabf15b60bcc56f4abf85de0bdc5744abb8e164a0255ad69d2bb2213c47184711476) (q (ReplayFast.packedGroup 6 0x1246ce859b292222cc45a922b23525f1cc3092a11c753676c3098ad1ca936662f985d509aa6184245805f093e3d542cd9491116648acbe38d9925ce031a6ccd151028a54fc6fa4d438c9a122c02f8d431b323b8c76b8e6f18a7314ca484d999dd2122c02f8ed9292222c487e938f1db2122ca4888b523524eec9518dd69a87017c6a18d9921b2122c9e385f926ba051426a93230eb21974b474d99893e61849738ca69a87432424f90cb30c245349b780c69a433ba46908dea8edb58f49384007800e47da393c51d0ed91af60b295f48ce71dac3398d4286d75c3cab041a186e20dac0d092008c9b0d4c02f848b0b42128c45a88ab1162228487e8ce71d4a3b946758bb71bd600dc235844109aa043428a87211ce6440c9df85ff04823664759828b0c9a1af477587271471366624585a1094622ec4228d919a823aea6b5c34517d134762d2858f1dc121d61d396da881702b496543d19f2a21d21a9c35308160f424a2c34502ba2794bf3894498b354ec83a440b80be046c62c8d1d176e35ac410840b283e418c6bc8f852b3611ac6dd8173270622c426d90fd25b251640c183a72db1102e0098049010e122c21a86a3056636440b985291b76538445c88b1116a0b7c16e91d121fa2284a2c8045277e060c38a813d019600c43fb81fd0c0a23ac441840b04b20bf26c8cfb11b76566c23588b30bb24e0c7c68825109a13545564821904236ea6b5d4571b76396c45988b10a46209487e93f328b238440c18173027a38ec065810d2f6d347602490351ac6515c6dd9031116222d429190fd23524fcca2c8f79030605ccb6c813d01a64a847138d912b35316602f8f23176e380462c8d1d1ec23cc423585a1028e02b49c189b50a9a255a68ecefd2e8e3cc262ccbb71c021a8c7b0959b08d6489c2ec938311661354412884d155a3ce2416c02b1a390f461a9805f105a0f44245811b206e43646e785a128ae43542918d991cc2566c23585d9270600c408684d509b634dc96c8fb302e635ac6ce84ab0d56316486e4d9d916620944268aad20f1366601593d9022a200ca588825030606147d98173027a41e406597b687a30d4c1e8882c9afb127cc5043d180be36641e89443296a397a1e8cd9b093e62849dd906320ee1684a2b82af080a4344291810d068a0574b6f883f107a209492c90fd2f6e0f449f9945901960e7c6be8fb09b3740d49dd8e269b33122c02f8d991b3600ac08a94b1030a52d4b858fb09b3752d481a4d9980ae017c24f80c7023a168408a8949129611bc2f591510a9a55aa410c82127e520b64168f649b1b1014255924d2dbd35864128874905b19741678d61059e19746c687d5105a397a6c6c2cf0cba017c24f80570056168443e91a9116a12ac34b869100764f2c3ea85512fb135863ea9034978734ec8338409207920b69dd8f608fab00ec2f5933527951dc62d2858f20650d4e416805f1ac236341a987d51d4a366417480490b365a945e188b31162062c87e88a122064efc12082e110ca239c3c78771057a1dac0b28b509b33122c75994db1d75364e3518eb29b230e9c96c482d86a61f5473947718916524445d8845116a22ac459922b0b36057c08684d9105a5a840e3851528a21dc26c6c3530faa3b626c5d8cb117535861a987d51dd1050e07e814288ef032c23b4d53820a47ba3eac05f0faa35846a98d931b1636342458d909b17017c3ea8d611aa6362c6c9cd93283e403a6c9c48b29b640526c8d41f207a281cb788d7e9b1b122ca6d90769b17122c235959b2706362c9c184d50916507c81e876b02ca4c8a6c5c4d50bb2166c3519523056622cc0af96849aff1dac2cd95f7116648ac8d392fc9aa7358402f8d53206d35aea0f90649acb057c9a54d618faa017c7aa90c9283e4164816846b27061354acd85d920e636ec4598825109a2ab26a4d0fd1162489a556c031055e2ab25dec01111ad1f5602f8bbd1a921f54713805f1aa238ea6acc76b00764e0c22184d50bb24ad4be34d53a0f235460b28d4f868a20b62cd84d9021a473c41680e49a93017c5de97f71c01350e3b592189a4b1c5438b844a977b017c5de902c955b05745564bbd976e3952461c4052e2d0d4e02f8353177a230c9dd94431cde0124a2b96a531762f0c76d88b11a4a39fa69fc01928d934960c190fd22060b6c5d8d38700422ec2461c05f177a0d4c69288c326de0d4a692c05f1a920b54245805f0d6600ec2f593cb088e1a540a284d51a492ef61a9936f21911dc61a18770918740d45db8de686a7017c1a988c3177a34869dd8ee4977b0d4c69090351d5e2ef46f34d21891634fc5db865d09b23774a4888b32456059469093231bda1d64357946a9a7f62b46ed48c38916017c69f8033277640d4a4888b3104a230c9e68145207a0d1426c8d429187122ca4888bb108a22d445588b3104a48ac2cd866302be1364086926101ca4c8c28a8ce50a3a0d144614d4d868a039269fc05f1a7e352681a8bb71cbd34fe02f848b292222cc9158d3e9a8704340724d41880a5b7a69fc59b0bd62d8e32e8b6286a73b641a993bb21910d4e864803b0bd6110c81683531a7b197489243538b421a5c3578353095610bc45a91a91a7a57cc7164d3da23a38dc20282af059e2dea69dc405308934ce89084869a4b1d649914bbda9f6523488e4af5811251ea02fc05f1fbd) (ReplayFast.packedGroup 6 0x112404583530d5211240fd805f1f1a1be62d08d8c8c7749346a0442983f6112402f82e900f218ec16b9079091604342d0956911850b5e24f93c726ba17e416b86610a9a154438c871b08521a543f58b870d9518ee22481fb00be022c1a98b4d089207ec02f808b06a63ce435485e1821a1684913924d118507ee2f08af703f5178603c81fb259a38440ba888f259a05d49e582ad0076122c35184a511724744459884d104a469c2f08df11bea00c40668aed02a20d146fe80e918ca13541a7956b270618ec54d45e18112122c35184a51162228487e88b923a222cc4268825234e22ec21a804929c251649df937105ba0b7c0c780cd1c4e09645768c63197a41d212cc71500621fcc3fd81fd0c0a23ac441834304b2085c17e85d906fe111c198c4d501cd07ee1988fb303f601e2198c07902ea223c01d81fb019a41e40a883310e8640da198d2cd1cc107ee966819185d235f2087c029019a0224245911d04b61c04401880116f20cc40fe81fb104a21344508191031e4efc38a860511ca23ac46088830686043c10b80e70df2178203cc2a700f22a0c5fa89d120b12fd61538fa7089201e402f808b1a862d341538f5495070a9c7d3844900f2017c1538e5528563d5246bd5c91ca901e654180ab227e0b2c153902d17222a0c05582a70916082c03c8f89068a2fd47d1953d0bba22cc426842d260a3dfa03ccb91150602ac9e48145054e033403c941f0062082c89f82ad091640f41a28bf520aa54f42ee88b31162209442688a101d2038446b84fd2d5d01e60668b91150602ac9e48145054e122c35184a5116622c4412884d114241cc018803b068a30e407480e104aa041427e97db00f12e4654182a7015644fc16790ca95074c1c5414b8ba59e0444ae94a83854e2a0c72a905915ef010c5c54aeb82222bdc2264a83a60e0a9c5418fa51f123dfc01d8b030cba0b3c5398f75267e0a4c7d58aea96830d3c57e4a8395060a9c8654a83819a00ec1538b03279a05145418f291e3a37e43a18f34950729cc7d580cd011240b40188e55264e4c94541880094e700ec167865d267e17ac2238d3d0d2604949bb474384b644741578742854f11241538a7300be27445a097f71c212d061538a730916112402f9491116648ac0458d430c2a166c4e8849f172129ce98382a7854e2d0464f8d9d1f0a122c21a8a731166171c2524c9f96820a9c64f8e0502f6223a702ccb3059644fc0558e109b3b2c0c1534c9f854e2d04a9388b3091610d45394b41854e022c2248d431682327c7c198611c092d062458c9f16060b2c89f93cb015605146ce8b410d460124a7084a505b622cc8b291a71f1a194494b4d9d9c1e41e40b5953e968354fc6f74a7390623672265c4cb11d61812503d03d140e38da153c2a7193e3e122e3c69b20c90a9e2e382a714e6327c7bc84491682017c0af859b2a4e22cc3548fb3192f0acc2ee8bad89b25a125a0d52711662094426803304ba0e7c8d3922b279205146e89079175a11f49304a739966549c45c91d1116621348d386a914e6383c70182b315da381a539ccb31c4e549c4598825109a00ec066825d02a630e464b42a78b8e0a9c64f8f792a4e22cc915844926d6017c2cd815f16c6176477e80d784ba00c4a9388bb108a22cc42686a9086a021c02494d705b629cc0fc82190436005417680d7038d0a9e65982a71c210e7e018816b055e0d143ca8c38854f32cca9388b121fa22cc418848b086a2bd48fc8651073e2d0416782a705b6440c6f84b41aa4e22cc0a980cd007632cc4268825006209745a08df518730abc1a2931a9683122c21a80491681171e04584491a86171c70680ab207a327c7b88c391f052fd6acd846b17e9383664f8e059c0a61fc7774b418cba0b3c90145c7811611246a185c7193e2d0470680ab1dda3be461c8ef09c1b3bb46f7882d1df52d0664f85c716824eec77c4b41993e171c776848b168237ba64fc48b11011c36386956a992f41e44168e3a9103164cab386888e870d145d388028b8f022c2248d430b8e22043a180ab193e325c7bb4c9f815644fc15693c9028a122c35184a5116648ac8d38fb11f1a11ac7064c979f5e41e461cd59b08d60d145fac5ef193d13e68d3816b0ed64a5c23e84f89103022c2248d4326d6171c3a1d87f1c21171e64b8c39091610d44188af523f21d0c5fa90fd1142440c9df82dd0b8e181447388809ca302ac9204e378ed6318a706c76b308537de17893269903320419046579106195a470c04911c13526245912690b3122c015932b04b6517c401880116f20cc40fe81fb109a43f44508217220653dcb5c833f05be1c5c0788858969b4fcc3548d4880370b3c32e801b169923f60b788fc950743f40fc8a832205379e6fb8dd71bcd37de6ff911b1e41379e80a911b1be9376e8e895a89baf166c34d86729bab3c546f9948f1e5d374615982af20f12e46b7184d51721371e2c390c09b8b1a6c35490569b871aa44bc4dc19e5e37fc88e8f209b73164c6d64db7a34e4cb48e183089b5b1dacbbd92969b57223c7134da98ed641ea6ced5e715e936662d08d409a8719346a18d991db2017c326803d1dca5fdc2f98deb08d60a1c22292e7093e03143b680809b33017c6cc8f6100924324245907729b6418c52980ad30aa397a339c67308765f1a6ccc48b00be17cc2ea84d51b32)))) (q (q (ReplayFast.packedGroup 6 0x551c0c180f1027a032c12c92cf1b55019e033813701ae4d3c865406781ae019c16894370116112406b807900ce02646a1805f026e1a6c46b4099816205bc04c406780ce04dc79480d700ce022c224821b1a86591445c91d11166469c09b86631b8a017c79a82b72e225c7211fc5d918bd019e10d813720b208fc04584491a86591445888a1277e04dc3318dc50092538416d805f023601e406b9645116243f445c91d11166469c331925f00ce194415b971d0c3619d211fc0d7093e329a10dc07902de223c06b413781ae086cb5e8449026e086c11f805f01ae4d3c245859b094622ec42290791a82419211fd68d1721086e09b80d708920a9cc57805f2fee4d3c730413781ae086cb5e808b0892035c10d8e511a860a9c2248e5100be5914459922b234e375c45890fd0d36046c3318f3900cf00e410180d1059644fc44798610916127c224979f0092029488a948b20ea060c16d84e10a5e1b1c6c19165054a4974241865f23762dfc09b83a50af61b6401196f5288a141403387d314b9086e224808b0436350cb2288b32456017c8d38dd72fee38ea10dc0d7315e0a9a06bc21b01ae3d5210dc0d70112112410d823f06860d4c27c805f0b92510c2059079028a353a2e4c48b0892022427c805f292222d48d4911b1c0113e60b78cce86a70d0c10d80d709f20224224968d00be0d4c044848b08925a3402f949111724744354825d2c023ce227cc3430436122c22484f900be524445c88b523a246a488d8e330d520974b008e3a89f308fc10d80d7011205bc9e582cf1e5e32cc6ff434381ae3c8a11fc21b01ae022422486632c8a22cc45a922b234e46a411f805f068610a4503941f1bcd10a62ee859b2c8a22cc34d82b302be2eb21a1c21b2c8a22cc8d384490112035c11f805f0b361a6c91586731e2d08feb2288b923a222cc42691a70d36198c0b7968d22a24f2c05882ad1baa32cc6f88aed1be9086e04480d7011611246a1821b02de4544058968d00764f3424596731b81086e044816f22a202c4b468f231c0220b479841fb8052517206bc23f011611240fd8d4300be00ec06b8343219610a4a218bc1028a395401880492bc20424131907310060d14412884d2baa039400884d52c9e086a214c44903f6017c0458d4301ae0d0c82c86a92a4e097445c91d12c0241ca1a1d02d01af08fc22481fb00be122ca4888b5117646a44228343176e035c6a89079288638ea06bc44900be022c6a188b9116a46a445d884506864744459922b01ae0d4e6a8903c81af1aa412e960120f2057c2cd8b630bb2035a1a1c04925420d0c81b94431c4d0d0e2cd900f1a82405211fc08b089207ec6a180490d3629ac301948b2c8a22e43fc88b3109a209402f88b1047e0d0c81682e902150d0e17480490d3629ac301964511721fe4459884d104a469c915948b1162375c0859014847f022c22481fb1a86591445c91d100be08fc82c902d04ba5c74839423fac8a22cc8d3922b0892017c34d8dd70b3608fc0a2903d192e405211fc44900be591445991a72456375c024869b14d6180c45c87f9109a2094a4588b10cc6185424f91512796031c15686c7202a042c0af825d17c601d453f41fb811205bc66781fb068661fc82c41fb868607ec416902d047e40521a1c08906865a34719434383f60224b468e551c7608fe24586a3094a13e445941fb847e07ecc3f90ca847f02240b7968d279e39820fdc08902de4f3a044c48b089201e40fd8089068610a401c835300be08fc52980ad1bde010c265c029296d0d4e9048eee86870d4c0148049091611241a194b700bd0d0e1a1985700f10d4e1a18089099608fa1a1c23f0092172404481fb00f2022c22492d300be0d4cb22869b116622e4458948b14d63de4412884d0ff2180c085c71721fa01240438435006217741998a3902160d0c130821b0c5a004427d80e68b9308fc0448079093e112421485e11f6510a622485c900be10a402180570112022c24f83530c2a00a4950810910063de4412884d28c2098c2ec8f8d068a5edc008821a8b9308fc96980788997294c0568e10885308fca0f80891c2108fe0fd8f85011320843fd84291106082c0218089086a0334ae492a100521a6c4018801002a2284b5c823f0b92132a441c1ab011611241a9869b2b9120864418821283e3802441c1fb1e62208641087fb80f2112402f8175199e07ec79880790892017c0fd87fb110640f401480cd02a22304a7884d5156523060a8802902ea0334575888f068a402a441c0cd11c2054481e47fb80f2112402f92cd03f638ca214c7fb283e220c2148f6528563982441c7fb085201e424f8449288617844108e0100864a844018f231ac23ce23fdc42903f6208479845e194a602b4a5a8420885301e4224805f02ea223c224805f00f24b4c0fd903d00f2112402f92d3259a07ec24f842931423cba214c44900be01e496992cd03f601240668151085238c48068029068a2e2a214d2d3259a35f20fdc44903f6017c214848b0d46129445d88450bc236647c645e1885207ec24586a3094a112402f88b121fa4fcc79c86a30bc11c06133971c885311240fd805f05d201e4214870105ae41e420290790086112402f81092542057440388430b42071a214c44903f6017c174807908521c0416b90791c1e61847d787438d521be2380c42903f6) (q (ReplayFast.packedGroup 6 0x7f441682bf05764dbc83c41fd821607f49b782bf219507f6224805f02160ba40fe825f1ca907f69dd81fc8c0b071c0828c4e8b33166434f8c54865303bca5e8f54836b1074ba940ef81de112418440ef805e042c07786050d5a0aec79b80492e0a41d40da80b70a4638e45d58d4b31bd06d6085848b089241d429185ab1756352c83d94a92af2167c7c58145139653040cb819b065246cc8cd81b50ae91ab63028663005e042c174848b011e46c4a3e880d21fa228446b93bf2206516412083e70b3e1ab4431890291af00bc245947d0d2e46c430280ef02160ba409185870b3e341c7ac8f630f1f2b745b094848c0b03bc46b8f61005e122c8d8808f101a2284aa38049102249f424594290a020b9483b40ef82164dbc077433f8b3e3992077c0ef11ae012408582e9005e122c04791b103fa097c4068811114249f4aa3848b2852140471d82e5868a059c072425f809200bc0428435011e30549c5880d04be095c87e88a10666440ca2c93bf07ce03b438a92d083fb042c024802f010a0ba4245849f086a023ca3e8815101a214c87e88a10666440ca2c93bf2a8e0b6c1f38715048203c4a768b5905c2219447388470f1e181419f81fd043903be085936f021603bc46b967c81df3804472869705d2048c05b828b006e11acc3e979904fa03bc17292fe91cb00bc245947d11af0afc58e48c3819a2382127c0671ce5042e085824f00ce3aca460d4bd20b1093e085900f20c6093c719967d11070aec81e424fa01e019c9dd846b2b3641942f782bf207a0b6412745e1a45614da1d0caad20e90d4e1d883a08217042c2f0960d255622cc158802f091611241a98883219251fc366959d23625bbc86890db0afa16843bd852300be155c0b88f611f620124a544883856220b601789d286a7583495588b305624dcc0178067105a21649dd846b238a17bc1a982d9049e41e242cc48b089233246668a091cc217aca3f959d115a1a5c732805f173e5e9a416c2b126e600bc2458ce32362164c72a93bb219517862f0810a8ff70ad487447d18fa64eeca5e902a8bc30a9c81b8d9b2cfa0cf615a9014821f1dac37091e48217042c3fd8449021e193212cc4e7138d043e0d58067091609646908043223a178440084e709d243f445095991d7639cc157911528b2043c42c82dd05be06543c788e7107109660338ee5091610d435182b3105a12946f588b3117222c445d80372b36469c412884d23a243f44508e730bb24efcaa3808700920cf488a867b09d23b7c16e82df0eb209648d980cd02e23a0a085c7fb089219340338ed900ce122c2c984a3116a46a488e8d2100ce3b94159848b0b26128c45a91a9223a042a095c70f09bd042e351859300ce122c6f5846b021639cc0338eeb1bd6122c25188b1114243f40d58049067a4454a2c95471dbe060c27085b10aea26d46228b830fa204aca978c1300e2105c59b4821a34e48ac3b5929702d61b823fdc0671d491f4ea5e8e208d9b122c65b45f1a97a3c722f0c48b223a4ce4a7b45c98d5646f2205c48b004e338a1a9c2bf005e28221a1c8ad00bd0c26aa8805e854f1a8c15c897684371a7c2c68c54827f0ac401786ab0b323152085c5992a4622cc68083090bb22a72044c48b05721a8c2e24079805a338a033c06700f200eca13808881af080c1658033050e08cc91e85f1069614141ac82e7054a4a6492e407981ae01e479840d780ce02240b9803b279a019c044817300f2035c447844900ce4b3402f808902e64f2c156808b0c9a1aa409f810b1e4104fe2248067259a017cb2288bb108a366479c40d780ce02240b9888f00f23d94791882d1c0101e6033808902e601e4c2f8449093e019c04480d700f104de30a826714ad035e0b982cf01ae05cc29482cf2252472ca7f849c81af031c04f40a182e64f3a03cc067011205cc44780d720ca019c03c80d7259a1124045864d011205cc01980a1055a017c35490370217097491388b91bb641e206bc06700f24b34224808b0c9a012434d8a6b0c06591445c87f911662134412948b1162017c06b810b201d035e0338079011205cc29492cd0892022c3268b310306591445d88451172474409f805f0d3600cc05082ad093e0a84243849d01ae097463182fd0eb251d469d40d79b32405203cc067011205cc44780d700f2419430a849f0892019ca30808902e611bc9e582ad1d361aa43638ae081af01e430a82930092019c04481730a52127c2248b312c8a1a6c0c188b314d604f48d385ff00320284a2982ad018e18540b9852928c21764237867b27061d642ab85b72d0e1b3459d407980ce02240b9888f00f102c63ba855680f3019c0448173093e454406393cb009201e4058900d1c6200ac96796790222200c82e882529fe53c483c80cb09aa035a058ce6100ce02240b98449005202c4a7f85ab236653c40cd80cb01fa15d426a83f120f207c4082914b1006209481b80d7868a039a058c02900ce0224bfc81730a52122c24f8449093a121c294926f05425b64a59818303ae034c5bc944d04b6357204cd30b223901e60448079207a019c0b9849f22a2031c719900f005259e4088844d068a417c41294ff29e2032c198407980ce02240b993cb055a00ec02480870a52122c21a86a329c2129416f82dd116622e445888b51176209442691d121fa22848d480a5277e) (ReplayFast.packedGroup 6 0x128a08cc0cf00ae112424f80ef0c2a0a4c1318067018604620f6c6a524250466237896e819f09c408c80ef03f2122c2c984a31162228487e8535019e023c033844906525c14a2c91032a8e4efc76f818305b60f9c27484e50c02180c0f6805f12522ec4741428589b22eea130c7290e460a120f6c1831dbe164c05b81ed0d2e1a9477584270b624c0c1938077136907b605b81ab19d6060c76f80130b26128c45a88ab11721fe419e8eeb03da0984423830883db02dc30a87250c5a17642ef954909aa5a1cac6897b13aa041418d81ed135605141bf943317dd0cf635b85b1139509c608c80ef03f2122c04780671d66097401b8593094622cc4268825073e3aea0fcc1f90233023c08c41f9819e0ca40fc808f00ce3b620fcc1f90cc6016404780ef00ce112413886970d4a33b4775833d00be1684a2b8edf0b52521426e949f26ce3aec1a78439068a2f7219ec2c906a109c60fc82e90092198c02c808f01de019c224973d006e0cf41bc805f0b4212ac45c88b1116a1fe487e88a111564efc0098ceb0c0604341a18eeb2b1a135422385d904e228e21a1c6b70b52311452c807306850de6024973d006e0cf43318059011e03bc30a8067016e16ac1a18cdf1dd6167cb1043438d6e1deca4289b90fce1b9a19ec08f00ce3b7a0fcc08f01de019c196808f01de019c224803703f2017c2d084ab11724744759825d2c023aea0fcc0492e7a023c077861500ce127c0fc86cb19be3bac2cf8725190616ac76f41f980925cf4043808f01de019c24584350ef616dc7598edf04ba52142f18ebb09aa05140b88031055e0d147419479019a0b6c5d380e91036228c41194592a8e1fcc0c184e103f215d4875838c865b1aa475940cf819e0cf2184c83911020652067c0ef0d3659142ee88b90ff209c418480ef2c8a22e43fc869b0bba09c406788b11142023c033832929164efc38b8603146e591445888a1277e180434d948b09ca1c5c02494e116620f9c45c87f90bba09c48e888b3109a469c245825d056610a46808aed0c5a318c17e82170e461d74209832d0da10ca6047824e819f033c194833d811e019c774432981de1a6c2ee964511721fe4138830981de591445888a105d2023c0338ce719d639cc9df8603146909c613087290c59033e04780671d66023c0338ee901de0974354808f00ce59142ee82b318c618ac45988b9116a339c6758601234e21348e887f915da19d410b862d08fa195437a87250ede139426b80cf086d083634d98de811f52f41848271041a0ca404780ef0916112481690310a460b245d590390d4a5674a6b948b11620b6c27090fd20125164a2281830aea16ac1a14329811e03bc106830904e20124174848b206e1a6c59894e1291629ac07883e70c060b84433883b295222b40ca4309ae0a0832138c08f201e03bca9388b32556023c19e90e8841b023c79141fd916604a6955919c811f52f4077808f03fa023c077848b03a64162047c27101de0ca422483091282016430a81290d2e083404782ad0576352c1a8c77b0b6e5b343f394a10d21083609486a50d2e250402c802f041a0aec79c420d891646c43668d151ed21e3c7ae41298356122c0e9802f010a10d4479947d116622e445882bb25561fe487e88a1011a3ce4024801329ae522ca2c93bf2e0a0f9c38b80f10c060b844328867108e20ec1308729032a18b4094820c865309c4077894100b2122c0e9802f06521a5c3528d7920ce1dec79880492e0a417ca3a94850b5219740a284db0d1a43fca1a818329521d5c1d38f84865303bc24581d3005e220ca3e427184e203bc4a08f6500922504017848b20f20aec69781672362520440688110022529a138c02f01de25042458b1d28f909ae0b68bb483fb3d544a090cb011e0aec839408f809200bc245808f28fa2034a4090fd03f221720e9c02f0d526192077c06701de074a085c0cb29fd03be077810b04d607f4015844d104a010c033848b1d7604449678345296255644008183114250a407280e7028a0544065920f1d0509ae077824e847b43f4450826b28b107f6085804301de019c6a48ede83a703bc752410b81de042c0338ee4821703bc085811980ce37aa085c46b089203bc326810b0106046405b828b12de0ba40918067006e61f48e28441009a17948b793190c26264c4d989b7065a0de438b84e9047a09c442b887b07b233b414440efaaa203bc0fe81d3004e526c0468167202909b6160901483a740d419487d1021640d4224805f2e0a0ca41a887d3051611ac05b85f12006020c160839504da074c0ee8a1d12ad0d46a5e902886535c14224805f206a042c1a886ad0b560ca4016936f011a38940b3826c8d5b388c9dd902e86a35c14085844900be40d42f882c120ea16ac70d826d85d20a2c23580b712de26d4136859f10b65aec44c8351134517c687483298916203495590fd1166440cace82db1c4e53b481c425f804e01240428435240e285440692ab0e2a0ccc05341fd82160ba4091844900be03bc81a85f103fa097c6f880272cfa526c15691f3028a0ca467b8f1f1e42148c2d59337293e1552194c2c11e2d097e245828b08d602dcc3e8f1f200600fca5494ff1dd907f60fe98731c4d07f6c3e803f1a9103be07781fd04be0aeca5e907084bf00bc4e990c8836b16c435b81b483fb03bc19495510216))) (q (ReplayFast.packedGroup 6 0x4182100cb33002907debf584a48113022400ac20103ee005404782812c8a4b9c72f428184020ccc175800703ee1514047803d002a112445988b1255643f4881945905b6060c01691c921d2023410182c525da017c160814f054a197c9628cb101a62dfa100c449093e023c00a81f705020cca0fbc01503ee08040fb800711664aac19e41f786660054003808f093e11247308421005a0f640fb88591c650f66003808f11664aac9a890e8867b47f48744201840223ca199c01509160ccc25183358b263952199c8b325560054003802d1faa0232175c0151c010a9e16090e885033984127d2e505d2048c2fc842106520b4c14086b3295a4cda0fbd35103ed08063518e3283ef346c71840a7800e009c0218085011e082c2458435101a204495590fd11420ccc8d488b322063494acc91f5094a0bc430f80a680bb001c9038027008602142458435116222d487e88a1066646a488194591a4a47d402e82eb30050226c3c8006802b023c04492e70402001cbc081f704020224047827f002a001c224869b29ae0b6c0ad805f016e0cf20fbc201000e5da42248007011208040ad805f011e0054b2288b3255643a405b814504fe198c01a849f055a32fc7448877049e46d40fb95ba853b52fc5024201811e022413f829d016e080402482c510ee3204add429d8892017c14e82019ec2001c3228014811308040448c93000d022604789b101120054153964520c50a9e003940f11650a766dd93d5000d022600a8089000d080600a82a7000d042e0b6903c802b042c003801504020c6a085c01504023d94024800709161124016808d101a204495588a124fa22cc14e90cb2e0a36eca5491af294a435402f810b1f650a7600a82012d4a3d92100c08f08920a749d1805e802b0164003801504020c6e0b390788403016400a9065000e0804047429daaa2001a100c9b12dde55e200ac08f093e17e49ae93bb053a080400a8d790635005604783290bf2001c19a801521fa22c4a939780866b001c04795790d2e1aa46e482cd2fc9080600388c12776023c2fc8007066a5b2c8b09287059a0e9410082e6866b001cabc94bd0d52432214ec007066a324c19a848b000e4eec14e802d02ce51f43549076866b122c0478007066a3cc49dd935d0bf20a741ec85c51b921a5c355949f26ce436a1ecc29d0d5217121cac59f135d0cd679893bb000e122c14e83351eaa05b479c43358b8a0cb63548f60853b0ad479c424fa97a3242033c2b50fe9001e0338007049e0a74bfa8dea853b001c1278067011e26c4024829d065a0ba46758ce71dca16846dd869b14d6180c45888bb21fa211475d96df080628e214ec32d00ce0a7404780070356046c6768ae71dd10cb6033848b065a364c25288bb108a001c0338eb30b423642196c29d000e06ac08d808f00ce0cd41968ced1dd23acc77285f926ba1aaca4f8b9b1dd50e3608c846e866b001c0338eb30df23aea170c79f0b810a761c682e90892001c0d58d43049e0124033829d1dd21a6c535860309163b64a4888b121fa339c675808f2fee37ac01a827f1472080c1628cbf06ea08bc2fd834a853b019c76c824f000e023c2458c52848311bc06489b8847301cc41741f9866a08da0cad2e5007a111cb8d949c81e31604bbf4015a2060b6c8b0808e800f112402f808f032a07e414080f1049e08e40338deb0092021c047848b086a00f42f9844709aa4b3c0888029100652c44128183000e005406580cd258a3a0a11cc9b1011d03c604781f900ce122c21a8ed90b26128c45988b121fa2284127970522065164aa393bf048203c417041f9832a07e40338ee919da33a4224805f011e122c6c9838d094a22c487e88a11ce60124b8294e128b2551c9df8edf05b6060c27085ff0a4616ac8dd857523e21d441fb944521d605c496281970bc6034c11c87cb053a4be4323438d80ce07e47748d931d66122c76c838d2c1d0d0e28f972e832b07e40338ee90892017c0478ee50d36591445888a1072a065476c824f00922cc4a7095472e0a060c16d84e106863b7a170c3e705b60ba497682e10ca2219c57a94a2832b0e5417481f900ce3ba4772964511622284459869b011e122c21a8e73010e012459894e12a8e4efc07882db07ce180c17092ed10ce194441d8af52a2a06521cac1f900ce3ba477296451162228434d8ced19d2112402f808f1ce6012459894e12a8e4efc0c182db09c217fc1ca8ed92e0a3b7c2d58575237647c487594450ea205c496294750ef2034c37792f92e350e560338eb31dca07e4774869b2c8a0e3645984d910423aea1bcc4f50406040a1a1c5ab23764bb211ad87d08d6007c11a8082867b0b14651432989b64d72193c59f1ce907e60fc83088637527c9cf43098892023c24f8421011e0c242fc8cbe8613023c2fc82cd22c24a1c10093d284e30064aa6423da1d615ea0fcc08f02334e5401e85ed04060b3432e82330c8234c2067ca0f00ea2902047c067011e033c75240ef8a5e121a067c08f01de019c067948f1dd203bc067911b235222d40478067023207b4775411980ce03bc067911b011e07e476f82711db2046440090fd065251640c1848b114253dc27086b70b521dec8dd823d0d2109c607780cf2cea446a11ec08f01de033ca4780671dd20b2408c41f981de033c88d88010652122c8d488b5047a) (q (ReplayFast.packedGroup 6 0x465c2fa869490c306dc4ca47ab8f3e1eac4304a819ffa3ec49fa8e5e94fb1e7c5608545156e1f644f747c1860e1f0253ac16124592976409884324b51d3ec6087970e9e121a460c8c11fb1295e2178bc3184106e60ad81b892d33e742908f9a9137001c71448618dd62e923e2c16d13291e5612d87948f830b3c32e8d3d0d2240243a591868d5b167c207c02f0d590f8672d8f5d2cae4342161cc21172a321c5f48b2b07c2103c108889b10c20b0a372c0c3052601744bc42918f820f34061879b31821e5c1b383590d1a1b943a793570522121c24e845f3136438cbc3459194ae297485b41bb837616423dfd35d1a621d1c99e4547a93e151c1dcc49d090d0ece1d98a8d16de0ed45bb43b387660f2c1dc8bca87672a841d98a9a8f572e843d58b7c8a87150c3d447b19582301c1da8be88f531f1431287a90f861ec464d47a98c4a1f1461787a918551eb616685f926d9108616985f926ba136c9d193552fca1084314c35f11ae2c34a7945458c521efc3d68ad685e32b3c2a28aa6850725a453a828305e129d64d482ef1319220e0ba93c6877b220c1de4a6f933e275c1db899894d70b4c5b34a5d8d4e414252bc6ab07da418a30fcc170c3e2f7a4e7c3f327fd1cce3cd879706b21b5439949cdad0e4d724bdc9cd12f627543d489d8939b273c4e687a713950a06b788280850b165c14249a3b0222b9a492d89914ad0c36186892489a300642684867a26a219a472c79f13451eee3dd88e490ef1c6c43b4a398e3e2aea3aac4850ea928de0ad96c4946b14aca014a1d807a2dfa488c9112f9d285e3f391de834f1bdc0d34a1585de348a2ebc45d0bad282601c8b08940f10e45d4497192e257624eeccad2685196e22f865a83330664baf478383c2077404042f185e2262236bc3c117bd0dbe36b86e30f050a5e1af836f052d276e83a906f0c8241a24e9c54f0b7d27460b3957e825704ac13844f780be3f6a085cea9021641021decc2d154e0ef45fc44d189a213da06fc0df13a2605c60c49d1989631243d08c4689ef040c27b49b783be07ac2ab4591971a285a2c1c5911346160c8528fe2935b0e2c77a8f0892df320c4b78c8491ff30845ca82f516911f0647f89ad0f761f044ed49ad93561ecc4d64867920e4504118459190ce42d47f445838b22160c7f049a38b4a3fe42c68fea932735ec2c796fc931f27544ec87a113ad1e966438c850f4a30824bdc7bf0f5a27724bbd87520dd0ec64d4899f0762275a4b7c7a1190d240e942906e91ff275c4ea87b7135123ce436961e91d7220c5fc8bd3076e30b2473ccd700450bce1798aa714fe0bbc54a42f391ce0bcc1788a7491cf29bc17b8a908f7333fc3dc8c890f8230923dcc7bb0f721ecc61148e58f461ee461343bf877e30c4c0b8c890f4a308a46bc71f2cb50efe1df907a8a07286c5d08503172523062038c20913b22745ab8c0a913b22741e183b717ed22765e483b117a1220e5a78bf30756304217dc2fb31b20ec41e1898e90ef1c1c8b847afa6f604f2312c7c522ae320c3d58c20811f1894047462995861e9c56346258c4a18a45644625959e1894565463590ee2d9444e8bd707662ff21e6d8190c6a32743d787b318650efe44183cd17da0efc61243cd879a0f1c5e8488396da2e641e18b7a90ef0ffc5e78b6490cf43145e64865a67e2d02431d09327ea3e4a42ed65f0955216e833872520a9216647f8fa890a313540784847880e1aac90240f181e25a4a41dc979160e2c9c04b8a7f076a0ebc1de8b1f165a58cc5ae4839981238b2417c59f20cd20b689f93cb02de031a3fac59b2e291fce3cf85ba8fa720448d493268fa362646e14795880e1634902478f8b0e59823aec6a9165d1d5e0888c148ea34e149c54723891e543ca46932a8e2f064c2c094928e2b2c4489546f985625f0a37acecd0e4a3b4a373c34509b2043413a46d1805e13642e343e5902644b4421880d110a058c0c6849507ca58da366c83f107a20c487e951c8acf123c0c6858f0acd1ab61588c548a1f043428742018402476214ac597021a0a521f2d41507c918ae3158f17056a3c521f6c6a907d919363159005056a404204fc34502ce027a323c02d056a5daa315c2bb0c55191651d989b05220d7427846418b02146490895b68c570ac481e40f1916648ac07846238a3205ac557461f87863172309c19301fd17c60b681571de1177e1a7870f0bea55222e3c3451a5e229456d88108b5300c41a2842d10a203a22acc5d92f7914e6a5285388a8b1eac569409f8f2a03a200dc2cf003605bc04f44d79c921464977444d91c224b4002935e886f10bc4b04429a8ae39a2209c34f0e1e1df42ac4099808602621c5c18d0715102e0169602867b012419e4403820613d21ecc0cd16450cf6bad93708667515c7e3431bb162437a184c16331190bae412884d073d07e601b85f916060b341019287074a07e212fcc830972316a100d439090d029e3538ae8811360ac81e405d80ba0224725408f94fe29f43118a8081130174715825d1c3d0176c4c904d04c6401a00ac69b2191001e00380150112102c047820b00ba1854053825f25ce47f2053c08f00ba4b9c175405d800e00540448201014e481c02e82c12c8641da100c08904021a6c7b042eb800e0054044840b1e6102260038089011e0464003830901130c6c04442818b8e) (ReplayFast.packedGroup 6 0x57947fa4067a1660bfc1d080670769106ec4191a280cf019c7f98f0b29ea3852033c6a30572106c36a848f00ce41d236ad84f1bf5106e7ac81b31cad0ed67478edb309e37921d0d0b307420c6622f80c5063247121d0c00700be3b0444988ac866f119488042ffa0be435485980070daa0e84351841b02ea31948a993cb055a425c22e914527062f8c86b85e52fbe11742db9075069e2f7c1e783b5078231746008c170eea0cdc17f81e5147254ba20dd0b30f16030c3c586a3000e106c3518ec11c823cfc15c98dc8f430b645c2478b8d461df623589b10e670b6450f8b848dab0e8485986d50e6643047ad8007212a5f7c81787390e46396239cc0ab0a851cce36a83a121661ce4399474fae6a215410b473988ba430c8a285d90d4662d445991a72e6a41d2399c0070e664224720987f1e7d1cce35180ab30c211ac2a1834920ea001c4cc834520351bae2c98c1a8dab435485986d50dd51bf606189b88dd73b7c35190c31cb662dc8d146d5a1aa42cc36a98671eba40c43518edf2186164c20746d5a1661a8c0038ec12112224ca7e43a18742417a34ac9932dd9132e0039042874343541d08ff68843385408e811112990e8685984cb08420e8406386a30d170474086894c8d032ef4bdb43a1b0c2566cb2c85d909aa0e848184625856e41d21d0cf5d0b42123c1d044cb884242cc02f8893000e3cfc3128e410082132a312c05f000e4254449800730c211acacd901b270617642d084d50743548c4598825109a0e822b7c5bd1ace272a2a3c1251471108682f842121a9150e18c959a88df3f74b0a4421a1661a8c0628007212e106e22e89b887bb49ac2434043808648d21e5c0cb13cd0f1607483bda82e14f21d6d60923450eae3c385d325c50e6e583957714350b86174812305a64b94170436f852601745af42f1856a41ba170c5f906524eb2161d5912c690846003879f05860eac1b782f105c20844246858d075a152c9ae97fb07350eb63cf85bb0757163417089cb000e0b0c17885eb0422198c02c83ab075a616cab58d950a8d0eb69dd80c28757001c2f587590756616cab58851211d0eae00387590f3e464c1d58ec720da1f1484743abaafa5fea1cdd01f1d8e33d48244385a03e0d14836437da3b20c66503965885e30b0c3cf82f106320dbe1b7868b227e4f2c0f089d286df00ec223854b0b750c66178879f0b820bc4003879f05860b8418c836f0fe61df42a587312cb24b8484d436f86320bc43cf82c305c208443f9877d0a961cc49ae92e10526418c492897886330bc43cf82c3231e07ac18c836f0efa152c39895492cb21a0424e854286df1e7c2dd82f08633084406142f18b1a0b843cf821105e2295c21788c11fa10bc62c682e105861e7c8c789cb0f5a58c43d481df03ca58cc5608be901b22962161c2c305e10c4e0038ea92f764012178c2e10b1a1e7c17885c10b1a084417082f10f3e0c4c01d95b10fe6454c0ba92cd19be07ac14983070f364d64c6087970e9e0d9c34686d5117a0d3c9ab8439077a2cec83b43138b1a084417082f10f3e106c18398c12e461a342fc8290860f0f340f5898e85e31e7c64283c506fa1e848a38c8285c308443cf86ab0b222a342c682c3207a1d649dd8e33000e0b84824905930b65fec75984d50a961544088816714f90b86003904930b6092c759802507b90b0e32e946a84234dbc17082c30f3e0bc48c785c10b1a272c183836f19061ea41898319172a2d241c2963317d208443929034870b17e49ae962704610dbe3be879f0e610c1e2c689cb0eb2198c02c879f060e1ea41898319172a1efc5a4963317d2084480a902d07962652183c36f23261d6438c89070dfa465c1c286ef17d20e74610874b14b2301c1d58fd910c241ca178c2c305c216343cf85c10f3e0f141be878b12de0e5c1d6869485c30b0c2c6879f0d4a352c7fe840905c20bc48c7842107361ea423783810ade3b944bd82bb060e458481a456fa8865c2c540439b8f3e2734483839b070a40d45958bd10426084460f868b16f510863ac86a51ffa1e7c6a584090b1a43240b287ff11a248bc21087a908de1efc1c0903505763b943e0913e88df1ea43cf955312f510863cf89cd120e0e6c1c2903516562f44b6e82111dca0b545bd42f18b1a1e7c210972305e11086352858d0f3e1eec21090c908de15bc64687b3191515be3d187a7191111be2b7890f0bea58d2210c58d0f7612343cf85190ece059429d8939191a24ec46387a710923224328890f0bea1a3220dc79f2d0e44d4c6287390e62337caa49841087e0d741ad86d9002e11bc27885d108b10f163cf8c872e46463c178437d8f3e0df2161c2c30c2a2a0a161c2c905850eb63cf89cb06260df63d282f18e661ee2161ca9126c2163433180590f3e1bac5418daf05861df4210837d0a9e1cc497081eb0f560bc41d68ebb078a1c9461543ad8f3e1bac05b81eb05e2059c71d90152cae3ce21bec79f0dd636bc3be8b9513960df420d963303be494c5f48ac116920f2c108901486fb1e7c398862485871634548879f0dd636bc0d585bb05d21e7c3318b9513964e6c8c3874b180e40241838303184218945a483ad06fa241c1614a918d4a2a0a546d8c1231e51aa3ddc7bb314a3092541c48d0b1a4dbc003936120ee3724772909b04f2397c01391b105761eb481a4695921e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x392a120c099025e0902337c29325521752214cecd0d3a0902097c09900ce04bc21496490cde3b347458ebd0d3a139c0868c3f14a210e4b0e807718f231ec3138b448cdf5d2cb2482b90cde1bc427b858b21d2204c4218d4120dd1bc624884e7187e271c21c807518f22d1430d844b025304a4451466f9fca42042c584e702b631d42a68abc885300dc04c8067018a1ba434e866f1d1610a475e46e99fca4204a2b8f4a8cdf0ae422389c307c2271c27e84fb129a58b44ea43e189de1b6437483e10bf913d67f290810efa3d2a1f0d51709ea0d74081873704462e842848a1a825f026403383e1025d18ce83e8fe128ae3d221f0c5bd2c920e7c2bf83e11d9a608c75e43e1ac920e7c2bf851909aa16f415c83e10d3a31d43f984e709ed0f861848fe4873f429c34e8742825f026403385bd025e15fc3e28ecd0d3a092626c8c6c825f16f48538fe10d3a0f842c5810d2a2e296207ad1790492614a04cc06701ea18cc04c845d228a4e0c097839f02ea136c6d38da3217a02c62db85d701624b621cfc45d27061354bef803b1c9a42ac813825b20de14dc46788cb10a649f41cf412f88ba00ec09780c728a6068c4d6896287bb175c1ee412f9c9a42ac22e938309aa45142ec97df018e1bdc8a88041028a50c47f340998c6603d40338099025e615c2f985d509aa3934337907d20de14dc465927d235204440b5944a8cdf17cc2ea84d51c9a41bcb3788a3245614dc378412f8be604bc23fcc65141104be09785d52c9216f423f907d09ee15fc08a866e8e7310148bd466f89ee0474337447f8baa1354273847e8a6f14642bf876b0a6d11fe24884350de2047439c81150a3215fc23f8a588cdf252c3d9866e825f1754b2484d51c7a384c21a849109ce1ffc837811d02ba04bc0868e0902e627b23ffce130b1616f47248c750a3211fa04cc0f500ce39343ff80992109206e0ae95628fff59e480b47b3812e057c4f746338c665f7c3d947f38a320c223d9ced10f66468c40891a91e9a4cac81347b381ea3932319c0f500ce393431980f50f6639342f9803d234620448d4927d088e1354088978328951f46be1907c8f8b0ae4be147c18b6e00bc2ec85ef20de0b641a783450b8e22946978b6d001a5dc440647b381ea019c7268633234620448d487b3202e1eee12d927486a70d4c4cf47b3acca468a39cce132cf213da378d07d2cf239222c1c583139503d603386f101ea1ce4235938309aa61847f39027021a162c837834502ba3504309c47901c903d623586f1270613548a2986100ce1ecc9e4968d01564b340a28969227e0d248379649024a03d43dd876b0a7a231c87c87c10f8a184c7c747c58ed6139c4e447c19e361e943dfc34517cd1eee81188dd20f91ee60c696d320dd1ece7a6908500ce3f9c0c69459103e210c83787ab82ba57b23d3cbff2a251bde7848f1b0dee233c465885324fa2ab483747a589ce3cea3d1c4e7202d1e2e15b906e8efb01240c693dd1036207c8d388d92d065aca3a1c5bd07c11bde6b28f0888ff31cc499847e8de31bc437b45c782ce171a381c0c50a851bde768806703a61bdc01b846b204e42f46d38da3005e5f0c85591c50b6e11042ec85e50bde135426d86ef0eea41bc6e5814f0b8d1bde033877d03a61c0c0828fe7204e1bdc2c5960d05ee204c421815b038d1c0e0e9846b018a020412a86f7806e11ac7f39027005e5834408927d238a11042ec84d502b60434071801121e51bc623585f3088a0a1c01b876d08d617cc143864f0e0633f2318c46b0dd6626cb2c8a3b2f0e18c4acd46eb8c7e566a34ad7c32155134626c8eca88eb16dc63a43e19fc241f42c595e8875b1bdc3788bf0869b3a9c1a6807e874316f42c58c4485ff008426841d385660ae474f4067a166019c82e82ff20b61a6c0e98e2f1e56123c0fbc04103ed074e82e905b0d360e840e993c92d1a02ac8a981451f0244fc82990750a3e0ab43b5831508be5bfc37541d3a0ba416c34d8fcb000e410c22f965903a641d42d0815d188a153455843a19d5a0e84805800701aa410a1d0c94120b5074e003904308be1a6c34a4067a1aa074c859806705fe0e841d6847507c11b56570914488eb41d415b86a30596223c89f817503c2077c5ca91d304ce2c1c4458a4d23990f8672b82cb111e20b40ba8859217d0eb685981d305fe1a8c1f090308743074c1d08edf075a396a210d37f234509468f2816d08ea17120e9d0b3000e019c17f81d3015644fc128909524524764113980c84a302ac89f86a305965a349668007301a42247c880a31101074e859800705fe094484a8edd01aa3d6c24790cf03a640ba128c251000e3d7421080d588be013c01b891d262e46e4bc384530e3a120c22184410b9617ec89b9357099e1bbc8f8836d074e0352210c6a31d820ae4c344251a1a260340038ec11282406a033c2ff2166019c1288ff4876b0614b744251a19e1d0c83a4067a166019c17f83a1076a1b5470a82510526031c3e842519c2a099c3519075056e41d470a811d084204441cd8a0f012e222c112825114551b561da803b0d46031c36a856f28a6068c4b38185309e382a115c04f1476335c115989a876b1a8c1da805f08be6034165862517090ed61da980d0b42596422f86a3188a16f42a6888e876b001c84b43a185fe4342033d0b305fe019c86786a91dba) (ReplayFast.packedGroup 6 0x223c89f8b0703be08da111ced100d6393404c808f00d6088c83782b7004e468c40891a90186090485c8f191e9d09062db90b704ce44c44bc83ff046f222c526422380d6019c83782b704463784724876b02da0244409912d09ad088e03380990482088c8378ecb0a32099c2bf8ecb0ed64a14268853b022200a441088cb10065042111c06701320904133906f004e468c40891a904464c9c7a44223a346204c89685190afe2c3a067c0992e96033a0d2d4d1263d033e04c806b052642dc85e80cf036e409a067c099191e023c035805d0526088c0d2878b00ce41bc41d85b7019e2cf421c935929860dbc1d4856315bd0696035809905260174111878b20de42ac3b58b5d22be55ac38381a48447026403586e4834b07a441d406b81325d2c035415982da094a035c09900d604be06a980c81d702ac1be406b811e0264033806b2d1a02ac966913f059641bc03f81592ad604942e9812f0f46139c840907d01d62efc7c74159a0de17648af812f0f46139c83e80eb02b23e3a097d06f18fa1dac853902304ba0d145a296f917c9036e01b9383307a2b3203fd64909de04bcab5406b811e0264033807f072e0de4111806b2a92036c0d284e7210e3af42db82b9172a13fc2808ba12c3a286a0d2c78b1725036e0338099011e01fc1cb8379044601acaa484d5055a036c8438ebd0b6e00b48378167034a024c408927d046e09640b88f8f11ea3cea12ccac109fe2b3a11bcc75157a31ec0b8850b27be3e3a06dc0670132023c03f839706f2088c035954909ce31e406d8ecd1da616dc63a81a518f6189c2858b4500ee29420d2c391149e40ea06dc4e718f20ab4aa4906f0de200b40b38093157a20340b885511f3e31f4334962880d7019c04c808f00fe0e5c1bc8223006e069406d8203046608dc035870f2771036e06d8ebd05720e7a06dc4e717260ae406d41a580ce0ab40d28ebd20fa03ac28c906f02da0e6a0d2c09900ce01fc1cb8379034a135483782591d9614dc7349761118d096626a82ad0de2429c28c857f02da54620d2c2ad034a01cc12c41a5855a06941cf439b9d7a094eade8b0e834b139c0d2839104a5088e21c85fb04461e2c21c85fb0bd217641cd84e707620414b75439ba10e361475e8d870b6e49a4a61839b0aa50ec627381a514a231a489a850708e90e6e3ac9707148d088e1cd83b10572088a1d8cb93171e13f450d807313050e6e1cd8073055a096612c839f8fa23af21cdc22d0bb20e7c89a8737084a41bc1cd84e714a231a45f28c1d0a0e0f0c63a87db18f90e7e83781a507373af483e80eb0a325cd48f08b0e86f300dc1bc439780fe026403381d307360ec41cf81d300ee5524b1c839687635924aa4439b83a601fc04c8067025e13bc1cd8077073d0e6e09784ef03a6019c1cd839f873e420427382d917250e7e16c8b07172609743d1439b83a618fc1cbc2d90a05094e5288c6901ba2f92114d081034b139c5288c7b0a1231a2097c6d9309901fe01b809900ce1ccc114807f088a59243b68cfd072204ba03fc06701321ccc114807f2a2e17ec219860b0349088e75e80db89a2139c634407f8bf617a42ec803700fe036c00f8403034a1c641c88737045e0d5c68c839704a6088a1cbc4db24d249ac1dc4253855a41bc4818091102a46fcb9a90a70de241f2120cecd0f8a429a114c037238a089c110840304460ae45c24223a8423af2097cb39025d069659d812fa842420206dc25322e647ba047c0992e96019c04c812f011e06947f28e1304ce088c06d84dd023a04445078a41052610e450440db9fca384c13380db227e19bc08e8111141d036e7f28e1304ce41bc08e82b70222036c337839a84473f9470982670b7a3f842bf8b490e7e15e40888a58834b0264097808f023a04340d2906f056e0b2c50d41a58526017408e810d141d033e149805d1691023e04c974b025e00ec04c8067011e27e4027845f23b25964c0686dd034a033c69c891d0596080c2678125143906968ec845f009e00ec3c5877d0446089c011989b237204ce07981332f0d033e2de858b05961bda047c12f0076026403381a52c92023c8a88241138e15442a69453139641bc2b0855f12ce276487583fd14de1ed41d8408f834a59240478fe509ee139c61f843900ea06dc4df408f834a592401d839f0f1613743be8097019e10e403a86e920de10140ae8aa716aa023a0dbc5dd2a81033e01d81a52c920e7c3c5877d012e13748a285d909ea033c113906f080a057453b8b55154d033e8a2803b0f161df404b84dd0bfa172c0678b3b2c3a1cdc69f8bff072e1e244d68a69140606dc57840cfa28a095403882291562404c067439f8b7a0e7c2c58c750f721e92124c18d2da5069601d956b049244fc4e182ad0482514c83781a51352101427b84e707c2271a0d2c86d034a26b44b342418b7a09044e54249aad6176401d86e904921e2c3be80970c6613dc784833d21be3dbc4518529234e20d2319c03b0efa4e0c03980752ad618cc837815d0e851df6b0989ad03462b923a1c097045a2ae2319c63304ba036a319d01728ae3c6a06dcb43141e2c1c06d809714fd09262de86330afe092237bc78b172904be04c812f01925d2c08e894d021a04447094429822a3052097c319025d09062c5857f1fc104be04c812f0852019c04c812f04821a747f290812812)) (q (ReplayFast.packedGroup 6 0x1364729421984ce18b42849272825f451462289b903c207ac9e58ab1182e0ab436a8055045a1b5c83c4079801201e422f91c52cb2176426a812f13623ba481b802f0b8e41e2097c12f00f3002403c8ee92fbe40dc9c08e6080f301ac004806704323b8c2c395af116a46a403c421980d65bbc035800900ce54ac45992ab0ff641e20eec5810b1e3fb20e7c29300aa25e203fd5b9205501e66f492771dc50156c4c8e9b1cb90026033806b091a1a8c03c800900aa01fc966805f0b1e513c00388b3117222c445d884d23a243f442281dd136211acacd85d9039e0634c4e80a9001a00fc00082192e3a101412a8d530389086680882b304320434b8941dd80d6019c02a800900f201fc966805f03ba1a8ca2788bb108a22cc42680070b1e073c0c6989d24a240441598001001a4044921906a83bb4b3402f86a3289e22ec42280070b1e073c0c6888f028a491c83641cf9a823cca03fc055001201ac351806700fe11ac0e783a100bd073e02a8079001201fc235938300ce01acb2481ce80ff0154004807900d6019c197807f1ace017c35185bd0ade08e406d407f80f20154033806b00120cbc03f81cf8d464f24b4680ab0b0e06ac4e389cb039e078c0ee85bb12ce26a44a6856506fe27643e690eb06a6275a1b5c2b715d90cbe01d86a31ca2017c2de8d67289e001c45d8845111e0b2c1018145172a100c15b8c7513b63ccc0c6941485ff1b4c36f4055801201e401d806700d6013c22f837d262e4764b2c80ab00aa136c0ef89b10c620d342c3832f091a548c45d88451162221445991a70a6a17643518d41202a360c15992d90cf619d439d83ad08fa194c6888f391b020bfa197c6a31fb25f4c7e142ff8ace138c3b741dfacb24764385845f301a247416591b90a0a4d5cbc3405580f200241be80ab08be01ac35180672dda16042c78fee801301e403586a300ce077c00482ff00aa017c2c7944f000e22ec422832f1a8238d2197c05f0d46513c45d8845000e163c1b585f3065d0dae02f86a3289e22ec42280070b1e11fc197d56104b6350480840558d4612340ba93cb055a001c2c3836b1c8e16dc02a832e86d7548c45a91a9000e05d49e586a305960cbc2db8f4726564082197cc65069e001c1c28be885ff1a8ca3085d905fe017ca278007116622e48d3884d23a20cbc7218e35056e4a3c576959f05b65c3470e432f8d4600ec19798992ac10cbe351944f1172474400382cb2c26218c38093f51f0d0bfe0ba93cb2552001c2c38e45000e05d4351888f31322d242db8f472042595c84e400980ce01ac03c81df00120bfc24680070b0e548c45a91a9065e38fc3dd9018865f1234a9188b3234e48ac00386a3019e38d4351848d2a4622cc8d3922b019e22d48d4800720224cac79942ff8be655ac26a86a3000e161c17f85bd126e24d463f832f1c7e017c351836a865f03c4334951485ff001c35182ff20d20adc02a42ff8d46519c3204237800e41b2004c06b000e019c03c81df00121a8c11b85812b6e22cc91591a7109a033c80880891c6a41ac159871500561774b404237800e38fc80c908b2cae3cf2004c6a3046e017ca2780071166469ca3085d905fe0adc836400380060024a8a42ff800e19ec847876b20d9094ec35956a846f1a8c2468007046e0ab415b913f279641a40a281e10b0214644ca8937126a525211bc6a300a9077e03c806b0d46019c11b825303be11749c180c722a21534b9541df84a6077c03582598d46249414980c712f1094e03c823703be01ac3518067091a05d49e582ad04a6117463291450bb20d3c2c39523116622d442691a904b238ec7138e650b6e35aa12cd5651e723c8c12d948684a701e411b81df00d6019c24682930b0e548c45988b9234e4744492817527960ab43518b4914fe0bf42db907b079219ec81c85dd21b508de0ef807900ce01ac2468587046e548c81688b523523d549958e54846f1a8cadb88b3116a48ac8d391a9019e38ec79c932b2029077e03c8ca700f25f7c03586a300ce161c165888f048244fc0ef8b9511fe0adc4458a4d20f5033eb9a843b1b5903261ad82e680f3019c03580c9046e01e40678a19019e117c35187a0819f619c06a40c980d61a8c03380cf0192001c129825900be4a9c6ef42598d46032412c868b1bb1096624685872a4622d48d480c90d46096435180c9254d09664dc845d24ee3a42103c58f065d033e03580cf000e019c1298ded1d92081c77382670f1d094e033807900d5033e067806b00ce081c11bc0790447001c76342078d46117437e40cf80d6019c10385b70d46161c067420780d6019c24682070afa548c45a91a9046e088c2be82370d46094c24684d90c463772129c57d046e12342be9523116a46a493b8ee4846f12340fec1fd2a45081e03586a300ce123425288b5235201e410382239bc649dc76b42078d461604067c0c3139501e624680788133013c26784cd15aa008a035c06b2175023e133937f298d01ae04c974b019e023c111985700d5015601e82cb111e080c120913f172a05bc0e58ae50ac2158c5c98ba505fe040c875820700aa008a035c06b1c9a033c047822320de1e2c035809900ce08dc85687850ed60b2c5d14237846e0906165888f03c244fa11bd06f0f1608dc85385190ed605ac2bf8111062a272c560957314b108de3c582670596) (q (ReplayFast.packedGroup 6 0x44b43b5804f0936235c2d8852f0336541c0cf857709da1364087853d2e9611f423286792bae176430489190f92285a068c37b20de03447a641138b62066ca7f81711b9603f40f987cf0ae903460b382b9010a024440a880d10224aac8df91d110a643f4450927d210a10d4024849301a2440c85582dd05be0e7c7d0818f005a03343fb81131362566c0ffc7c1204d044e6d28da12e9642dc1b593bf03fe0d543948341080209940898388873f16c4297819b005a53fc0b880cb01fa15d42f185550f9e135494181f086f73d341a8d06f0ed605b415c8091102a204c8df912d210a012424983512e9611acc21435182da0244409912d101a22848f2810f08fa50a40ac41a780ce069c1a6c0ab00350cbe003908e834f019c0d3832f06fa0e841d68eea865f069c11181a71da10b0e1be83ad0741069e0338663073e016419781a720ce16dc3bd87e705861374a4f93670bce49a4894849d075a0df20d3c663006e4eec1a8845f2cb24d1c027837d069a0eb466f90d70c2214d4246858719ea31145ef8c5b03d6152c1bd861f034e31721a8c007113e425c3318059000e4eec1d486a90b0e2dd467a88b3255643a415683511b2e07e481043c98d52001c3318059214600b45ed83508753001c84d432f873e019c9dd83a90742227c2659063065e41221d8c87f2556533a197d0590b0e139c26c8519065e05a446388cb155e2284455844b0c3a14321d4d3bb000e0ea41d0889f2126422435494fc8753001c9dd848d0742161c1d486a919ea5f046c481f920310ea6be0908a873f019c1cf83a920ce35d46b6802d0b6e1dec1a882c31b9641bc15684d5293e3df40a79367019a17e480383452b950ea603383a9073d0eb667893bb0b6e1dec9da89b703b2456cc4d43a9a77642f485b8da71b4616dc3bd82c31b9641bc26a949f029e3e849b380cd0bb217e42d49026873f41441cf90b2874300dc9dd845f2cb247642fa809909bd0e7e178869486ff00bcb20433386da191214dc48f1eb9070e2ec85c681e33d347d0956d21650346a37809080cf019c00490648153413c003904680cf0a6c078800920ce019c0548f3101a23f440c68dbb117621143d5903c81a33f1c793858b066640fc0688e2b018e04541bf915081a3162c793812306fa04341bf839f207a03440ae81c2873f223cc06437f828a05cc0e1d5391ef902a6004905900123cc4078806700123f446bb8d73207a011e24a8585031a1464ad18165118e234487e8885001e21149ee8045015215a432a81c3008e1e341f4892a81e30a6c004806720a203c41cf837f1e610e7e1cf80eb1c650e7e1cf889b091a001c792858709463a64bf5439fa59a4162078c06700120a6c828839f07420ea422e938309aa03c43b5903c87534144b4988b32456160428c83a90d3640f43b583ad0a760ab4c5943ada34e48ac3b58bc70a6d0ea6c3f8f2c874303acb4988b32456160428c8535207a1dac41c853a873f41441cdc00720910e5e003900481cf0044073437fafe22dd21bcc69b1889000e0b1858f091a5aacabf89950cd6000a1b7c69b2b710d4e15f97c2865f05a493042f9af82416214dc00900ce414414d8eb285571c7422b429b891a40f42c389ae84e32e5404b89ca8373626459e40fb831a12340dc965481a7170452b40d188ca013c01992cd0a5205ccb0992f5004603448dc80d3087a4f04bc384830e3a181c13896db05562ffc07d4271874e0e949ac86ef051a1cb43bc8baf05361fa20e8c041313901be02781710b6e156c037803503a201cc03881e5258a5d3c138976d01a654c436e92dc85ef0b6450f898283af162c0eb4239821a24fa10cc1450135077e34e82fc83af1254290814b03ad07761438bae83af1b34b7441878d3a0daa076c5d9265d01ae02688cc80ab136429b400980aa00240358079800e427a02ac00900ce01ac03c803b00aa013c22f837d2cb202ac0ef986101da33c42c3834d030e2d1c7b29037031a0434a9d8fb302e6584c83c834502ba4bd453189e517fe03ca0c3cc450a9a41e47ff9037068a057454d40edacb2135422f848d03ba16f46228b4721963d940af88b681631834bc3405580f200ec0048d9f00d6019c076805508ba4e0c0588587018e4544a29854d0346272c4b28b47030e2922058c45d228a4e0c26d817521ba373c058405580f203b4004806b00ce01542c396ef03ae397470b969f1176211470b8d4120f1075e25588b5117646a4422907924ee35047fd4055adde05d42c381d71cc616dc447805483af12ac45a91a92aca073e93b8f5e81db01e4004806b01da117490b90cb1cc240dc3918f6481db0024033806b091a03b40e786a91642431c72e9491022a22d445d91a9108a49cc17b890902ca41e202ac29300aa2d220e7c5870b7a047452c812f8222043470b40ed80d6002407686a9065d03b6035800900ce01e42c384ab117247440978239052601540e78b4903c2079c0eb81eb2796283c56f8b2d055a0be407690c71cba3d7c391903481db0f7c1bf80ed125e24c42c384ab116a46a445c87f90432135421c8b5324ea33046628e531bfe3894a8a80f105ba176c39e8656843355ac10c8b42847308e4197d0c71cba61fc7af42398482161c11c84d520f2161c246832f0c46394a197c587185212aa11cc4ab116a46a445c87f92ad631b410cc5d90432) (ReplayFast.packedGroup 6 0x1a7c00382c284e3414400d906f0eca4f243cf86a1080e30b40ed81e314c23214138846b18b909c68a3850b193104c60988eb3003609c409882f7051a3c5401691fd2ee50a368ec85d90d3e536440a92ab237e22cc14642f784e204c41cb82710262006c3cf882f0d3e0afc0178c55000e3c92138c13120a1074e3b194d9102644b40b491fa8263006c09881d304e228648ec85d90d420ce42cf84a71166469c33d87651d7509c60e982230261074e098801b006e09c40e982f7262e33c48ec96590e16136c0168cdb2062358c24d8d2685ef001c80f41d3803604c4138902d05ee117c0e9801a85ef006c09886a104e2001c1aa901884e3583495588b30d42484a0e9c2b9071104c600d837b026201cc35082f682630dec235803700361e7c098827119be074a114c4ef04521c9452f8c7109fa31ea114c229215d074e0e986a120de0b643b28a1b17422e8c2858509172a152c5c742718d421e7c81190a70e4a0dcc89e827086f7074c00d86a10f4104c60e9801b0d4204c400d87630a6a074c350879f071213442ca8c5d186e3a8c622413188d604c41bd43898d42069c91184d5102a11148df85d926590dee0e986a10f3e3a7c76686f504ba1774316913b26590dce12e81b7226a2d6a132c03704c90daebbb903c85eb1e7c3c29079000e49244eb42c393ae1d94834428dab1e12a2128c2ad10ce316c641825113a909c603a89d484a7163467a425180ea07ac5ad82f5185507b62cf87250f8e07b20fec59f03f907d60f58c2c834f05a43b1922311a6204c23e978882ab1e7c83787852eed04c62ca88d308fa5492068cad103c23212037c7e515a1006e03780d101564b349e4968d01d605140989067003605547ab8eff1e8e3d9c28f84d90916310a0aac48f000e42447cc90a10b2613641b5413181a24f240a280ab227e03acb4692cd00de069c09881551e4a3ca4777848b0a3e13642c98aaf059e07d4140415581a202ac00d813101a203ac966806f034e07d40aa80a31eaa02ac89f82cb03ea05542d880ab227e0ab49e481452d1a4b341288c0d1df509460aa859304a2303477842518ed6094a098c0d10156006c0688131259a41640d380d100de07d4098828101a202ac0d3806f0b6244fc15682512791094e57d8c8508fa457c12942518b2609c2098c1a700de034405580eb0036001c24785b1015644fc15693c9259a07d409882710b26422c84690692a7a22cc45c91a7109a474416581872031055635486a31ebd04c635486a32131034603781a701a204c4003866300b2428c027849b23b2235ca2d865b090d04c603780d105860e6c06882c3034e01bc06880070cc6016401b93bb0b62090c1288cdd051a164c75f8523290a1dec9da949f1d6a372c0aa868d083e10940ed89b7087204c2146d3bb1d8633744e58c4500ea2d240fc825d1d39094603780d12776001c7a2909b091e52f41e4908e838713540e142438d52426a068c06f034e03448338d750b62090c7588d71000e411c027849b006e117c8f68a5508a6067c27684eb051a0a041aa90570682121c0b8973a8487034403781a720ce35d4003825119b23aa4027849b006e117c8f68a5508a6067c276828d2bba008c1218d3f08e24712128d0671e620e6c24d8d75009e235c22f845309da47b452a819f051a5bc401691fd2ed5034603781a704a2367c774807921ba126c22f804f08a613b48f68a5511ae067c14696ef06e60d540688f5286e7123cb77802d20f20ad4a3e425180de069c12882231dd60dcc02797bf009e126c46b80d11db10dce22f8a550936067c2d8804f08a613b446b91ed0b260de4bdf828d1dc90dae28f8b2884a3069c037825106d60dcc027849b11ae00dc8ee80d11ea90dce351835486d71a8c01680a319c50d5626c8593153d0a36304828d21f6626a128c2b90d4661a207fc2b70d460942037c06f015603fc00d92cd2096413c055906f0ed605acb46913f1efa147c06682cb200e00c41a284d9078903fe03780ab003603fa1a0c4532bba239a07fd0bd00de4b3405581a727925a34075913f028a41bc0fa80ff214e42a47a48f9b20fa033416f82cb20450b7e34e85dd085a09742d4884b109a2284476954709f618b207fd0bb03ea02ac89f82cb01fd07d605585b1259a00cc235959b27061c2c17f812509be174c376827d06d20d9c20f837281ff02ac83792cd01fe55ac8af84d9138903fe966968d01564f240a2913f055a036c837876b0b62135409284390ba60b7c28f853d119e231c44890f901fe060c0fa83ff25660f5a0fad76503e90b7e7cf8f730d3a177464a406fa0a201bc76841558fda1fc4875839111d501bebc1806f034e0b7c85e906f0b5652143bd87e71b963e840168155019a00b426a881124fa03a41a28da3204e527c2fc936685bf41bc03781f1a7760ad46d390ab216e00b420584d9102a20440fc885324fa409c12e809e80df41440378ed0831f1bcc220406fa17a01bc85d40d18de65962037c1a720de059c068818f05720244408927d093642ac0378fa1005a033422f91ed238a596423884d52506626a037c49b0b62066c90f802d00de1f3c6e5406fa9fe032c0b8819b20de16c40f881f3020a01bc95980e0831f063c83742658dd653ba0c7c2b902da1dac0488813225a063c7d0851f249d063e15c816d012220548df8da31026)))) (q (q (ReplayFast.packedGroup 6 0x3b1a0f8c01b0d8e07c407841fd9e8a001c07841f1806e1a5c9b48223000e0d5484740f180361b1c365906f03e24b343bd85b71b963d347688fa1019a421415a802d029e024c408927d101a021c21a80491b4e42dc078948503f21354813820f0b5107c600d86c7006e07c49b48ed083e307c483741f58ed6164c16141ed828a4f2494241eb8bba10b20f3c76b102a204c8df912d0dc24a5a087c16d2e6a479c08741e5805a171a0aac48b290504fe0039047208257448024131891a0a6a070c2b5057241e206ac4cd0aa503461a2816701c102c60b88fb280ff13644104075856e0d1412e85dd0e9d01be15782b72049006e00d879f00de01fc02780751aea00dc9dd80eb06fa4d1cb2c845f23b217d40688cf119be136c058813f0f3e1644108982520b502c62f385f51aea35b437787770162126c9fc407580fe01bc068933b00361e7c03f806f27760344098965909b633c4331807500b24d1c1be80eb01621ddc2a5918f1aaa10ac3d440d180fe0e8403740b18f3e26dc148407f80de01fc05880d11ad207e2058c06f069a02c4037801b0f3e4eec2c8807f01a23c94754848f0c9a0c4a068c0070163414403fc07f00ea029e0038f4480ff01bc03a801b091e0d340038ec7072a41b203ac06f00ea369c0fc407580de006c1a693bb1da242dc81382f104ba583440a91d1014e41ba037c01b00de01d4827807f01d63ac479780b10b3e5f7c016833b122e3152058c45f0f3e418409883ed304901fe03780a900eb01bc6cf801b00ea117c058807f19e24714b2c870b09b60344bef804f01aa04fe24d88d71a4d03460758ee91eca1aac2cf840f206d01fe00d80b10d5601d4075806f08be1e7c03f8271026204fc06898251dc504fec128f5e81a3006c037807508be02c435580eb0f3e01fc138813101a26094863413188be0e22068c6ab0b3e123c25388b32556584483c407f8d56167c7748f65091e103c03f407580de00dc00d879f01621aac06892cd026226c466f81550d561e7c0038f431d8a42642cf872519de60941288c8321c201d40f58b5b05de30aa098c0d1259a006c058806f0d56001c7a18ec50d5a4072068c01b01621aac037813101a2006c058806f0f3e0dcc09f415593aa001c3929098827f167c355879f000e3b147a1908d2132123c39282510b8a05b483c40d1803602c4355806f01a204c605582f481a3006c058806f000e3b147a1901d027e4232058d0bb00df04c47288131003601bc05880d120a21a7c6ba837d207a1d94b2c84db23b217a401b879f1362337c972836b0f02152c2a888770e961ea40f2918d3136089c1d940d180360344058806f006e1e7c09889b119be4b9434f8307207a1d9434f879f000e41142cf81ed0e4a0bdc1d78c99236e303a068d051016302c41be80d0816305543ac806f006e006c3cf81311362337c97280d108be33c48ec9659136e17a426d83cd0e364c5c377874d090e126c3cd829906ce02c2068c0d1003605543b2823682ab079c1be815483cf006c350806f006e1e7c09889b119be4b940aa845f23b259642f4836b0f02152c3a587450f52217c0ea87492e9e183424d822b2f0d0556068801b0d4204c44d880a303fa001c75a8ec3080e07b2068c01b02aa04c4037803700361e7c35080d113ae4b943c0874b0e8e41bc0f386a11396153c2a5844704060aa411687dc83cf0344037803700361e7c09889b119be4b942be81e70f021d144bd41e780360a34068c01b01a205563b2906e81a3006c03780370f3e04c44d88cdf25ca03448ec85d919e21a843cf906f056e101c4358255313607640f381e50aae46143d440d1803601bc01b879f026226c466f80d10d424b943cf906f080e055436787810e9607d42d581e70a9608a20facc21231a46843d8415583ea3212068c01b00de00dc3cf81311362337c350906f080e15f4972879f01a21e0429387470e961d143d481e523420fac101855506ba2fec8cd84392a5d034664c8c2d0a160794530406f826200dc00d879f00de0dcc1bc869f01a205541bd876310b627521bdc01b0f3e03441bc869f13ae0dec00d879f006e04c41b980d102aa01bc1bc869f060f001c4ea872520890346037801b0f3e0de4417869f02620dcc00380d10ec6216c820845f072e3112068c379000e01bc00d879f105e1a7c00d879f0f0a321406881e70216013c22f989b04ca0c1a1bcc01b0f3e04c41b9806f006e3aac825904d0ec6165434c872502d20bdc0aa878519310bde068963119060784567406f8262006c3cf806f06e60bdc3b1876506f20cbc22f879f311641c21bcc7630f3e0dcc350800706f2423a1c4d13907110c1e3cf85bb060e126c2b5845286f3117c3b2876320e2167c3928379072f316c0f3838984ca626a1bdd6590e0e04943bf437388d609c217bc01b0d421e7c3c289d700361a843cf878500de0bdc1b5c45f18b90bde003879f0f0a1a842cf80a3190a129c0f588b3185a4aac203919d1d690a3635089d682ab44e49cc9141226a552a037c15500de006a138c2870be620cc32793990fb233f2037c6a10f3e1e148378765080e240c037415580361a840aa413180361e7c09880ab259a1e14138869f051a0daa161cafb244a11f48f184a0851b006c09892cd0f3e1e1413880eb259a167c34f80ab014644fc156879f0f0a00dc25088b31b6e) (q (ReplayFast.packedGroup 6 0x20448d4880d21fa010461a914a86171a5c098849f273609949b782c90bb23b6401390730616481c8d8880d1022473487e91a9069221a499382db04aa0c8c2138d6686933c747a882630ea10c2e76c82bb2059081e2be877b0d6e2b749b387e7293e5f520e8c6932a6a235c9d741558bd65fec22e946b308232d4a4f40d98b0e16847fa402180420364098881702a3053c8f940d981b20c2c132936f0b0e3b6c7368ea11cfa098c020811120ea042e0668151068a575206cc0d91d0239c476e8d0b2a510366132936f06750086098849f004203040aa80d902163f5c963410b893e09946b3852917560fbc08587711f8a16347df40d9804e04c4abf8fd70262129c45992ab004e55fc24f826503a214a45d581450b820474209894b01b2265a0e8d07302c234bc7de415582aa0744294820717565c2474942079a3a3a3c2c68e9683a3081c76a415582aa4dbc74990791ce23b74020810902ba4fb20aac1551d2639c40e88edc82ab099419d402182aa008418580270b0e637c7ad43278b0e433a185c5871db9008624f89770cba00841858529090e12241a684a486175b0425288b3116a4aac8d4830b23e500861648339069205c4c2c832700824b3c40090fd2a8a029416d8183270e008496243498b0e47520aac15520f241d4132936f16ea22d48d495651e2e5ff479b415582aa0d24255834d91664aac5cb4349b01639c20aac26526de19740aa8529090e122419d802713a10cee25588b523520cecab28e6e86774b3c02097fd1ccd0556b6084ab116a46a418591af02a90c2e0b38155aaca39aa005c155061638ca002c005001652da09cc03b279a0b3c32e9129267e04e209ed1b909e214c409e4313893e1a5c34f806686170554c3f8f3085eb557c150864a84a30b3c00f4233891e3cc20edc03d22c217e4166820315c608ca0aac1db02aa0bc2023c16504a2011a178c0071c8905560ed815485ab4aac41896fb297109c61788dea82ab048c17a8e0102aa09c434d869f1cbe117490b91451c4e17bc2f293071c32166c71d8cc7199a332c02382bd1cb6356424d942f0ca234ca138ce6126c23864700848f1c7609c44fd8e1084e338040aa86971cc24d8470c803b1782051416a865d2abe1a4472d8759031a2f1446888450f550556700848f04e238ec9838e190b360554afb42719c02123c73093611c321e74afb8e11116648ac32e82652abe09c2183c6712b05003ec67800e860b0b042e242f79bd634bc71342f59c0237ac2478e3b02da164c8d742f1af82396a161c6cd037d0aa63448f6e84e34d843fa803b1782051416a944130b62d8c3fa8535093e16f4138875923f50a6e00e845885331974bd142918222252a0a0c5ef25b214cc93583a702810a3622e97fb0bd64b0c32742718bea1974348834f0d6e0c7c185873120124d641df4209a4565f1a00fc03b0cba4cfc24d8487285e14ac3aa801f0412235c37742658592197401e85f922c234c418292ea84a31d8c34f8994846f24547fd422d9d8e4d8484f42298e920c048af956a83b761fc0ed41ff893e41ec108907483b7076c0ff420f857e3c8a0ffd4bd1ce5076e98398ab30fe3c420acc15f133a5f1a0aac8b32456469c339400f8a32003a0a9c153164904fe164900882170aecc6d40f1b0da34ba055c6cb0b7e160a054c3a72ebd01be2c08b68803701bc81e80a90156076c00d40aba77607fa00dc0a900360e8436340a980de40f401b80a9259a02ac23589b12b3611042ec84d502b2001c75481e5200902ae05492cd00de006c34b86cb0d8e16dc3bd8dcb20a202ac7928ea904523dea055c06f000e4142054c06f207a042c9dd846b20a202a40559861228a4e0c1a485ef024a1e1c09f40a980de042c828801b27761a5c05480072082164c078410b806e006c363936900de41440aa801b0d8e1a5c0038d691d52042c2e281f90c99056675581e5200d03c681e80071d5247f40ac406f80de083c22f804f003633c48e280f12cb207fc36584db140e4d1c9da85e703b247bc87291ed2f0e1c4c24d8332841f01bc1d081ff80361b1c03c989b022e07f431791d883fb117c02797870e2659620f8c49b285d043e0b682b50122205440991bf225a043a0edc45f009e006c67891c52cb2137426d8a0701e21b2c36385b7268e1dec9da86870bce177c4db81d90c6a47bc8b682650fd503c6b2c84db08be471402780790c5e626cbc381171cf501e631e91d880df006c07893bb0d9201bc2358037000e01e496689b1238a11042ec84d5044603fe83681e5203d01e60038697277611ac01b81cd00f202ac9e49861228a4e0c1a481450c7a17bc31c84d505fe0494040878304fa1e1c0ed87eb0f260fdc17d89da80f3001c03c906d000e3b1c00380ff211d01be7a6906f003603c49dd8697014611ac03792cd136247145b982d90bde0d3c84293bb08d626c48e292cd00361b240ff81f083db0d142738b6a80df41bc00d80f127761b242358037039a1a5c0f681fd01564f24b469861228a4e0c03783490c7a17bc31c82ff024a02043c1827d0f0e076c3f5879307ee2274855820f0afe42c2107c76b1f3a0c520fec0f127763b4485d83512155070e01681c283e35bdc74f4159a3ca11f40ac40f180361a5c36380f103e24b3436585b70ef6372c0fe8007041e3ad47c3822988f656fa107c0070c8e) (ReplayFast.packedGroup 6 0x54dc70c40fb864a386407d8e5a8203362ca9e40d9824637ac06c8e5f0d3600b471d82c12ed50366bef8325199a396c713802f057e086c47a8e651c2205c400c85ef0b6e0aaa00cc45d07c610fcaed844309ba00649ce40698b0e393a010c34f09ba1c32002c0210016001419780071e8a4b4cbfa805e800b0084005812300760014080920900d2047406c813904ca3d9209cc03b24123d945e0970b028a04e408a8f611e723c8c77e83d12fc504e67868f051e023dbc0148111068a0334ae997e280d300ec9048069023a04e497282d114a6584c0d68661069a0d7c18e834b27f506b6a158fb282730364247803b02722f04b858145022a00a4a1294b1030a4cec7d64139891e41e408880292962061486c8fb3206e098c0ae945302e6584c18789e081b300ec90494b508ba485c6329079022245149c1834f09b61174512813901b228fc2a5854d148a0f3c4f5413988ba126c2918cb5090e4b643a48753148a0edc518406980764824a11811d027201a2085c263021501a601d920902e6051424781ad25ca0b44529806903660ca41a6935d0bf20c742a888df03a106ce0888ff500520e2ca584069891e00ec904849b0a460684088802900d208f4a5841ad9ede01040d6933b03662c947df41b39ede0104247802b02224b3c06694b110063a1c41297a8835b41e4088823702163f0209cc03b241252d422e921718ca41e40888fc1069e0d1451241019eaa040401d8db521962f040a294252186126ca1581391f4d04067f793612195001601d8101035a06cc0e4800505a2584cbfa8efd27ea3d72002c131041a3c8c79c8f6104c60af41a2815d000a3014aa7420d808256b4c51802b2061072601d9209041a3c420d9c03b2412117490b8c65069e04740d980292b5a072479141b3807648240d9820d80522be47fb41b39e02601c78241ad820204c40d68015260e359c25088b121fa3fbc7aa891f218506b622e9217036606b2080c03b02460404117820d049e0b446689613028a168408a97f51ec23bf434d80cd095622cc45a882523520f5493982032835093e01495ad1e463ce47b0834504c6177415e92752216085a106c03b24123c447fe8029041908f616d81830936277456c84eb047908be9838fef2fea3d52080c49b08ba32d41918100839300ac08a95ad144a0d1479c410188ba485c08081b39eaa61448164101864a06b200ed3830076514c0b996db0bc651d4a598101003a55720d6d3071fdd0306b3780a589ce0fea010c00b02460084052832f014e001c291849f0182427c127936f1756407c84d82692145030600382231b2a06b480f92e721361a6c633964301820b6c459805f13ba4bb48d385ab09b61944a6641ad92ea041ebf78810814b008400580a5020e3d5499d8f64820f002c01080a50392048c0d6802709364cec19290d91b9e56b43798fff220e041c0a28741206d041e16292e5064a148c24d926f0b5647fc379822f0536441c0e59175020d06b605281ad04ca432a0d6c0a50936048c865902d1b6a0b249b791292192531434b9656818306b463740a58392048c0528f5501825f7c9728f610d3606ccaf28f10836734540d9422fa5ca5f7c01e8523093649bc117829a836347fc37940c182463454791894106463d82052c1c9093e048c05282572fbe09b406081b1055a0b0497297df007a148c24d926f045e360c14dc52309361bcc69384eb053628d2117c20321ca45d41179183064109b69728523093616ac8ff81b38cc6067a0d8c48f036206cc7fe425783fe1d5a052c1c9014a009c973801531bd041e24d92ed15b2121490089dd09d646ec2bd85b1288902960e48d110082123c8168975101a43f4052886907ce0afc6d9938b182a0e0c12b810725a107261368e72833f16ac291849b0de650bc69391070aa613ac3c085732ade067c0e48a9911b509b6136804106720c9cbef8ee52fd654f2193ced9024633b4752899b06463b92192c49b08ba32d4191c45d09361bcca178441087e006451a92d884e7066cba7426d9db24cec77440218042088c0038f45000e425c0fbc58702224f92010c00b03ee00820ffc2bf04d907de19181f71eba009c098858723620b0479c41f7864607dc0138757057e40c4bef820d21a107de01386630262127c0fb81ff04e62d620ffc697004e2dd42c381fe864739cc09880411dbe161cbf6430bafd654aa155c5d70aae15543ba8c5084e70b0465b42118e3e0aaa0ffd1b1055a0c8a010c021061604c410881ff20f209cc30a97df064a15f406c8b97101a43f46c78041064e05440528427298605c46e5818309ba1e043a596d8864f2e5c06c857d004e01041a4817102a359a40a84325804e46c425182bb116222d47908d5b1aae246a139d0790d2e04c41939037007a3d941a892e50946009c45a91a9264e095445890fd10d20b6ca6982c504060c8c56c82a52eb23a241928781136e09ca1a8c58721a90c8e45a91a9116243f4013849f10d24c9c16d825506460fe41924327804e04c469782bb102246c48d48327225601047b241ffa6de04c40ff434d85a617e41708a6b26aa18a20ffc0270d2e4e6c13282c9053217643bb877b0f2e07fc89a834d057646c43a8857d04c60e042c390d2869b5ebc81a42119dd24dbc34b82110ef60a62108c697160a127c76d82111dcd0c2e18590ca8693))) (q (ReplayFast.packedGroup 6 0x1c03740a3800a001c00f86a30cc6127c2f985d509aa028c25288b32456469c00f80050d46423c6dc906c82ab001c6cc906c8277164c08cc01f000a1a8ca9188b32456469c067402581160094002801f0d46198c09d4025803e001408c97df00490466002801f23464aac45986a318de344cc5a83251ea9009615c86a3004a636a00fc0070232007c7224119800e046400f909e8277127c051825682330014003801f05d2127c0aa8119007606b480f802120da0e1412d82af0272090ca308293163e1a0c34388648273197409c4119800a001c00f8ec70276001c9c08119203d05560aa9395093e007c1c64155800a001c00f806f80de423a09dd09b01bb53d47a2406f800e407c3918f44803f01bc00f8e6080df04ec037800505d2078402c801f02764cec0028deb1c4e396cb0692ab116654ac34b86ab01ba05543bd8e64803305c400c413b8276007c02c821b1caa616c06e803b059e4f340a2800505d2127c41696c300d25a6c0e7421b8cba557c128413b800a0ba409d81e1aaf6076a09dc01f027609c472a413b9caa04ec2c981cf11664aac17b8e3a839f129c0c8c48f1c0104ee34b823d01bb00143548e5e804b12345ce93812061007e02c800505d2127c012801f0322037410182cb03a2223c416913f028a031c12081cb0eaa07640028237027612ac45888b52352092c01481cf008224b491f8fae83b3080c24d81f12e6e15cc93784eb143903760128191003e001402c82e931320a4c06e81d9043640dc11b907905d2127c6e8932b1012474417e840703c1086e83c989905d2127c7908d8f1ba2211c0f0c6c70011076600282e9093e126c29186c72dde25e406385ab036253c20c8c01f004a001402c845d242e0644192823703b2010418590d483b308dc7908d8f04b621720c8c02508ba485c06ec01f01ba001209dc5931b8d03767b290370e46432a064d61319ad007e0128059000a0ba4167801f0072080c8b089cf07e603242fb401f803e01be0c88004803f0014c2d989905d2127c167865d227e4f2c01d882d018e05140f081d9003e086c03780dd2bf640b438b8f7881bb57ec818406f800a0ba4149989902624cfc1a780dd1e3e01bc78e40dd82624cfc1a7813b00de3cd41a282af10c901be037858116360374506413b827641d210dc6a9065a41dc86883871f61009610d8ee9000a086c0128f6529ea4362077c0272ed603ba129c2e931320a4c4bc424ba4ee433a10dc0250436001417481db04a6083499d824b1dbe161c19d4253808253d49c690348437009410d8e72849f597cc5a424b8d523b9210dc00505d2076c10d933b026218ac19698da8437001407782b11e4503be90392ab11660cb4c6d84ab0b26002a012c00505d2127c07780c3004a3ba4bef9381206d009602c845d0496005c10885eb2bb65fec08c865d0436009410685d717360f8c26e84870dde1ddcc2086930d2e0ab475d8edf1d4a1e54775420d9db21c8c752402588ba092c00b82110bd6576c01297fb0cba08342eb83e309ba121c377877730821a4c34b82ad2ed5083608c848f041a1a5c357824f205a430c12990cc849f56e42c096c8841b092c2f580250cba1a3c1569207101a204487e91a90419086e22e865d2676557c256817f12ad03be002824f04d2093c07780050cba04c473982e9004e5f7c2f5862b1736086ca3e424f81de016419240ef81de093c0028269846e5d0c7388257804e0384a3e424f81de39ccbfd84d51e723d541358f5c81df03bc86594bd1dd103be32e849b01de0014174849f08ba05fc25680c312ad08f632e849b22525feca35852b2af908de174849f0d2e1aac00442338cba6172117c77b1dd5086e3558f68841b5dac6fb886883ef123c0fb40698b2601a20fbc48d1bf506ce35987ac8017123c7aa4005800a002c7194139859e1f52080c5ef09b60722005c0050202002c79880072092127c0e88138835b220c16b4139807604e40d6849f052606ccc50849f05021b1c830900d00ce1c94131879f19be2d6a0d6c03b2fbe117412581ad20ba403401485870222517481e80211f9e0d145ee955b144906b601d824b2fbe06b20e4c45d196a0f7209cc49f0246126c09c832503a2127cc508293093e048c6b882810d8e4184806826312f207240634139893e048c192813903a3223c165989e8273198c140813883931bcca784101800a3cc40808005039207dc82f41c9800a3aca0d9c663035b0c4c09ccd731aee26848074101800a002c003810120924cec83241018466198c75981010502009c8fe947c8203001c82481230649002e002800b20b10366b348d2e800b001417880d90246002c0028e5525a604e497282d114a633440808e610cc20d349ae835f0e321c6c65486b7063e15442a6834b0b420efa080c13900760b44b0997df25a6040470c4139835a06cc09c802125a6047401d82c72c26168408681d103923894701933b2a76388a0e8d0791c0e4cec62c41c980760b1cb099423260a0d145138a110a9a153cab58a2d078e0eec5118a21063e53a414c8c8e836704e401d82c72c26040672f8e011c22123c0c28100835b04e401d82c7064a584c72d953b1c2104e69698e1881f7061468f40d9800a3804002800b1caa03642478deb1cc24cec72d8587235e059c71d40d9824600140058e5501b237ac24780fb1cbe) (q (ReplayFast.packedGroup 6 0x126c22984ed0236007c01b849f0112008405582ad146e024495588b301865a9478840c381560ab40108a3701222044455846f0d36030c7b09077091e0a72061c59b0be6030a063c7212cb213542884021800a046c00f83391d2a03247528021019e0af475d4021800a046c00f803f1d66008474a8e730672117c027849b08a613b48f682110d2e1a7c34d8eeb1dca182414588f123de041406380dd88be013c8f782110936114c27584ed023e1cbc32792d9074e1e443f7856d2b2d033e6bf8eba8193001408d801f1d2a008401f8eb30672117c027849b08a6138497880ab055a0c5c75d8d7f0d363b94419806909aa082445f40c79d06061428f814d0585030e002845f088a013c24d845309d613848f6803704fe4bc4055812b062e008c034824c8157001422f804f0936114c27691ed0236007c24f827f27ce02ac2e585f32f561832055c45f009e126c22984eb042200dc22281250409022606291c680d3117c01b82870be620cc0ee864f09aa4c0201fc03f0d460ba43318005093e01a406280798a861b1c055879f00cd01a601f81310d460ba4331800508be127c8a293830bb2135402880670f3e23942df806914ae3fba034cd010ec6172415688b3279648acc244051800a117c9c19145009e127c36380790c5e47bc51d9786807f0ba4012c11b000a127c00f80c5000a00dc22f849b009e515422940218b261684746401f88be013c24d845309d647b410891452706172c3859592800b00941788021000a15f4012801f0cc63334664833f0b0e164c72d8e55033e148c26e9718804300fc002c0050042007c15c90e9000a007c351920c8043008401282f0804300840618069000a0ba400f8663093e02242be805102ea167c03381cd0d8e1b2422e8c65228a18e4155871f06e20d7c090408980d200940fb800505d2007c24f9523116622e445d91a7109a474442281d1018e33346648e271c760acc0c38e5f08ba31948a285d91a8223dc70c80891cc9031e0128e5a811316dc0ba82aa80d30094034802503ee395401281191c750086061849b004a007c00286a30042022429181752366121c9e587590ca20ab433b91bf11720644252408980420014174849f011234a4165888f0482080c89f882d03961d540ec4089804a031c19a8025003e001435181cf011222cc2ec922b234e55ac26a80c91b5a3952064ce390bba386a063c02508ba45142ec83350113009400f80050d46073c45991a701125cd472a4089804a38ea010c03b0936007c00286a305d2198c24f811b018e44fc0648523064a514c0d086c70596148c243913f05260084379926f054225e4ab580890e0a29ba064c00505d2127c063913f0596127c00f8663000a0ba406486150d8e0962064c00505d2127c063913f05960014174849f018e454424d8025003e1a8c33181f101921b1c1ed822913ad032608d801f000a1a8c22e9145270617940f040c3804a37aa028c0250b0e168470a403faf1a00960028007004a00fc06e80ce807f009401f8222804b00140678267003e1084067800504ce007c3518025007e2e7453840258192126c24f803f000a0ba406180cf04ce009400f86a30cc61b1c361897900a2148c97284870c8619444ea80ef0572009c89894f5083647a41ff87c30afa5d9c7b440ef893e00fc00282e90186007c33180250d8e1a8c06786c304ce25e4064805125ca190c4ea8339027612942d588b5139646a4285927280a3001424f803f05d2030c00f86a30cc6009436380cf04ce25e4571898d052e222c064849b040603bc156812705da459415289a90cbe0e4c50e90e509d60142077c005003e1a8c01f80ef0672129445c91d1093e0ba40618663004a1b1c4bc898305fa08944cc801f000a1a8c76c8ebb078207d2077c025003e001435182b901dd04ee01f8005309e3a52064c49f007e001417480c30191033e067801f000a009c15c80250d465dac7b040cf807e009477240c9804a007c33186a30d8e094a01fc03f093e001417481d1000a0094c4c82e9052600ec24f801f0cc61b1c35180cf0192019c3cf8cdf15fd032601f8025019e001400f86a3093e198c17486c70192094c063829329e210e401481b70eba3c8a067c005004a626400f86a3206a57ec7b0403f807e002c002801f0d46009425288b5235249dc864403f819e0014133803e819f00947b09077091e04ea064c2e9052606e201fc01f0d46093a012c03f004a088cbef803f004a007c00286a31ce657f4752406f89ba072201fc06f007e1174a319145270617640678131019208340ba93cb055a161c002801f2a4600a445988b5109a46a410d825b28c9086eab28f22841b032400282e9093e031c08e91510a9a161c14840c98262001400f86a3094a22d48d48f5d265640c2051c0390596080c064403f807e5f7c051403f893e00fc00282e90186028c012801f0d46083424d845d196a26e40e68322841b00141068e7281930324011403f8146086c01d845d08861764291849b090e1944002801f0d460ba419291dd007e32ec15686752bfe23e210dc0a3019f518c067801f000a1a8c81695fd1ea9033e002801f0d46164cc5a88b32456469c0678f390e4640520f0ca3908a218bc4dc40a3804a001c763806f80de0014003801f0d463d14afe901e80df01bc00282e9093e0742037c0a3000a) (ReplayFast.packedGroup 6 0x3ce40f28f228017001400380370006110426a80ff31360414027821100f2091c24780451fb241e401691c902b607fc2d09773102655fcbf4907b10861a5c0c6800b0eea244483a4045800a00dc22084d500f201140f29036808b001401b844109aa091c0ff848f000600b40b382a70b8e204c9558fc3108622cc2d097732dbe5a84253903907fe063434b8775122240c2006c0051a22015c7398e951dd233ac75283391d76168415e810d02ba0d1401880e51056208c93e885321fa210410e8217008a5b7c0068a152a8902ae03c8007000a1854034827f014e017c7a2909f1d8e41b40b0848f0d360c12053d65923b2626c2f4801e80d31854002980d00d101e600280b700f226c497883a9000a02dc03c92f100064b340038f45213e3b1c836869b058261a203cc003000a02dc966803700f2001c044809908d6150cacd844120da070c80f4099b01a426a044cec70a863b9203cc003000a4b3430a980d000e01a684f8ec71282407a02cc11329fe066c139944501fa15d2010c49f000a006c0104047a7520d3c26e9548807f198c02c80052776000c01b849f08be013c678965923b20df49a38211293e136c2f38d550eee009400d80c5003a007cc4d84712f0e0ccc0fe4025a3b2179c1be9659277602dc00f989b063a0c3c348401f88be00dc00f81331ed603e41ad860d03f9007624d87490682121c3a9801c8043019c3cf85a501a5007eaee947315a90056b45847901f5000e001832f0006029c00a8003003e127c002801b000e00149d1866320da08b4078901e803f029c02f80052776123c003801f2092090cafb88bb108a055200fc00500be001c24794431d8e0994a44901e802b000c00a805f000a127c00d80b7000e3d1484f801f260a3b1a00fc007000a007c80f823521361a6c1aa401f891e001c002802f29b20afc2cc880d214643f400f89412135007ec3e881929d9005600a8003000e41247a2909f091e536c8364015800600140038f45213e0054a0f8ec6802b000c003848f053a41b2005c3ff083a108c3024003807e011c00a800b000a127c001808b0631000e00280210006596426a837d2776002c00a801f006e127c0628fd11fee3ff435496f30c81000e00580031ffd008601080052cb213549a393bb002a007c012815f00d22ed482f406982620cb435488b721a1009609880052776166c25388b923a2057c320905f2062434412e960120e900862cd800b002a007c001849f20ca3ba411b805100ce1e7c2df8a56803f002c0128015800a0054005811b003e0084023c00b0006432a010c015000a002c001811b0042011c00f8ffe808f001400f8f6521aa030cc07401f88be47142fa85e706fa596402782110cb64eec01b82c90132007c3779787147647bc181831d027e1d2c14c4021800a0084005800307423ba201fc3a100090056002800b000600541d090ca802b00140058003002a0e847ff4015800a0e840058003002a3d9401f80ab055a61ba01fc00b00063d942478015291240da00ac49b000a008408d845f009e084419c8e731d2a3ba432d82012d4a24a4741400b800a117c0278211006e127c00d987d048e02dc144922906d20d9c0fe935721ca60f42224003801604c401f8663093e000c1898993094e22cc9158015018a416424f866300a2019c002845f270613545ec905e802b001424f807880070014027845f093e00840018015008e40b200ac0030016430c7f78f55031a163c6d9800500423b646888131009e117c02b94d9005e0afc406881318aa43f4421869b002a01149ee952d051600348f7810523b207142ec8a1521e5011e9f3800f858a01a2001c005001604c4688800330ce011c0078ff71ffa16041b7400f9a22000c002845f009e008424f93e7008e619c044800e800702b400180c7af823fda001c0c7001e0afc81890350d36000a007c1632c2a11bc40688130d3644b4868800f1ec1031e2cd8163000a013c22f828b23de041406382bf041e40c49f685190006000418340c7800a04c414e81632c2a204c89690752696030e26a9658815b3444023c00500423b7c7398e9519d6011c75d4089855a01a613f8037040633e4744402188be02b48a28a072705007e12682e326ad002e002845f009e126c22984e10236007c01f802120b23b640058fef0b42022497880ab062e41cc5028811255622ac45980692a7a4322044c0211fde00142d08f550236007c76c803f20b2117c027849b08a613ac27684e123da198c108902d29b200bc15f881110263154bb988ab10861a5c00a90cd0c120a2c47891ef020a031c32785ef25b21e443f787e90ada07a451b9597037e06147d34021804a0224010800508be013c24d845309da47b408d801f0422030c7888fc329b200bc15f8593102631542cc912d0d2e1a6c8008ffd0c120a2c47880dd0551030e044802103fe0224010849b000a013c22f80372c2a11bc408869b24fa030caee9035004600bc23b40c3804258544098843102222ac237869b0d3e1a5c2cd81630112001422f804f0936114c276811b003e00fc01b828b23de04140df81c707be030c1ef8cd702f2047c0118375073a193c2ec93410ed21dac2088899112a244c443872b082a2a3c14f8aa281870ffc22f804f23de041424d845309c2007c06e90390dce136413a87bd0a210226002845f009e))))) (q (q (q (ReplayFast.packedGroup 6 0x14f4a14853a80071364001881124fa09cc082846b0105000e00196dd039109ce0018d4d039109c615d8d2f102a2044429927d04db0b945d980d084d716d4ac04269857e3052068cbbd01a103a61a280d109fa03a2104c28b08da1afc0f980bb0102131c10485b52f59034601780d084bb0aec0b88167150d096666f872516e1095e2da80b708d2213c68184c72ec65e148c086e3305d094e160809284a327c425d89ea83eb05cc0e4881b069e1c2438796e081af119c9c1803b124e035ca8181f4849f02bc88b424ba776119c05f95aa848f11a437f42438d7e02ec23684c28483125c22d929f007a014cac485e9099a13c41b6860d18d508f61c8863f1d1108de234822f802a0202116c6b108ce56ac26385eb0456152cc20406faf2a073424b806e8457119cbe642298b4e116c8b59503023a0c7450542258d8248520a1ca3d283227fa053d445028500ae01580a684475dd440093d8843b30fc2598c3a843728a4471420f8b4e178a106d81b21c90826466839d0c91081e3609832840b06ac0e4840502ba254c4c4886d21cd009632d80248403125cbca862f08a107f62d3929d17aa178a0fac1f52c92131c35d8eb72a5d07de35f80b508ce131c0fad3830a9a4542073c2bd068a039c10e41f381761afc6e9404d88ce213c55a95d90b4e18bc8b5404b88ce0a2c05d86bf2d520204026804b2f3a23320f8c1cd00df537426d806e83d316d48b588ef039a02620f2d77530f507862da978510e60fc40f940038006240a02ec00300b90776001978283b3000c6d241cf800642ea0e5c003216d0726001906e8387000c76841b980063b3a0dbc0031fcd06d60018da2835b000c6d341a1800641420cec0031d95064600190a682b3000c8594155800639320a6c003215504fe00190bc8277000c7d0413380064212098c003204504b600190268257000c7a6412781664c12090c49731ce00ec029845b2b121c2c38f95dd09b6040c27885a701fa629c33e95050b9a073436292f9289a1e443ba81732c0a469469a87370fd5007eaec965923b211c42e5801f3135046e0e685b50236072c519411b839a488437987cb280d046605c812d0b6a238ca8684692c9226d44d9850109fe2524b0e89ba8227126495e809881fb126c291848681f75a240e680dc81f3548455a40f18d8258fa077c0332b8a374c18895ea81bb639c029803b2b12036ec1e854681af125c01d98d322a1034e294867f1b95033e35a93b5090253aa053c725014d03264718469109e592466940ad88d2036a053c2630bba0184c48862c8147169c24c85232c0a15c40ce919b09e61b3ca0340998a46169c24c91ff285e1bcc2438901280e1b3c2798369033a0e8cb02401d8a520072044c10d0d0101e626c97c880d3147c02fc0cd0789014650f8c76807f0b2c01996130936013c291820303e2035c051926f08b245d430682a306ce4a62010c0330596584c06b401d82e6155a00ac27f006a32fc16291b51d11003626c804480170614ba8400789b2143a002c4d9068a04340ac4003800a127c005801b002a4eec01f805f0006001c82482432bc9000e00a803f000a4eec0058003044606b424f80050036017c003906d2092426c80f8243080a0abc0064015802a008400180051362127c005801b023600dc22f804f19e259648ec8a07014e084426d822708e2031497c96132f0e00741154021800e001400a89b1093e002c00d805f20925bbc0aa924d244d005624f80050016006c01b801501160084235959b0882176426a80070e0603fa010c08b000a001c0348098802b002c24f8005003601e401b846b0882135400a8f111e623c8c79c85a11a820d140564015800a000c03c959b006e11ac22084db093e002c00d811b09aa001c04480c9009e084496c80d30042123c067810d0062005406e402181a60014235804f0422002c24f801b0006046c83c903d0d460c8c028802081bb04342d0815d068a039493e88411a825a847c2818310e9034e247800508d6013c108800b093e006c001959b0bb2046c7e88fd91ffe22241918ff700a223dc03340cf893e001400d8fc3201e40dc80a85a10c76548a064c49f000a002c00d805f209241b41c28155015b04340ae86128113185424f80050016006c062808880f3127c002800b0036603402f8007209241b484f909b203e5bbc20282b7001b09742d09204801700140059443007e000c006805f000e41b47a28d951d8e268c6dd901f0df622ca006c005001600fc123800327460034003906d1e8a407c016848f057646c42cf820721450116697881124fa2034450881510a6059c1a282bb005e171c04f80e90c36113a006c0050006002c9d185df288600fc9dd849f048e00dc6768ebb1dca3a941a2800d0bce17d4934804500f202ac7758cdf0d4a1c945f58bf10b5619f41dc40ab8ef616dc2a940798afa167c1178552808b001424f8247001600342fa944319da000c2f39269007e4eec7728037293e10e41448359090e1cdc24e81b517c21c94775400d800a002c9dd94431dca000c676803f093e091c01b9549293e00347758cdf0b3e1c945f585ab0a820ee2006c6b726cd002e002941f000e01e400280ab001626c413f80a72135002e0558079000e00141238003006e0264235828b2b36179422085d90bde135426d800d01fe013c10892d90016) (q (ReplayFast.packedGroup 6 0x7cc10c4007aa8e50fc0034237a7d6516210cc00b038507ce88981f281df569c07741f38176012c1be884f08d23b9476392f71dbe126426186c11d6e3bac3b1872518c203463a491948137026c0e7983f0136002c774409b81a2002c04d41498ed61d8c171409bb07e3b6404d8deb022a047426c940d1d0658940af85971d7606043b5800513ea3a943a382bc8137026c76c8e55218602d401d82192849026e2cb812f2b4e02d401d809b028a0524a128e27000a38ea0a4c5972062001483a412f9dbe44146f540d182aa0c140a6400f805a056c193400b8016003c8324079ad3a0bdc4b8400f8016003c03c80d1017604bc84f950d28ae4352097c0bb03e633ea068c0790016003c0688e61213e0454013945d27b2632486a40d180f2003c24b800b08b6047409782251cc2437401385a328ba28fc2d390d480f3002c00780d100f202ec86c90cb11c611a42cb84d5301e43544da85ad31164372068c00f009601e60058e613112432a005c0d1001e002c47184d500f259fc00f810d005a08dc7c28d37209101e6007800b11c6135419c8349021a00b48e48317102249f4b458f851f5a013e05d950c8017048c007800b021a0c5c03c804f068205240c2826d2662396c0c7802d08b64f6c7224341a7ae0d3203ccf85285638ca027c317009e126403c8149030a09b49988e2723920afc40683130682168c1128e6484db11cc4864079862e013c7bc91c9057e203440883412352629c35f834a809f3eb4a158e5a8017022c08e810d02f2002c7d3942b1ca9002e0ad859700f2002c4f7804f2f82204c10884d9225a16b4136434f9f4e39540a48027251a02321a6d6531c210d2e7088f7912be3ec2136d4511f69084672d90c31f5a04542cb800a81a30344007846904da59fc00f807923920c5c4068211046e417cbba90488423416405d821084db003c2348339021a472418b88151022214c93e834904da58bcb1282ec84db11a4104900f057e09b481e4349826a012c82c4339801e238c26a884f0bb214d42cb8163301e04d4025900f20be0afc477843126810346007833901a10cfe3b186788673048c03c93fd1caa472418b880d1cb6063c188c45b2eea39120c7c499199a00f40c740d18246003c06893fd1c65034608680d106720c42134d02d04d23952188c15b03fe0c442c5818d06250c460ff815b012220448d4833f0a522034188834188b6305472297751cb50c4618882ed0d8212642d3942f0362154c8c0843e867f40b472a895f21910ce608686bf08ce0c42189d17f01210c460ad81ff0122204c42182d5314e62a4176c31120610b56816827120e50346086811d0b2e03420dfd37d1cb5034629a808b05d9013ea6c8e27297640b2007c1cf009e0ce406881a1001e00b419d40d1809e0ce406881a123922034007814d21fa22840d681332206551c16d84e10625034602780798416058c2cb810d2392136413a8813108644b40e381bf00f2514429f8377103a062c8bb404f8672013c0e5812d021a472415f85dd102a2044429927d01a20722027c46b025a0434027400b830a0b5441f800a867704ec9ed813286734ff40aa433792ea4ab44af40398072083219ad86103dd0cce199898b0b5a2f0a199c98b13120cbe2d6842e800313640af810d28760004193432d8076599cc7380dd2b1217d437684de83df02bc0f7432982420372193c10d2d6d0c86086917d19c9013601b969d009a036a173d7ad05ce0c7e1b49702863b00f41064303860640f214cc4990532130a18bc15b2392063440988432bd90bde22d84eb05ed0c4e26989dc862309c483a430f822a165c437430b88ce249c22085e50bde0bfc26f84cf2ebd0a7e14f81c884f71b0413d428bacfe0904183845b00a60b5c2758cb905ed084613f981f010200d416281af01e5003e13f800f3135012e14580bb2452012a027c2710391009617481232cb2117c02791d909b60844a1a8777004907760e481dd28e1036e22d958901b6110a081c45b092e32d4ac481030de651a2183d67f007a125c22d82412b1232d4379430583920c0e2cb976f00f10bf69d4834f0e1e55aa17bd2f9253d0bc61788a4114b212e44a642f18d2e5d5425b84bb12950bb60c0823b13d627bc25c893c85c761c483d42d7893250ba168c49916324fe214ed67f053a090211bc0bb04fe08da077c0ef2886012c05642cda6924c72163c0b326c904e6157834500761974167813900ba0a4c432420d8cba0b349d5407b806a0cdc03d41efa48204d203dc463009e5a74aec95eb041a01ea004c697233200220cbc19703dd0b0e988801a83fb12640fe42bd807a0eaa04fc2bb013d0aae01494988403118410040078b2e001a03ac69d00e90aa60b486d0827304e4539400985d20022077c0bb01dd09863888260813f00b404f42a58922296a0d8c52303610a8e3a4877e8147501c0518745257d08be234827f017a08ba14fc2c118290a76b3f803d08b6014cac4929f09d617ec26f4083833614bc041429b81b241d214cd8d109810a5e35a9448851f1ad4bae428d8c124d4c146835d051d0a462dc8a2e851305a433241a5892e116cac481a508850a1e15f81a6850305a418d40a7aec656acc20812526790296b3784d9022215fc0524083aa0e029c2bb406b81f211a44718037026a5d8c0418d5f0d7e0a2c3ec806a84e7) (ReplayFast.packedGroup 6 0x37ac75d8115080a0adc0268edf0932169ca55869700da168c775975700c63b92036c9a7111a252a026c1150b16063448f93e9038900d601a804d02f101967748ed91d063aec2cb8304809b013401a802100160ba40bb929d09aa01cc070815b00ee1014032806d1f6604340c289df1a6a27a2036c00b004200d4026807301c2056c0bb820f0eb2024440a91bf109e11a42ec9749314d01960bb929d0b4e148c24c82e905ce23cc102892112aa0b642b9806d00ca080c2e18103263101de7c69079021a4674016881124fa5a2a039c5a70a461264039404d806a002c0268071a0f23ecc0eb90d4809b00d4005804d0b1641d4202810d028d00d6010800b006a01c403b807b01c2024c86590790b2e58548be8d40812708ec0c0855d0122204c4218093080a35042d18597219a04344f189e9037a213c23488ef061a060c69f920e81531dac1e99596812741cc2cb929b021a0b8c4f7407b9dd23b6408f8eba80ef002c010807100ee0384b1285a70a5e12640ad807b1b9a41e4086802d080a024c4098843037a060cb0285730e9a213c47185cd147101ee005802100e201dc0ad80e12c4a19440488815237e213c23485d9262a629a03bc4990a5e169c039d1ff031101c6010800b00e201cc0708a3700ee01ec865830321a901ee13780911026210c8969247031a430c1a497c680ef0c9c83940739dd201cc76c407180e23ba486a810d0b160762038c021001601342c590751dbe36fc6de810d02ba467401684051022204c93e8843037a060c42788e308d2135426d84dd05da038c97c85e9019602a2026c00b009a0384086807a809b00840058ce91d763b7c0ae860f009a3b1a01ac071006901ce75d82491dbd01c62cb85350042002c17482e711e6057c0c0807300ee01c413b407792b625542d68d3a80e7000483a811f21a900d6010800b05d20b9c47980351b620a0c839818104761014102895505b2213c471846900e209dcb3f85e9024a28e4b0e80f6806b0084294803500da01948ee80730932169c8ff821a80e701cc010800b05d223cc08287a700ee07642be858b20ea1014176804d11c659fca8b961d1825076600580e100f7056c1898091031a204c83a88431a8101de7748ebb1dbe10140c681d8806b008400580772a1a162c17488f320ea435420282b712fa0b6403d8203006a545c07989a5073a13fc4d5407780160ba447982e700420d2c2d383332a06269c03b82ef12e50d2e010800b0f4e0d2c0c690751dbe435420296df22fa0a9a1a5c2e912ca16cc69d84368693135447142f39db23954141842884ef0bcc25e8aa515260bbc53d420592a22a24542807105de29b20f9c26f021a0084b4a9585028a08dc13b4179895a05e4010800b05d2043410281f3063e11a44f5431f89320ba42568179040a248442788e308d21c2c0928a5509be13342bd85730b5a0c7c3cc41f380160ba42568179021a081401081a3018a09bc4a789df14ce08dc039806500e20b9c25a84bd04ee114c89981f28507432c15c8ed884ef425c000908e84df162c2cb90c2840b02fc9f041f3957e0bcc0c6815b1dbd076676f858b15de16cc25e8eeb0d422bc2026c04d003d0676a868e10831333a410d4147807e03140de883f107a4aac8ce8e83125a3b7a062c185031a3eb201fc15b028e3a0a010c00b039e00840a6811f0391008606281cf0016072415b802105d221b4b0f810d02ba00fc09d817313c60b2c0f940c5839e070c00581c9056e0584048881123520ba4062802110da0434016961f12860b640c489b102aa21f4bef813283130ba4363974b129900860e7800b039200840a6811f82ca165c08684d9033900860c4800b0392008409d803f83ae05640a58185080a0ba408680cd121606f40aa883f107a209487e97b728b204b401f8132804306240b9800b03921014174810d02ba27a44aa811d00e209dc17382f3023e1b1c1c78a97068a008409641898016072420282e9018a073c15b897d05b2080c10581c302c20244409884303b2004c08681bd128e062c0c4811d05ce015c01a820501e60b741ba839910f625b414188570d8e18541374343852a04ea19cc17d1cee25520ebc18503ad0c9eb0a83e520e90c5e4be89810fc2261a182c34311920ed2181c3e52c290bde49f82e9012e07d431289f68447169c291927b2c0906762029724813710343b196e68017026c005819d057a38cc6bc81a11aea00a4a158f8502e60bdc82f85a72c4a4a7426d944d0b9a639c111904885ef0af4719811500824fbc0ae903c857b0684b4a80af2b8605147c295852092543446a905e83eb06340fa85b3178610bc4fe41f58b160634500419d833a002e04d800b307e07d2136ce2728563de20fad41f02aa045408e942b027605cc66881f383ea04b2027cf8d068a3de2005c09b0016050c0e1804f1bd6047401481c3009e37ac08a85a709324f6440097751d8e116c51f82250b463baa0dcd4571d8d050e76f818d021a050c0fd8dea82873b7c0e188e308d22ad4b248ec709ce050c3d38af28137026c82c809b0342026c0dc81f30b2e0cd48079065000a40f20f9c09b03e64192015c699005508663a482bc83e70c0c71941b9813606760058eb28137002c04d81b903e6507c0ce41f3a2263b620dcc09b001607cc10c941f037108668898ee883e7026ca0f800b0136))) (q (ReplayFast.packedGroup 6 0x20fc41297b70cc204b2009c007000205da007c13b28560552003c00b279e004c000803f001e001c1a782950681004e000803f001e007400583a12776213c2348e7911c6182c0098499277a1bfcb43803f021a27acbd6831f221e21e4831401d86860532007c01d021a0474007800b000259b40d180c513bd0076007800b0002213c234801d007e004a00ec20f0d0a629a009c00103460314532400f8002002c0e1803f021a00b419d802127c5001e74182951db10006005800f006a001c08680632ce20cb4b15801d0026013400095e1004a41d2026d073080a0132031c14d0392055401493d9004b165c26c815f1006201c9158825108614fc07283c31211001e01a800b001e510c9dd83a12d32001a009d05920be4bdc8244007802605340e481a1039604cc086815f09b2165c2028007046e071cb7384e909ca062c41e88410ebe43f445088ab22064efc28a82dd004900d600580a1001d007672d80011ca9003e007800b006a018cb15801c80c7070c0aa9889029900d600e800b2cda003c00581c302aa01040e480d9269e04b200ec00f006a0194086801d02b6018c02493ef037e430a00ec00f021a00d4032801d001601cc029981500e101ce22d829d001608ac26a82d5301e0bb2038c45b092e32d402980db002e115403884850a6250e420c951f06da60f43064071892e116c02980db002e11548dc8cb5317e19642e8836d06ce13c40d486d903021eba032c12f1db100d6038800f0286002c08e810d006a018c0328ccd281236fa038c36506c206a4670406580c60124294801d00ca056c9f78e5b00db0a6c81840658bf24d749ca949f02b6121c25884af2f9624f2031ce45212e49e4a2e40358016003c933801d83860554b258158801f002c00e800f0a5e59ac9dd8013035a06d40e181cb029a257409981630b2e0434a7c9525000e08dc40688110a3a146c274818b114222ac9df82850c0600963008260801f00740128ab5006a238c26a800b1cf2003c86190310dce41d201aced91dbe4bdc7634025838605640a692f7301e030c099401d80160074012884f08d2589433e98a6804b002c00e81ad004a00d40fc812c806b0724016815b021a077415d8345102a2044429927d011215640724025838633b467488e3293e589200ec00b003a009473c88e308d21354007810d05d90096005815928ae04cc010c025063100760e18edf156a06e2005c063003a00d4010800b05d205ecb4a810d023a0194202815d00da27a42178d350b5a277c4f781850b2e3e9a032d073052a3e32031c00b003a018c032806d021a1014010815d00e2432c730859709b21af4b7388410ece46a486e92af11de4362038c06302ba002c00e806500da14bc0108499023a0434202803505d20adc08f8e551b6200a40388073012e284c21785ad11de0ca4864908f31aa4aba039ce55093204741748947085e16b4b2688ef0fae03ec8648577211e099c0c1849316f101c608e89e9127a10bc477898504a101b6202804d023e01b2026ce55009a430a032c00b00c60074010803505d20194b1280af2b8a5a5419a884f11c607bc9d48125060223bc150842f05f5019600e8065219601b600090d480cb007401a800b023e07cc0c690c280c70074010800b20e641e4031800120ea126471d81150b2e04740af84d901360b8c83d8a2f0ffa0bc2031c01d20e6165c83c80350042002cb4a80af028a5614836810d09b2000411b809b20ea060c17184990a5e15cc4a5931913810076005802100c6007403884050a6a043403b815d00ca242c7d9406580160ba4010803500ca018c00e8071080a043408e8073056e14d403b890b00f6060cb02806d012e284c21787cf0fae501cc5384390cd901b606b94ab128e01b4362407b9a5a06f441e884121fa46a4a2c92af1f2e0c947d840738a46083c0fe807313d101de6648e11030a052c06681bd107e20f441290fd2f6e4fcc136828b1c8901c671d942b1f190196032800b003a01c406281a300c600d4010810d023a0bdc0ae89de803b008401a97f90a5205cc00e84990b4e47fc5194073a53a169c24c886d0f9e1f7c2b898a708b6466a00ec063006a008400582e9021a0474032840502ba05cc4f4842f10da0fd42d9813d003a27bc4f6911909fe27ca032c063021a38ec0fd907480c7002c1748021006a570c03280af2956540c23686c500da5a540a2958500c6101402b819d030a2584490810d128d01b669a87d72c0901960058021006a570c0579695028a5614031840505d2068c062896111e608e2031cf8d20da0334470950d20e900d6010800b05d200d405f807300c603840368e7702fa0bcc03b8597060610144ad8211065e0ce2031c0730016018c0324073801600d4036807300ee101403d90cb061e398203dc00b006a01b40398077080a28dc07080911026210c03d80930b2e10a472a4093946e02444098843102a22440e396d1022a060c0548e5480f709bc0e396d1022a063472d4077a0e6622471d407380160ba401a80bf1dd23b646f58ebb0b2e1dac08a86bd080a0adc0b283172dce20fc16c84d516a217642ea406d80160ba401a80bf0042018c070806d02c201cca81809108520c44406407380c6002c01a806d02c2101407080911026210c53a858b0852396a036c0e1085238ea031c00b05d200d405f80211dd2) (q (ReplayFast.packedGroup 6 0x21a011c1c3000605540e78111053d000e044800311c61354000952100463ba486590d5005a05a416640238006238c427870b0112137c26786ed307a0bfc035800101f25484b2480b908d200dc011967f04fa4ea416c805123fa026c256817f1515008e00188e3109e1c2c04484df099e1bb4c1e82ff00d6000407c95212c92135405c8469006e04d491b873700ba47f4101802325aa026c2568a470126430c83a905f21a21a740f3409b874a0662049d7c311ea3e9a035c00100060224117806a8113000400180f92a42238cb2480b908d20224774909f21aa139c049906520f203840b3844d01622562049c5b501720824bb190d92c32008486e40898002000c05c84690b6a131c07c952111c6592442780890126011c16c805123fa024431c897e80a33b1c76f8ea51d7601440f64093acfe024608c800080bb182c7638edf1dca3aec75984e7056e31045c08c3d0c420172044c003000216d407c952111c6592405c8469109e0824bb196192a5e045c02c808904ae323c0ff81710aa2439c3cb80df21ae23d47da4089845e000202ccedf1dca008477540159d8e437c76f40038386016409681cf002a0534000801b0392000c15485dd03950166000801b25e604cc11a81cb0092124c00a814d039e05a40e4876b05820a9c40a880d102646fc450912d04e64efc23e86790c2e19da00ac001003602dc1be8133039e005409681c9054e203440888a124fa059c01680012a8e437c074815901960334a7f813a802b00b4000801b016e0df409980490926073c01b89b104fe07240b382c1054e203440888a124fa437c0ac85ab00b204ec06694a5058a4bac00a8b83087208f40dd4087a92e0b14752407b9c8a384419e8e5a80ef13641de87e280bf13641a2805e80bb089c59a405580ae0174014811100b6200c915884d00aa06440f5813080e70ae40a787630b2a024440a8813237e44b497d931280e31c941338b3f229e290a037c0bd289101960b484d9225e488a026c1570ec62c4a025c76b0582094c8ed881308fa44b4587403f8172487201ad687226a547a017c157005a136491180cd101a204440988a124fa44b429c402597b24c24ad240218b124b2200fc12921bd00763b191088017009c08395948003000400e81b700423a54c238ffd2ce23f4400f8e1904ce002c7f7832d1fbe49d4b3c804d100620047fb86a7104a126480087e30b5a335200fc001003a06dc00f80218002008470c80410016203c7f740218002002c7f7801d1a8a351c0db884f0cba0b44063401fad323a5200ec001003a386400f8ffd036e59fc7e1800b00423a540128fd104b600ec0208fef0222087c40182eb1fb10086000801d1c32007c7fe81b72cfe3f0c7ff8975102249f48d48815237e0afc020800b1fde044426c983b2f8609d43f1821f1fbe3fdc1098f6f11de557c8008651067d007600081b7003e3ff40178e950c6e5714057800b11c6119c7ff8fef003a1aec010402f80023ffc00f8ffd036e59fc7e1800b00963f44159884f0bb23fbc0179595102a46fc996900111de5f0c7fb4021a002462c4de401f80023ffc0058615003e008401a8fd10d3a00fc0268fde80c749041658219171212ec5d1404d80023864020800b1fde06dc08e81112cf24b3c1788ff7100620042be8499104a248c3f18b16807f351406e81b6806b000400f8025b07e06da010c001036e007c30a800b03dd007e0008fff1d2a007c7e88021001e3862010c0011ffe3a5400f8fd10d3a06dc0058fef006e11a40878fd8803f000474a800b1fde007c9be8e18803f00040db800b1fde213c23488e301760df400e86c11d6e40042ca87250ec6311c63084b301a100760008fdf009213540058fef036e021c26184c7093215f47fb96490a32139c86f82a5043a228c33385e080272c54630400f804e468c13387d28017000400581b71a8e351400784990026119c37993828027000400581b7001e1264c1b8e19008204440098fd11ffa048400e92ae802706dc0fb95a717723ff47e18f6f02163f62007c0011fee002c01d8d45036e003c70c81110052004c1a38fdf31ce125cac481010651004e00081b7307e002a007c001036e002cae196952b0a3dbc0a288c31fbd002e00081b70016003c0098ffd08ce540cc1698a68027003c0008e950016386402081b7002602fc7e8950304ce116c8fa801db1923f7a009c001001638640078e95004e01040db80131fbe5dd496040138002002c70c800f1a8a06dc088822904c60c1c7e1400f80023a540058e19004e06dc7fb8013017e003c7fe8111068e01bc7ef400f80023a540098fd11616002c70c80270082099c8fa800f1005004e0008ff71d2a002c70c8041036e004c7fe967f1f8603647ec40138002002c70c80132cf23f7a009c0010016386430a8e95004e06dc22d849700a6044411284e12296400440388af0a25002e00081b71a8a351c10d80011d2a06dc7fb800b1fa22ad47ef802d00022c2c86f88a3001f4aacbcd400b800206dc05d82091ffa11a4471801f09aa3f7c86f88a7115e330c1039000800f01040a840018002001c0bd8001003a003c005966d0026000400e800f021a04740d180c5127e02d40fa8e5b1f5a41d4485905e803b001c000817b002600cc0059443000e051400082bd049e06b409d81c9021a06140668405037a) (ReplayFast.packedGroup 6 0x15c0048003000205bc27c82f51059003e005804100ae06d40048003000205d496985ab29e2178c26a84db005204440078133092652c4967818310062004412884d114253dcacc84e10bfe07442ba81c9025a21dc07680e6801f000c000800929e213740da81ad033d002e001800105860552004c003001e002400080b3002200ecafc81453126002c014801508ce59fc9c182fd09aa592402680230a3e054c81890750ed6017a011cfad16023e5a00ac003001e002400080b3002200ecafc81453126002c02b8025223e490401182fd31320a4c1ec804f12d5004601d98e72b1200542f7943d04010026007800b0082015c001800102b205342bf8009026659bc60188a90276202c27c882d03420b2c987812c8013003c0a681590a32002c0208057000600040a9813b09f220b40d082ad00120b2c0e4876b02d6015422e8314801f002c001803b000205d4afc8159001e59e4099400f800600ec00081752bf2056424a92d3034200240da81ad27960ab4005804100520444007946308ba04b49c1914504b6135426d947900b60b6c4018141104a07243b9813a801f000c01d800102ea57e4969800b0082015c0e586c700ce00ac0e8812c80170004001800f002200b423393832c92135401d89270bb259fc17e80b3013a0ab4afc81453126002c00c8023009a017481890751f5a00c41a2876b00d1017600088fb00ba604c70898291f690176722982921450136861908f20e6292c816402d800600ec0008011016657e40a29893001e002c00c8023004a49040568e271c7601d472f4025a186423c4618fa68047417c82c904930263e1200cc001024e000a008c0010006003c01d800b02aa05640a681332d1a604c09d400f8076002c0758cc902aa02ccc73801501b60802005c175259a57e40aa40038006002c7748e610022427c007983b2195003e001800b1cc2004484f800f00820794011401180163ba400890cb00064df473040118016008c007845b1b9a373c191800b0046000400795ef017a16bc8b584991b9e046c362400f8016000c73090d5001e59e484f400f80164354774800f00225f0486540118016008c24b845b000639846e68dcf1dd200048c494dd21ee137426d8fb324d65a42007c00b21aa125477480031cc2009c011800121b2090402990372372098c5bc818303263ecc962937d2195002e01180010022003c2338019093216bc47798c3004a009c02e8083005a002c82c9067009a3e12016c05d0046003c00c88ef08ce000401680a3087d017600880250082008c00080190b5e003c233916b0d2e630c477967f29ba1354016805d234620448d482b9004e044402d825b205a069c81c405da01e41641439066805b008c00080190b5e003c233916b039a12640d840258046003c2338001003216bcc61916b11de126400880031cca38cc01281e9010601cc72a4025acfe389c15f88ef1cca073434b94dd09aa0c940d38e548033008c00780110032009402e80412cfe00b48d1880d114201ac9c6903080d70104b378061a03e0364836405d808259fc02e8027022201848d188112352016c12d90312f8240b2030c2f920bd0176000849708ce07c48c4402588ce000405e86bf04d65e5400fc07f30765f0484b40198046003cb3f80110006396c713801f1c66536440688a10032437c7224019acfe389ca6c8815237e0afc0008497052239943508ccd1992000447a97c11c22395400c823f2d21007e0088023001e59fc0018e27057e396c23380010d7e09acbe18e54801f003c008802523fa1d5a007c00300460044012800f1c66007c722804909260ae400085af0932467440689232eea145c2978e55005e384200fc025000638cc0088023001e116c72f869d233a007c72a816909b2079c71d401fa33a205442991d1237e332471d8187031e389a007c01f001e002c016d0492cf2417a007c01f008209040079063206a468c492881123524ca2007c00f066e403a00fce331cbe396c15c869d005a007c722402d9cb6397c1208e2721ea23d402886511c22631c72a40258022008c00080bd004a57bca2486c1005a0104000849908b616bc0418150805b00040128023017a512436082e90246004400195ef08b612642d780831cca512434b802d029e017472a8595009638ea02ed5ef08b60262012c0110046000c00080bd005a0094020811100a201740a892cf1006200495590fd011a0514030818300d601fe8619679211d01ae2da8529032d01866529459212d01760009839053a09a2028d7c1037d009600080bd1cb6009472290df11464aac1538e3a804b60e414e8e5506a6389a00ac241034900460018deb0082008c08880251d663aec15b80111dca1a749578015100601fc76c40118052119cb3f8ea504b60d1402d8803104a213410b82150bb20044198843e802b3aec0888ce9255e200c400884d114207ac75283071d8e5dd400a4025800637ac0118001017a3aec01284670d7e57bc13597951dbe3b6476384d902d62c02012cebb0046000405e80031bd604440208ee500a23b643b5816b004a3b7c24c95ef289216bc22d86c101063bac3c2817f1589009626c8001017a0c6c0128ec71dd61b04b4440519bd63b9405e8ce9195e3b1c02881131dbd014605e8029022259bc27388a7115222bc405851300c23bac12a82630d82)))) (q (q (ReplayFast.packedGroup 6 0x1c60008e7280db000477d406b80023d72034c0011e61019e0008f6880c30004788405f80023d5202ec0011e65016e0008f3680b300047a0405580023c1a028c0011ec9013e0008f60809b00046fe404980023d8a023c0011e1901160008f2280830004790403d80023d9a01dc0011a2900c60008cf2805f0004682402d8002345a015c001025500a62da80b9098d007600e8486804b02bc23684c080474ea4be28232803b240400e8570803f5a6483c401d8a5a625200bc6b10932119c00b824a80370b444274019a78e0b3c32e95712f8a4ea4349401582de542c47e4011892e116c65a83230de603f418398a72a3e60c4a03400f80023d7a006c2b703bd000e15c8002801702bc2614009885e1e1455440079786482a001c6a1034d00060058003001200040078041001a001c3588467002a004400f80178b5e45aa008d67f08ce1ac4c538016800f000c004800b001e0104006800700ae076c008865d0116203c00f9059219240b4b1282b1095a023a008c0612cda0042003c00d0016003c02080090006000422d8497272a006401a800700ae0a4c40790c91f56635c86640078012125c00080030b6a116c8c480d3001e001c005400d8016003c02080090006000400686b9017a5a24886801780c20046b3c806c801f002c0048003000206ac008800f0c2a4eec11586b12cfe38cc26a8e2705620054722865d28d61d6471d8167068a34bc40a880d1022214c44890fd24fa0f5c881809f080e105a00ad667002e59fc23386b104564eec24b8cab08aa114c8c485af0519003e008800b000600240078e33002a391424980490cba076c71382b10036395402884992c4a44a47088517005d006e008800f1c66397c00180151c8a076c09b82930016002400085b52cda396c03d84e702e25304b248e3b02ce29e200ace331cbe000c004800108b6125c9ca8293026e005400cc6b50b7212fa00ac45b1cbe399401a98d6801f002423480010172000c1479521001e435cb0d872521a1003e0058009000639e400080f92a4211a405c828f11c65924b0c8015001e0a04824901f0df2425a00ac09100110046004800300021ae405e80110bd608ac233822d014d0046006800900061ae400080bd2d12443400580111cb6391427395470b9e228c708922b002a0a2472a40159c4e02f435c85b502e214a46e58e3b019e0784209963102ce0d14732854515350046000800908d2000c35c826b11c64434bb195810afa02f4b0c96892c92135442785d90016003c07f801105024342008c8e309aa091c244801109ce40c402290748023238cb2484690192186410e400fa186423c8648d2b2199003613280028017000c0048001058e003c02b80090006000400680bd00163a94b3f81da80170024000800d017a3acc00584d9001e0444014804104b6016c40188251d7605ac6a6400d8016136400781110a6a01040048003000200340088ec72cf24b3c76f8803093216bc14b882501061f8c74140119d66015c22d829d224662649cb400d8d724434b448edf1d8e15fc060400b801e010400480030002002c05980bd1db200347639679259e632476f400d822216d4759805708b6125c655939523123b94c4c82930d6a282c77580351ade01c2005c0010016454c006400b800600240008ed930723b1c0059679001f00040048003001e0b1c6f5400f802214d40008009002a000c07c884f08d2238ca9093bb051e5924b4381250f2e003c9e4968d227e225c99e81e30d0e0f3486b90a330263ed2007cec7001e3b7a008c0010012004400ac0b3017237aa008c00900020044a908deb22a63952008c0010006002400880151caa3b649e4968d028a009200ac5b5045a454c6f5846911c60a3cb43805880230df4c1c8e54801f3b942738ca11dd50036004800300020b1c76c400bacda3b7a004c00900060004005936103420724006813902590036000800b000600ec9b0820c8017002c0a6800902aa4df40e1400b8012055408880290082000c00581a1001a04b412d805b1006628495581c31a5e0722006c00b063a000a005c0030012055402081b5035a000496981c3001604b406c81c8801700f42fc935d05a606cca4f93630d2609343bb81948013000c000801b2886070c0d693bb04f2072c099849300120534005812d001a0722005d3a300350026000801b035a000c13c81332776072c01b94430386268c096804703920aec1a2825d0276173c0ac852305922eac12c813e80070004001803b0012073c059989322a63ecc865800b1cc2010400a400b8012000400181cf0166454c865803b31263ecc1be9521213e604c86a4009801e010400180090002002cbff869711d2119c01d95f9028a02cc8a998930222004400c8023003a1b048318f85207a042c807401d89b20444015851f0fc649f4465801d1b5214f2015cf791f6200ac7da402380060004ac3800a8033136402092cf1006209441087e31f1900460888041000202cc7d390732192042c920902c801f002c0008009000623a4233845b007657e40a280b33126548471d8e111c8a397c00c80cd1c660b7c948400b801e053426c800b022200a4008813309260104001800103921dac0b594b1259e060c40188012456209445082730fc60aac28b83cb02750046007814d00160104008813b002b0cac3f140118016) (q (ReplayFast.packedGroup 6 0x76015814502d20056b4a807080230054008802b000a01840358ab511c611a405096490922139c2c588370136570c038815b1876153455540158056005400280f901410056224801500560044002806b11c65924015800508d200a434b84e7035600740388491007e02e401b884f00d208742c4806700720144070809f17020a9c16c8227101a01f445097da802b00ac2da8011002a11a401b82092ec6337c035804f0042019a00ec005259a0182008c02b0932169c29191ff000a11a4c5381cd0435003639286a7002d002600081b700f623bc023400581620044038801500be002404f814500320144015876b003a026c0b780610b2e001402295a7023e01a2004c015002201c400c802b0162008c00480b322a10026030811500d2017c028802b013e1dac20281650e720034004806b11de013a011d4df00550056008807100560054c1f8068802b0044038802b002a492c0304015816204440088071003201440158015013e1014006967f009d003613392af100a003200ac1ab023a02c4088801100e2006402880450566027c17e8944802302c400a80690046018408a801100be009c015815b2392204440991a9108621f4050849708b6089403385a3038e102404f40238022017c00a80690162008c000806b005616d48888497014259bc454880b0d7202f401d82e1045a011488d804e8047000403580b100560054008805f004659bc45192ab00a200b6153809e8023005403480b1002201440168061000201ac01780a5014100be000806b0afe00ac05e805108b60d8cbb1824100ce074c022402d8056009ca0580a1092e116c26c94b9102644b40b1802b28a20b34033827b00d5004600a8069005602c404f816d005e01840088115009e119c016402f80561ae40138085000202f403596890a3215fc0508435092259bc1d888a28023009c0158061022a52e4a058811002246a4c1a927304c6011200ac09f002a0ad4058802f00c21014a16816114b900be000806b056a02c401581672cf2044404780a1009e116c016d67f04e2011200ac09f01620ba40458015017e15f40b382b5005600b403584990982119c047804e805b162c03040158afa00ac000806b002a16240334015800201ac058802d00a21ad400a9679014100b6000806b0162468c4068811114246a4b3780a1092e28bc93b804e802f033412f4015892e116c25f4011803201c40138055297620448d4927d30c64a2a000c0010056126400885352a42005c038801911d25ffc059913f08ce1a5c1568015014602dc026808700ea1dac031807e802b00ac00b8071016645440a288e908ce005400c8001002200d4016800f011200bc02d40358152026481e802f8ed60072016c02b002e01c40599151028a23a422d801500320044133802d248200bc0488075013900be13387e3003a20a43b58807254a0172016c3d900d9005e00b802b2a4202c49bc8010802f00aca90802d016200bc000808b002e00442d7849900860164c1a845b0526626481a93bd097e5834158803500921a5c40a859523a22d2cb0587b700c9010e0159521005a02c401782670022126402191290a5e024a021c02b093216bc016845b097e0734000808b002e4ef401a805309d632d4a909835052602c40178267002214d49fc843f189a60f43068d6f2bbd00be0008068805b00b40b48010805b00b404a80010152009c008802b0b5e12640468811235249f408884d90fc64abc155806d001e032c297819b11de5f72016c095000201a48d1881124fa0ae4008802b0a6a027c08884d900860b94050829d00890006015802f005602f488682e909320044000807101e20054069853500a2027c06380c90039000601580bd221a16bc24c8011004e01bca2484c10d2e116c041800100a2027c03385950095007628f8076802300ac00e85b100be0044038852302ea155c24c963f090e07343e5865f005a15c2008c01d005601bc0348011012b00ac017d5210161004604b809500be007401580e111de00bc021801100b1025e04a82670842038483c8167011d0256015805f003a1deca4293bd0d6a10e4b11406f8d8201ba016c523093247fc94e84cd2899007601585af00be0b5c00e835706c21b6c0e6802d0e6a1e64a2487a903aa581200ec5af0932148c00e82d72cda004404a84f304460da43cc40958d9e035201cc77b0d6a16d414784c50902610421c80aa804701a465780a0803300ac00c80452b4e00e200cc20b004600ac06c80b5016601a4030809f02ba02549e380190089025604f80d7016200ac06c80b300c2042405a8069012e036c04a8045068a0abc50895f115f9025601580d9016a025410640db84aa096c1338045046217b402740d9813e03642a4806881b34534022834501ae02c4174825b055e149406b8245059e2bf206bd6990055024e1ec809281a760fc04c40d188d245140578499053218f400540cfab8a00aa009c2a30025033625d84bd188d000600085f08193000477b40c780024a52062c0011a19030e0008d088183000468740b7800237fa058c0011c0102b60008f428153000479740a780023c3a051c0011be502860008f44813f000479c409d80023bc204dc0011df902660008eee81270004779409180023bb2044c0011df1021e0008df480ff00046f8407b80023c4a039c0011e05) (ReplayFast.packedGroup 4 0x4d40058006801f011cbf0807a80170884c0f4007821a00ac234802114aa126400088e3006e00740018011109e049426084870ca2465409a80090bb21a5c2ae800b001e01c406780ef055a10bc0a48006801f0004045818080170084000802b2d2a01c448282ad035e03cc4f540098056238c427870b0bb2135401b8469039a1a5c001802109320004008800f014e030406180c5007a00742ce8125026a5a1c26f8079021a1c9410584c9015a005c142801301ea22fc462875b0ec21d9c62b88250ff2180407288710c59000e015802111de000c0058071000a0084015801d09320004b3f93bb04860104053803d01520c841bf4003801601c40158005003a008400188ef11c61354a7c8813225a51440334003800a008400580710c2a00ac24c800111c6090c00484d5000601ca005c0210002018400280cf055a00ac23680210932002c35f81cd0d2e00942d6857d015e00cc00c801d0002004452a9383228a034424384d50bb2264404082a1020a0c2c5e18183038220fc91596850a7e00f43b3801e8043004402f806b004200ac002884f0bb211a40288019272a01c402282a9013d0086015800511c6004455a9649024a135405084e7003a4c74468922f004200b403840218cc600ac00288e3015e5a54920830105fa027c022876b0f7d))) (q (ReplayFast.packedGroup 3 0x2c0588021000e11a424c84bf0b5a02bc03880bb001215f4a7c8813108604345e181c68017015c0024007800a073401080010056001c00580310cba006a005c00700561ad401088e3109e19f4b1284d5003201c4a7c8813225a019c2ce96e30135001e0158007004216b43cf800309320004008801d104e01c4030800b29f2204c8968843102249f447184d50b2e043409a951b0a7e03940e3820b0e4d002e01580210b5a1264413807111c6213c2ec84d5003a1b0434b80690572241423e8308801300ac0a281630029001e0158003000e02ec362400780420004001802b08d200244719687002204944279195001e) (q (ReplayFast.packedGroup 1 0x8424c80010006001c0048047000a11a4471884f2c8e12fc38580bb0afa16b43988073001a01ea004c00b016200ac00480210932001cb2340098056) (ReplayFast.packedGroup 0 0x2004402f40018056)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38245 : (runProg 6 (evenMask 217) (s38245,get4 s38245 0) p38245).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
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
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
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
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z4297 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4621 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 54] [58] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 54] [58] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6667 := (m.poolC false [45, 54] [58] 0 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6709 := (m.poolC false [54, 63] [24] 0 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h36 h38 h44 h55 h71 h74 h85 h94 h98 h102 h108 h119
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s38245 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3351,(R (R Z7488 u55 55) u119 119),(R u1 Z3 1)⟩,⟨(R u65 Z859 65),Z4930,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1617,(R Z5668 u36 36),Z1617,Z1617⟩,⟨Z2597,(R (R (R Z6746 u55 55) u71 71) u119 119),Z2597,Z2597⟩⟩,⟨⟨Z192,Z3577,Z7772,Z192⟩,⟨Z1028,Z5085,Z1028,Z1028⟩,⟨(R u101 Z1895 101),Z5844,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2784,Z6929,Z2784,Z2784⟩⟩,⟨⟨(R u91 Z557 91),Z3823,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1231,Z5316,Z1231,Z1231⟩,⟨(R u44 Z2230 44),(R Z6146 u71 71),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2975 121),(R Z7068 u71 71),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R (R Z723 u74 74) u94 94),(R Z4806 u8 8),(R (R Z723 u74 74) u94 94),(R (R Z723 u74 74) u94 94)⟩,⟨(R u27 Z1401 27),(R Z5465 u36 36),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2437,(R (R (R Z6527 u55 55) u94 94) u119 119),Z2437,Z2437⟩,⟨(R Z3206 u94 94),Z7338,(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3390,Z7538,(R u65 Z31 65)⟩,⟨Z913,Z4979,Z913,Z913⟩,⟨Z1649,Z5734,Z1649,Z1649⟩,⟨Z2656,Z6800,Z2656,Z2656⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z3642,Z7795,(R (R Z298 u69 69) u102 102)⟩,⟨(R u85 Z1077 85),Z5134,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R (R Z2032 u36 36) u38 38),(R (R Z5946 u55 55) u119 119),(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,⟨Z2874,Z6954,Z2874,Z2874⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z3874,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨Z1248,Z5349,Z1248,Z1248⟩,⟨(R u37 Z2291 37),Z6262,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3052,(R Z7092 u71 71),Z3052,Z3052⟩⟩,⟨⟨(R Z771 u71 71),(R Z4847 u8 8),(R Z771 u71 71),(R Z771 u71 71)⟩,⟨(R Z1469 u21 21),Z5503,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u44 Z2453 44),(R (R Z6621 u55 55) u119 119),(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3265,(R (R Z7375 u55 55) u119 119),Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3471,Z7654,(R u1 Z89 1)⟩,⟨(R u27 Z954 27),(R Z5017 u36 36),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),(R Z5765 u36 36),(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,⟨Z2692,Z6851,Z2692,Z2692⟩⟩,⟨⟨(R Z401 u71 71),Z3727,Z7834,(R Z401 u71 71)⟩,⟨Z1115,Z5174,Z1115,Z1115⟩,⟨(R Z2059 u102 102),Z6017,(R Z2059 u102 102),(R Z2059 u102 102)⟩,⟨Z2905,Z7004,Z2905,Z2905⟩⟩,⟨⟨(R Z669 u69 69),(R Z4735 u8 8),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u10 Z1319 10),(R Z5381 u36 36),(R u10 Z1319 10),(R u10 Z1319 10)⟩,⟨Z2356,Z6334,Z2356,Z2356⟩,⟨(R u57 Z3118 57),(R Z7141 u71 71),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z800,(R Z4869 u8 8),Z800,Z800⟩,⟨Z1512,Z5578,Z1512,Z1512⟩,⟨(R Z2486 u108 108),Z6686,(R Z2486 u108 108),(R Z2486 u108 108)⟩,⟨Z3282,Z7408,Z3282,Z3282⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3531,Z7682,(R Z165 u36 36)⟩,⟨Z1004,Z5052,Z1004,Z1004⟩,⟨Z1850,(R Z5786 u36 36),Z1850,Z1850⟩,⟨(R u101 (R u85 Z2746 85) 101),(R (R Z6881 u55 55) u119 119),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R u10 Z480 10),Z3776,(R u10 Z480 10),(R u10 Z480 10)⟩,⟨(R (R Z1170 u21 21) u55 55),Z5206,(R (R Z1170 u21 21) u55 55),(R (R Z1170 u21 21) u55 55)⟩,⟨Z2170,Z6082,Z2170,Z2170⟩,⟨(R u121 Z2938 121),Z7030,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z685,(R Z4773 u8 8),Z685,Z685⟩,⟨(R u91 Z1383 91),Z5415,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2389,(R (R Z6394 u55 55) u119 119),Z2389,Z2389⟩,⟨Z3170,(R (R (R Z7168 u55 55) u71 71) u119 119),Z3170,Z3170⟩⟩,⟨⟨Z818,Z4905,Z818,Z818⟩,⟨(R u27 Z1560 27),(R Z5614 u36 36),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2562 u34 34),Z6723,(R Z2562 u34 34),(R Z2562 u34 34)⟩,⟨Z3306,Z7462,Z3306,Z3306⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3357,Z7506,(R u1 Z7 1)⟩,⟨(R u85 (R u65 Z875 65) 85),Z4939,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1622,Z5690,Z1622,Z1622⟩,⟨Z2630,Z6771,Z2630,Z2630⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3591,Z7782,(R u37 (R u1 Z212 1) 37)⟩,⟨Z1032,Z5091,Z1032,Z1032⟩,⟨Z1958,Z5850,Z1958,Z1958⟩,⟨Z2794,Z6937,Z2794,Z2794⟩⟩,⟨⟨(R u10 Z576 10),Z3835,(R u10 Z576 10),(R u10 Z576 10)⟩,⟨Z1236,Z5324,Z1236,Z1236⟩,⟨(R u44 Z2239 44),(R Z6157 u71 71),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z2979 121),(R Z7074 u71 71),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z729,(R Z4815 u8 8),Z729,Z729⟩,⟨Z1420,(R Z5471 u36 36),Z1420,Z1420⟩,⟨(R u44 Z2441 44),Z6580,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨(R Z3210 u94 94),(R Z7347 u94 94),(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3417,Z7552,(R u10 (R u1 Z37 1) 10)⟩,⟨Z924,Z4986,Z924,Z924⟩,⟨(R Z1653 u94 94),Z5746,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2665,Z6820,Z2665,Z2665⟩⟩,⟨⟨(R Z324 u8 8),Z3651,Z7805,(R Z324 u8 8)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5146,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R (R Z2036 u8 8) u36 36),Z5972,(R (R Z2036 u8 8) u36 36),(R (R Z2036 u8 8) u36 36)⟩,⟨Z2878,Z6973,Z2878,Z2878⟩⟩,⟨⟨Z619,Z3881,Z619,Z619⟩,⟨Z1253,Z5361,Z1253,Z1253⟩,⟨(R u101 Z2311 101),Z6282,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u44 Z3072 44),(R Z7112 u71 71),(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨(R Z775 u71 71),(R Z4855 u8 8),(R Z775 u71 71),(R Z775 u71 71)⟩,⟨(R Z1496 u94 94),Z5509,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2464,Z6626,Z2464,Z2464⟩,⟨Z3270,Z7388,Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3486,(R (R Z7658 u55 55) u119 119),(R u1 Z101 1)⟩,⟨(R u91 Z971 91),Z5021,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1765,(R Z5772 u36 36),Z1765,Z1765⟩,⟨Z2696,Z6857,Z2696,Z2696⟩⟩,⟨⟨Z405,Z3743,(R (R Z7838 u55 55) u119 119),Z405⟩,⟨(R u85 Z1125 85),Z5179,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z2064,(R (R Z6022 u55 55) u119 119),Z2064,Z2064⟩,⟨(R Z2909 u119 119),Z7008,(R Z2909 u119 119),(R Z2909 u119 119)⟩⟩,⟨⟨Z673,(R (R Z4741 u8 8) u36 36),Z673,Z673⟩,⟨(R (R Z1354 u74 74) u94 94),Z5399,(R (R Z1354 u74 74) u94 94),(R (R Z1354 u74 74) u94 94)⟩,⟨Z2365,Z6346,Z2365,Z2365⟩,⟨(R u121 Z3137 121),(R Z7146 u71 71),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z804,(R Z4881 u8 8),Z804,Z804⟩,⟨Z1516,Z5591,Z1516,Z1516⟩,⟨(R u57 Z2503 57),(R (R Z6696 u55 55) u119 119),(R u57 Z2503 57),(R u57 Z2503 57)⟩,⟨Z3291,Z7428,Z3291,Z3291⟩⟩⟩,⟨⟨⟨Z176,Z3545,(R Z7699 u94 94),Z176⟩,⟨Z1009,Z5069,Z1009,Z1009⟩,⟨(R u98 Z1857 98),Z5792,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨Z2758,(R Z6893 u71 71),Z2758,Z2758⟩⟩,⟨⟨(R u10 Z484 10),Z3789,(R u10 Z484 10),(R u10 Z484 10)⟩,⟨Z1201,Z5231,Z1201,Z1201⟩,⟨(R u44 Z2179 44),(R (R Z6094 u55 55) u119 119),(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨(R u121 Z2942 121),(R (R Z7034 u55 55) u119 119),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u10 Z689 10),(R Z4785 u8 8),(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u91 Z1388 91),(R Z5433 u36 36),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2406,Z6460,Z2406,Z2406⟩,⟨Z3175,(R (R (R Z7172 u55 55) u71 71) u119 119),Z3175,Z3175⟩⟩,⟨⟨Z822,Z4910,Z822,Z822⟩,⟨(R u27 Z1571 27),Z5634,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u98 Z2577 98),Z6728,(R u98 Z2577 98),(R u98 Z2577 98)⟩,⟨Z3312,Z7467,Z3312,Z3312⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3375,(R Z7513 u94 94),(R u1 Z15 1)⟩,⟨Z894,Z4953,Z894,Z894⟩,⟨Z1628,Z5703,Z1628,Z1628⟩,⟨(R Z2645 u119 119),(R (R Z6777 u55 55) u119 119),(R Z2645 u119 119),(R Z2645 u119 119)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3603,Z7786,(R (R Z271 u8 8) u38 38)⟩,⟨Z1037,Z5104,Z1037,Z1037⟩,⟨(R u37 Z1969 37),Z5854,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R Z2803 u102 102),Z6942,(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨(R u44 (R u10 Z580 10) 44),Z3859,(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨Z1240,Z5333,Z1240,Z1240⟩,⟨(R u44 Z2246 44),(R (R (R Z6161 u55 55) u71 71) u119 119),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R (R Z7080 u55 55) u71 71) u119 119),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z738,(R Z4827 u8 8),Z738,Z738⟩,⟨(R u91 Z1424 91),Z5478,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2445,(R (R Z6593 u55 55) u119 119),Z2445,Z2445⟩,⟨Z3240,Z7365,Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3443,(R (R Z7559 u55 55) u119 119),(R u10 (R u1 Z43 1) 10)⟩,⟨Z931,(R Z4992 u36 36),Z931,Z931⟩,⟨Z1657,Z5750,Z1657,Z1657⟩,⟨Z2675,Z6826,Z2675,Z2675⟩⟩,⟨⟨Z393,Z3689,Z7809,Z393⟩,⟨Z1107,(R Z5153 u36 36),Z1107,Z1107⟩,⟨Z2044,(R Z5988 u94 94),Z2044,Z2044⟩,⟨Z2897,Z6979,Z2897,Z2897⟩⟩,⟨⟨Z643,Z4299,Z643,Z643⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5371,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u101 Z2320 101),Z6294,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R Z3099 u108 108),(R (R (R Z7116 u55 55) u71 71) u119 119),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z781,(R (R Z4859 u8 8) u36 36),Z781,Z781⟩,⟨Z1504,Z5519,Z1504,Z1504⟩,⟨Z2471,(R (R Z6666 u55 55) u119 119),Z2471,Z2471⟩,⟨Z3274,(R (R Z7393 u55 55) u119 119),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3493,(R (R Z7665 u55 55) u119 119),(R u65 Z129 65)⟩,⟨(R u91 Z980 91),Z5032,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1812 u97 97),(R Z5776 u36 36),(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨Z2700,Z6870,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z443 65),Z3749,(R (R Z7844 u55 55) u119 119),(R u65 Z443 65)⟩,⟨Z1133,Z5188,Z1133,Z1133⟩,⟨(R u121 Z2106 121),Z6038,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2929 57),(R (R Z7014 u55 55) u119 119),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u10 Z677 10),(R Z4753 u8 8),(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u27 Z1363 27),Z5403,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2374,Z6370,Z2374,Z2374⟩,⟨(R u121 Z3144 121),(R Z7159 u71 71),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z808,(R Z4893 u8 8),Z808,Z808⟩,⟨Z1521,Z5601,Z1521,Z1521⟩,⟨(R u121 Z2525 121),Z6706,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3295,(R (R Z7432 u55 55) u119 119),Z3295,Z3295⟩⟩⟩,⟨⟨⟨Z184,Z3563,(R Z7719 u94 94),Z184⟩,⟨Z1014,Z5075,Z1014,Z1014⟩,⟨(R u37 Z1878 37),Z5811,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2768,(R Z6898 u71 71),Z2768,Z2768⟩⟩,⟨⟨(R u27 Z531 27),Z3799,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1208,Z5264,Z1208,Z1208⟩,⟨(R Z2219 u108 108),(R Z6110 u71 71),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 Z2947 57),(R (R Z7057 u71 71) u94 94),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z701,(R Z4791 u8 8),Z701,Z701⟩,⟨(R u91 Z1392 91),Z5440,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2429,Z6484,Z2429,Z2429⟩,⟨Z3182,Z7308,Z3182,Z3182⟩⟩,⟨⟨Z826,Z4917,Z826,Z826⟩,⟨(R u91 Z1586 91),Z5647,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2582,(R Z6734 u71 71),Z2582,Z2582⟩,⟨Z3316,Z7478,Z3316,Z3316⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3382,Z7533,(R u65 Z21 65)⟩,⟨Z906,Z4960,Z906,Z906⟩,⟨Z1632,(R Z5714 u36 36),Z1632,Z1632⟩,⟨Z2649,(R (R Z6791 u55 55) u119 119),Z2649,Z2649⟩⟩,⟨⟨(R Z294 u69 69),Z3616,Z7791,(R Z294 u69 69)⟩,⟨Z1041,Z5122,Z1041,Z1041⟩,⟨(R u101 Z1986 101),Z5869,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2870,Z6947,Z2870,Z2870⟩⟩,⟨⟨Z608,Z3864,Z608,Z608⟩,⟨Z1244,Z5341,Z1244,Z1244⟩,⟨(R u37 Z2278 37),Z6234,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7086 u71 71),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z753,(R Z4834 u8 8),Z753,Z753⟩,⟨(R u91 Z1428 91),Z5492,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2449,Z6606,Z2449,Z2449⟩,⟨(R Z3259 u119 119),Z7369,(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3463,(R (R Z7566 u55 55) u119 119),(R u65 Z67 65)⟩,⟨Z935,Z5000,Z935,Z935⟩,⟨(R u98 Z1752 98),(R Z5760 u36 36),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2684,(R Z6835 u94 94),Z2684,Z2684⟩⟩,⟨⟨Z397,Z3694,Z7814,Z397⟩,⟨Z1111,Z5161,Z1111,Z1111⟩,⟨Z2055,Z6008,Z2055,Z2055⟩,⟨Z2901,(R Z6989 u94 94),Z2901,Z2901⟩⟩,⟨⟨Z654,Z4665,Z654,Z654⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5376 u36 36),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2351 u38 38),Z6320,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R Z3103 u108 108),(R (R (R (R Z7126 u55 55) u71 71) u94 94) u119 119),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z790,(R (R Z4864 u8 8) u36 36),Z790,Z790⟩,⟨Z1508,Z5537,Z1508,Z1508⟩,⟨Z2481,Z6678,Z2481,Z2481⟩,⟨Z3278,(R Z7400 u94 94),Z3278,Z3278⟩⟩⟩,⟨⟨⟨Z149,Z3509,(R (R Z7676 u55 55) u119 119),Z149⟩,⟨Z1000,Z5038,Z1000,Z1000⟩,⟨(R Z1817 u97 97),(R Z5782 u36 36),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u101 Z2732 101),Z6875,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u10 Z471 10),Z3754,(R (R Z7849 u55 55) u119 119),(R u10 Z471 10)⟩,⟨(R Z1147 u94 94),Z5192,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u44 (R u10 Z2130 10) 44),Z6056,(R u44 (R u10 Z2130 10) 44),(R u44 (R u10 Z2130 10) 44)⟩,⟨(R u121 Z2933 121),(R (R Z7025 u55 55) u119 119),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z681,(R Z4760 u8 8),Z681,Z681⟩,⟨(R u91 Z1379 91),Z5409,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2380 u102 102),Z6390,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3158,(R Z7163 u71 71),Z3158,Z3158⟩⟩,⟨⟨Z814,(R Z4900 u8 8),Z814,Z814⟩,⟨Z1553,Z5607,Z1553,Z1553⟩,⟨Z2541,Z6716,Z2541,Z2541⟩,⟨Z3301,(R (R (R Z7442 u55 55) u94 94) u119 119),Z3301,Z3301⟩⟩⟩,⟨⟨⟨Z188,Z3570,(R (R (R Z7730 u55 55) u94 94) u119 119),Z188⟩,⟨Z1021,Z5080,Z1021,Z1021⟩,⟨(R u37 Z1882 37),Z5824,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R Z2778 u38 38),(R Z6921 u94 94),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u91 Z548 91),Z3813,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1224 u8 8),Z5293,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u44 Z2224 44),(R Z6122 u71 71),(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u57 Z2954 57),(R Z7064 u71 71),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z719 u74 74),(R Z4795 u8 8),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u27 Z1396 27),Z5452,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2433,(R (R Z6488 u55 55) u119 119),Z2433,Z2433⟩,⟨Z3196,(R (R Z7318 u55 55) u119 119),Z3196,Z3196⟩⟩,⟨⟨Z830,Z4924,Z830,Z830⟩,⟨(R u91 Z1596 91),Z5659,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u98 Z2586 98),(R Z6742 u71 71),(R u98 Z2586 98),(R u98 Z2586 98)⟩,⟨Z3326,Z7482,Z3326,Z3326⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3352,(R Z7501 u94 94),(R u1 Z4 1)⟩,⟨(R u85 (R u65 Z862 65) 85),Z4933,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1618,(R Z5671 u36 36),Z1618,Z1618⟩,⟨Z2604,Z6765,Z2604,Z2604⟩⟩,⟨⟨Z193,Z3579,Z7773,Z193⟩,⟨Z1029,Z5086,Z1029,Z1029⟩,⟨(R u101 Z1896 101),Z5847,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2786,(R (R Z6930 u55 55) u119 119),Z2786,Z2786⟩⟩,⟨⟨(R u91 Z558 91),Z3826,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1233,Z5320,Z1233,Z1233⟩,⟨(R u44 Z2233 44),(R Z6150 u71 71),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2976 121),(R Z7070 u71 71),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z724,(R Z4809 u8 8),Z724,Z724⟩,⟨(R u27 Z1402 27),(R Z5466 u36 36),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2438,(R (R (R Z6528 u55 55) u94 94) u119 119),Z2438,Z2438⟩,⟨(R Z3207 u94 94),Z7339,(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3412,Z7540,(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z916,Z4980,Z916,Z916⟩,⟨Z1650,Z5735,Z1650,Z1650⟩,⟨Z2658,Z6801,Z2658,Z2658⟩⟩,⟨⟨Z320,Z3644,(R (R Z7796 u55 55) u119 119),Z320⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5135,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z5954,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨Z2875,Z6956,Z2875,Z2875⟩⟩,⟨⟨(R Z616 u108 108),Z3875,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1249,Z5350,Z1249,Z1249⟩,⟨(R u101 Z2304 101),Z6270,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u44 Z3066 44),(R (R (R Z7093 u55 55) u71 71) u119 119),(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R Z772 u71 71),(R (R Z4849 u8 8) u36 36),(R Z772 u71 71),(R Z772 u71 71)⟩,⟨Z1470,Z5504,Z1470,Z1470⟩,⟨(R u44 Z2454 44),(R (R Z6622 u55 55) u119 119),(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3266,Z7384,Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3472,Z7655,(R u1 Z92 1)⟩,⟨(R u91 Z964 91),(R Z5018 u36 36),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),(R Z5767 u36 36),(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,⟨Z2693,Z6852,Z2693,Z2693⟩⟩,⟨⟨(R Z402 u71 71),Z3729,(R (R Z7835 u55 55) u119 119),(R Z402 u71 71)⟩,⟨(R Z1117 u21 21),Z5175,(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨(R Z2060 u102 102),Z6018,(R Z2060 u102 102),(R Z2060 u102 102)⟩,⟨(R Z2906 u119 119),Z7005,(R Z2906 u119 119),(R Z2906 u119 119)⟩⟩,⟨⟨(R Z670 u69 69),(R Z4736 u8 8),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u10 Z1321 10),Z5386,(R u10 Z1321 10),(R u10 Z1321 10)⟩,⟨Z2358,(R (R Z6341 u55 55) u119 119),Z2358,Z2358⟩,⟨(R u57 Z3123 57),(R Z7142 u71 71),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨(R Z801 u8 8),(R Z4872 u8 8),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1513,Z5579,Z1513,Z1513⟩,⟨(R Z2487 u108 108),Z6690,(R Z2487 u108 108),(R Z2487 u108 108)⟩,⟨Z3283,(R (R Z7409 u55 55) u119 119),Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3536,(R (R Z7683 u55 55) u119 119),(R (R Z167 u8 8) u36 36)⟩,⟨Z1005,Z5060,Z1005,Z1005⟩,⟨Z1851,(R Z5787 u36 36),Z1851,Z1851⟩,⟨Z2753,Z6882,Z2753,Z2753⟩⟩,⟨⟨(R u10 Z481 10),Z3783,(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R u85 Z1175 85),Z5209,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u44 Z2171 44),Z6086,(R u44 Z2171 44),(R u44 Z2171 44)⟩,⟨(R u121 Z2939 121),Z7031,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z686,(R (R Z4774 u8 8) u36 36),Z686,Z686⟩,⟨(R u91 Z1384 91),Z5417,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2392,(R (R Z6396 u55 55) u119 119),Z2392,Z2392⟩,⟨Z3172,(R Z7169 u71 71),Z3172,Z3172⟩⟩,⟨⟨Z819,Z4906,Z819,Z819⟩,⟨(R u27 Z1565 27),(R Z5616 u36 36),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2563,Z6725,Z2563,Z2563⟩,⟨Z3308,Z7463,Z3308,Z3308⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3359,Z7507,(R u1 Z9 1)⟩,⟨Z883,(R Z4942 u36 36),Z883,Z883⟩,⟨Z1623,Z5691,Z1623,Z1623⟩,⟨(R Z2641 u119 119),Z6774,(R Z2641 u119 119),(R Z2641 u119 119)⟩⟩,⟨⟨Z247,Z3595,Z7783,Z247⟩,⟨Z1034,(R Z5092 u36 36),Z1034,Z1034⟩,⟨(R u37 Z1959 37),Z5851,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2797,Z6938,Z2797,Z2797⟩⟩,⟨⟨(R u10 Z577 10),Z3841,(R u10 Z577 10),(R u10 Z577 10)⟩,⟨Z1237,Z5326,Z1237,Z1237⟩,⟨(R u44 Z2242 44),(R Z6158 u71 71),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z2980 121),(R Z7077 u71 71),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z732,(R Z4819 u8 8),Z732,Z732⟩,⟨(R u91 Z1421 91),(R Z5472 u36 36),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u44 Z2442 44),Z6582,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3211,(R Z7349 u94 94),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3418,Z7554,(R u1 Z38 1)⟩,⟨Z925,Z4987,Z925,Z925⟩,⟨(R Z1654 u94 94),Z5747,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R Z2670 u36 36),Z6821,(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨Z390,Z3661,(R (R Z7806 u55 55) u119 119),Z390⟩,⟨(R u85 (R Z1094 u69 69) 85),(R Z5149 u36 36),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),Z5974,(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,⟨Z2879,Z6974,Z2879,Z2879⟩⟩,⟨⟨Z621,Z3883,Z621,Z621⟩,⟨Z1254,Z5366,Z1254,Z1254⟩,⟨(R u101 Z2313 101),(R (R Z6285 u55 55) u119 119),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3074,(R Z7113 u71 71),Z3074,Z3074⟩⟩,⟨⟨Z777,(R Z4856 u8 8),Z777,Z777⟩,⟨Z1501,Z5510,Z1501,Z1501⟩,⟨Z2465,Z6654,Z2465,Z2465⟩,⟨Z3271,Z7389,Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3488,Z7661,(R u65 Z116 65)⟩,⟨(R u91 Z973 91),Z5022,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z1786 u36 36),(R Z5773 u36 36),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2697,Z6859,Z2697,Z2697⟩⟩,⟨⟨Z406,Z3745,(R (R Z7840 u55 55) u119 119),Z406⟩,⟨(R u85 Z1127 85),Z5180,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z2086,(R (R Z6023 u55 55) u119 119),Z2086,Z2086⟩,⟨(R Z2910 u119 119),Z7010,(R Z2910 u119 119),(R Z2910 u119 119)⟩⟩,⟨⟨Z674,(R Z4744 u8 8),Z674,Z674⟩,⟨(R (R Z1356 u74 74) u94 94),Z5400,(R (R Z1356 u74 74) u94 94),(R (R Z1356 u74 74) u94 94)⟩,⟨Z2367,Z6354,Z2367,Z2367⟩,⟨(R u121 Z3138 121),(R Z7148 u71 71),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z805,(R Z4885 u8 8),Z805,Z805⟩,⟨Z1517,Z5594,Z1517,Z1517⟩,⟨(R u121 Z2516 121),(R (R Z6701 u55 55) u119 119),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3292,Z7429,Z3292,Z3292⟩⟩⟩,⟨⟨⟨Z177,Z3546,(R Z7701 u94 94),Z177⟩,⟨Z1011,Z5070,Z1011,Z1011⟩,⟨(R u98 Z1860 98),Z5793,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨Z2762,(R Z6895 u71 71),Z2762,Z2762⟩⟩,⟨⟨(R u10 Z485 10),Z3792,(R u10 Z485 10),(R u10 Z485 10)⟩,⟨Z1202,Z5242,Z1202,Z1202⟩,⟨Z2207,(R (R Z6095 u55 55) u119 119),Z2207,Z2207⟩,⟨(R u121 Z2943 121),(R (R Z7036 u55 55) u119 119),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u10 Z690 10),(R Z4786 u8 8),(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R u91 Z1389 91),Z5435,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2414,Z6462,Z2414,Z2414⟩,⟨Z3178,(R Z7296 u94 94),Z3178,Z3178⟩⟩,⟨⟨Z823,(R Z4911 u36 36),Z823,Z823⟩,⟨(R u91 Z1580 91),Z5635,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u98 Z2579 98),(R (R Z6729 u55 55) u119 119),(R u98 Z2579 98),(R u98 Z2579 98)⟩,⟨Z3313,Z7474,Z3313,Z3313⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3376,(R Z7519 u94 94),(R u1 Z16 1)⟩,⟨Z898,Z4955,Z898,Z898⟩,⟨Z1629,(R Z5709 u36 36),Z1629,Z1629⟩,⟨(R Z2646 u119 119),Z6785,(R Z2646 u119 119),(R Z2646 u119 119)⟩⟩,⟨⟨(R Z272 u38 38),Z3613,Z7787,(R Z272 u38 38)⟩,⟨Z1038,Z5108,Z1038,Z1038⟩,⟨(R u37 Z1971 37),Z5857,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R Z2804 u102 102),Z6943,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R u44 (R u10 Z581 10) 44),Z3860,(R u44 (R u10 Z581 10) 44),(R u44 (R u10 Z581 10) 44)⟩,⟨Z1241,Z5337,Z1241,Z1241⟩,⟨(R u44 (R Z2248 u36 36) 44),(R (R (R Z6162 u55 55) u71 71) u119 119),(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7081 u71 71),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z739,(R (R Z4828 u8 8) u36 36),Z739,Z739⟩,⟨(R u91 Z1425 91),Z5484,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u44 Z2446 44),(R (R Z6594 u55 55) u119 119),(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3247,Z7366,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3445,Z7560,(R u65 Z62 65)⟩,⟨Z932,Z4995,Z932,Z932⟩,⟨(R Z1658 u94 94),Z5751,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2677,(R (R Z6827 u55 55) u119 119),Z2677,Z2677⟩⟩,⟨⟨Z394,Z3690,(R (R Z7810 u55 55) u119 119),Z394⟩,⟨Z1108,(R Z5154 u36 36),Z1108,Z1108⟩,⟨Z2045,Z5994,Z2045,Z2045⟩,⟨Z2898,(R (R Z6980 u55 55) u119 119),Z2898,Z2898⟩⟩,⟨⟨Z647,Z4621,Z647,Z647⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5372,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u101 Z2322 101),Z6304,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3100,(R (R Z7119 u71 71) u94 94),Z3100,Z3100⟩⟩,⟨⟨Z784,(R (R Z4860 u8 8) u36 36),Z784,Z784⟩,⟨Z1505,Z5521,Z1505,Z1505⟩,⟨Z2475,(R (R Z6667 u55 55) u119 119),Z2475,Z2475⟩,⟨Z3275,(R (R Z7395 u55 55) u119 119),Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3495,Z7673,(R u65 Z130 65)⟩,⟨(R u91 Z982 91),Z5033,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R Z1813 u97 97),(R Z5778 u36 36),(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u37 Z2706 37),Z6871,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R u65 Z450 65),Z3750,Z7845,(R u65 Z450 65)⟩,⟨Z1134,Z5189,Z1134,Z1134⟩,⟨(R Z2112 u97 97),Z6046,(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨(R u121 Z2930 121),Z7015,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u10 Z678 10),(R Z4754 u8 8),(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u27 Z1364 27),Z5404,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R Z2376 u102 102),Z6382,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨(R u121 Z3149 121),(R Z7160 u71 71),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z810,(R Z4897 u8 8),Z810,Z810⟩,⟨Z1524,Z5604,Z1524,Z1524⟩,⟨(R u121 Z2529 121),(R (R Z6709 u55 55) u119 119),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3296,(R Z7438 u94 94),Z3296,Z3296⟩⟩⟩,⟨⟨⟨Z185,Z3564,(R (R (R Z7721 u55 55) u94 94) u119 119),Z185⟩,⟨Z1015,Z5076,Z1015,Z1015⟩,⟨(R u37 Z1879 37),Z5817,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2774 u38 38),(R (R (R Z6899 u55 55) u71 71) u119 119),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u91 Z541 91),Z3805,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1210,(R Z5269 u36 36),Z1210,Z1210⟩,⟨(R Z2220 u108 108),(R Z6112 u71 71),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u57 Z2948 57),(R Z7059 u71 71),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z706,(R Z4792 u8 8),Z706,Z706⟩,⟨(R u91 Z1393 91),Z5441,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2430,(R (R Z6485 u55 55) u119 119),Z2430,Z2430⟩,⟨Z3184,Z7312,Z3184,Z3184⟩⟩,⟨⟨Z827,Z4918,Z827,Z827⟩,⟨(R u91 Z1590 91),Z5648,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u98 Z2583 98),(R Z6736 u71 71),(R u98 Z2583 98),(R u98 Z2583 98)⟩,⟨Z3317,Z7479,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3384,Z7534,(R u65 Z22 65)⟩,⟨Z907,Z4962,Z907,Z907⟩,⟨Z1640,(R Z5716 u36 36),Z1640,Z1640⟩,⟨Z2651,(R Z6795 u94 94),Z2651,Z2651⟩⟩,⟨⟨(R (R Z295 u69 69) u102 102),Z3617,(R (R Z7792 u55 55) u119 119),(R (R Z295 u69 69) u102 102)⟩,⟨(R u85 Z1070 85),Z5123,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u101 Z1995 101),Z5870,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2871,(R Z6948 u94 94),Z2871,Z2871⟩⟩,⟨⟨(R Z612 u74 74),Z3866,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1245,Z5345,Z1245,Z1245⟩,⟨(R u37 Z2281 37),Z6238,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7087 u71 71),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z754,(R Z4836 u8 8),Z754,Z754⟩,⟨(R u91 Z1429 91),Z5493,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2450,Z6610,Z2450,Z2450⟩,⟨(R Z3262 u119 119),Z7371,(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3465,(R Z7640 u94 94),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u27 Z941 27),Z5008,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u98 Z1754 98),(R Z5761 u36 36),(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨Z2685,(R (R (R Z6837 u55 55) u94 94) u119 119),Z2685,Z2685⟩⟩,⟨⟨Z398,Z3696,(R (R Z7815 u55 55) u119 119),Z398⟩,⟨Z1112,Z5165,Z1112,Z1112⟩,⟨Z2056,Z6010,Z2056,Z2056⟩,⟨Z2902,(R (R (R Z6990 u55 55) u94 94) u119 119),Z2902,Z2902⟩⟩,⟨⟨(R Z665 u69 69),Z4667,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5377 u36 36),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2353 u38 38),Z6326,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3105,(R Z7137 u71 71),Z3105,Z3105⟩⟩,⟨⟨Z793,(R (R Z4865 u8 8) u36 36),Z793,Z793⟩,⟨Z1509,Z5540,Z1509,Z1509⟩,⟨(R Z2482 u108 108),(R (R Z6681 u55 55) u119 119),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3279,Z7403,Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3510,Z7678,(R Z162 u8 8)⟩,⟨Z1001,Z5039,Z1001,Z1001⟩,⟨(R u98 Z1845 98),(R Z5783 u36 36),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u101 Z2734 101),(R (R Z6876 u55 55) u119 119),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u10 Z472 10),Z3756,(R (R Z7851 u55 55) u119 119),(R u10 Z472 10)⟩,⟨Z1148,Z5194,Z1148,Z1148⟩,⟨(R u98 Z2148 98),(R Z6058 u94 94),(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨(R u121 Z2934 121),Z7027,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u10 Z682 10),(R Z4761 u8 8),(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R u91 Z1380 91),Z5412,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2381 u102 102),Z6391,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3161,(R Z7164 u71 71),Z3161,Z3161⟩⟩,⟨⟨Z815,(R Z4901 u8 8),Z815,Z815⟩,⟨(R u27 Z1554 27),(R Z5609 u36 36),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2545,Z6717,Z2545,Z2545⟩,⟨Z3302,Z7453,Z3302,Z3302⟩⟩⟩,⟨⟨⟨Z189,Z3572,(R (R (R Z7732 u55 55) u94 94) u119 119),Z189⟩,⟨Z1022,Z5081,Z1022,Z1022⟩,⟨(R u37 Z1883 37),Z5832,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R Z2779 u38 38),Z6926,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u91 Z550 91),Z3814,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1225 u8 8),Z5295,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u44 Z2226 44),(R (R Z6126 u71 71) u94 94),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u57 Z2955 57),(R Z7065 u71 71),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R Z720 u74 74) u94 94),(R Z4796 u8 8),(R (R Z720 u74 74) u94 94),(R (R Z720 u74 74) u94 94)⟩,⟨(R u27 Z1398 27),Z5457,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2434,(R Z6522 u94 94),Z2434,Z2434⟩,⟨Z3198,Z7334,Z3198,Z3198⟩⟩,⟨⟨(R u1 Z833 1),Z4925,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u91 Z1597 91),Z5660,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u98 Z2587 98),(R Z6743 u71 71),(R u98 Z2587 98),(R u98 Z2587 98)⟩,⟨Z3327,Z7483,Z3327,Z3327⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3353,Z7503,(R u1 Z5 1)⟩,⟨(R u65 Z866 65),Z4934,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1620,Z5688,Z1620,Z1620⟩,⟨(R Z2616 u55 55),Z6767,(R Z2616 u55 55),(R Z2616 u55 55)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3582,(R (R Z7774 u55 55) u119 119),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1030,Z5088,Z1030,Z1030⟩,⟨(R u101 Z1901 101),Z5848,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2790,Z6934,Z2790,Z2790⟩⟩,⟨⟨Z565,Z3830,Z565,Z565⟩,⟨Z1234,Z5321,Z1234,Z1234⟩,⟨(R u44 Z2235 44),(R Z6154 u71 71),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z2977 121),(R (R Z7071 u71 71) u94 94),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z726,(R Z4810 u8 8),Z726,Z726⟩,⟨(R u27 Z1403 27),(R Z5469 u36 36),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2439,Z6570,Z2439,Z2439⟩,⟨(R Z3208 u94 94),(R (R Z7341 u55 55) u119 119),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩⟩,⟨⟨⟨Z35,Z3413,Z7543,Z35⟩,⟨Z920,(R Z4981 u36 36),Z920,Z920⟩,⟨Z1651,Z5736,Z1651,Z1651⟩,⟨Z2660,Z6803,Z2660,Z2660⟩⟩,⟨⟨(R Z322 u8 8),Z3645,Z7803,(R Z322 u8 8)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z5141,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),(R Z5958 u71 71),(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,⟨Z2876,(R (R Z6957 u55 55) u119 119),Z2876,Z2876⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z3879,(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨Z1250,Z5352,Z1250,Z1250⟩,⟨(R u101 Z2307 101),Z6274,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u44 Z3069 44),(R Z7109 u71 71),(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z773,(R Z4851 u8 8),Z773,Z773⟩,⟨(R u85 Z1487 85),Z5505,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2455,(R (R Z6623 u55 55) u119 119),Z2455,Z2455⟩,⟨Z3268,Z7385,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3475,Z7656,(R u1 Z99 1)⟩,⟨(R u91 Z967 91),(R Z5019 u36 36),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u98 (R Z1762 u97 97) 98),(R Z5770 u36 36),(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨Z2694,(R (R Z6854 u55 55) u119 119),Z2694,Z2694⟩⟩,⟨⟨(R Z403 u71 71),Z3730,Z7836,(R Z403 u71 71)⟩,⟨(R u85 Z1122 85),Z5176,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R Z2061 u102 102),Z6019,(R Z2061 u102 102),(R Z2061 u102 102)⟩,⟨(R Z2907 u119 119),Z7006,(R Z2907 u119 119),(R Z2907 u119 119)⟩⟩,⟨⟨Z671,(R Z4738 u8 8),Z671,Z671⟩,⟨(R u10 Z1324 10),Z5393,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨Z2359,(R (R Z6342 u55 55) u119 119),Z2359,Z2359⟩,⟨(R u121 Z3132 121),(R (R (R Z7143 u55 55) u71 71) u119 119),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R Z802 u8 8),(R Z4874 u8 8),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1514,Z5584,Z1514,Z1514⟩,⟨(R u57 Z2490 57),(R (R Z6693 u55 55) u119 119),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3284,Z7410,Z3284,Z3284⟩⟩⟩,⟨⟨⟨Z172,Z3539,(R (R Z7685 u55 55) u119 119),Z172⟩,⟨Z1007,(R Z5063 u36 36),Z1007,Z1007⟩,⟨Z1854,(R Z5788 u36 36),Z1854,Z1854⟩,⟨Z2754,(R (R Z6883 u55 55) u119 119),Z2754,Z2754⟩⟩,⟨⟨(R u10 Z482 10),Z3786,(R u10 Z482 10),(R u10 Z482 10)⟩,⟨(R u85 Z1176 85),Z5218,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u44 Z2172 44),Z6090,(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨(R u121 Z2940 121),(R (R Z7032 u55 55) u119 119),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z687,(R Z4777 u8 8),Z687,Z687⟩,⟨(R u91 Z1385 91),Z5431,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2401,(R Z6450 u94 94),Z2401,Z2401⟩,⟨Z3173,(R (R (R Z7170 u55 55) u71 71) u119 119),Z3173,Z3173⟩⟩,⟨⟨Z820,Z4908,Z820,Z820⟩,⟨(R u27 Z1566 27),Z5628,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u98 Z2570 98),Z6726,(R u98 Z2570 98),(R u98 Z2570 98)⟩,⟨Z3310,Z7464,Z3310,Z3310⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3372,Z7509,(R u1 Z10 1)⟩,⟨Z890,Z4945,Z890,Z890⟩,⟨Z1626,Z5699,Z1626,Z1626⟩,⟨(R Z2642 u119 119),Z6775,(R Z2642 u119 119),(R Z2642 u119 119)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3599,Z7784,(R (R Z269 u8 8) u38 38)⟩,⟨Z1035,Z5098,Z1035,Z1035⟩,⟨(R u37 Z1960 37),Z5852,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R Z2800 u102 102),Z6940,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u44 (R u10 Z578 10) 44),Z3854,(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,⟨Z1238,Z5327,Z1238,Z1238⟩,⟨(R u44 (R Z2244 u36 36) 44),(R Z6159 u71 71),(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,⟨(R u121 Z2981 121),(R Z7078 u71 71),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z733,(R Z4822 u8 8),Z733,Z733⟩,⟨(R u91 Z1422 91),Z5474,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2443,Z6586,Z2443,Z2443⟩,⟨(R Z3233 u55 55),(R (R (R Z7351 u55 55) u94 94) u119 119),(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3420,(R (R Z7555 u55 55) u119 119),(R u10 (R u1 Z40 1) 10)⟩,⟨Z927,Z4989,Z927,Z927⟩,⟨(R Z1655 u94 94),Z5748,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R Z2673 u36 36),Z6823,(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨Z391,Z3663,Z7807,Z391⟩,⟨Z1095,(R Z5150 u36 36),Z1095,Z1095⟩,⟨Z2042,Z5982,Z2042,Z2042⟩,⟨(R Z2881 u55 55),Z6977,(R Z2881 u55 55),(R Z2881 u55 55)⟩⟩,⟨⟨Z639,Z3890,Z639,Z639⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5369,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z2316 101),(R (R Z6286 u55 55) u119 119),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3089,(R Z7114 u71 71),Z3089,Z3089⟩⟩,⟨⟨Z778,(R Z4857 u8 8),Z778,Z778⟩,⟨Z1502,Z5516,Z1502,Z1502⟩,⟨Z2469,Z6658,Z2469,Z2469⟩,⟨Z3272,(R (R Z7390 u55 55) u119 119),Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3489,Z7663,(R u65 Z117 65)⟩,⟨(R u91 Z977 91),Z5026,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z1787 u36 36),(R Z5774 u36 36),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2698,(R (R Z6861 u55 55) u119 119),Z2698,Z2698⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z3746,(R (R Z7842 u55 55) u119 119),(R u10 (R u1 Z411 1) 10)⟩,⟨(R u85 Z1128 85),Z5185,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u121 Z2093 121),(R (R Z6024 u55 55) u119 119),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2911,Z7012,Z2911,Z2911⟩⟩,⟨⟨Z675,(R Z4747 u8 8),Z675,Z675⟩,⟨(R Z1357 u74 74),Z5401,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2368,(R Z6358 u94 94),Z2368,Z2368⟩,⟨(R u121 Z3142 121),(R (R (R Z7150 u55 55) u71 71) u119 119),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z806,(R Z4886 u8 8),Z806,Z806⟩,⟨Z1518,Z5595,Z1518,Z1518⟩,⟨(R u121 Z2519 121),(R (R Z6702 u55 55) u119 119),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3293,Z7430,Z3293,Z3293⟩⟩⟩,⟨⟨⟨Z178,Z3547,(R (R (R Z7703 u55 55) u94 94) u119 119),Z178⟩,⟨Z1012,Z5073,Z1012,Z1012⟩,⟨Z1863,Z5798,Z1863,Z1863⟩,⟨Z2764,(R Z6896 u71 71),Z2764,Z2764⟩⟩,⟨⟨(R u27 Z518 27),Z3794,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1203,Z5244,Z1203,Z1203⟩,⟨Z2214,(R (R Z6096 u55 55) u119 119),Z2214,Z2214⟩,⟨(R u121 Z2944 121),(R Z7054 u71 71),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z691,(R Z4788 u8 8),Z691,Z691⟩,⟨(R u91 Z1390 91),Z5436,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2415,Z6464,Z2415,Z2415⟩,⟨Z3180,Z7301,Z3180,Z3180⟩⟩,⟨⟨Z824,Z4913,Z824,Z824⟩,⟨(R u91 Z1584 91),Z5636,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2580,Z6730,Z2580,Z2580⟩,⟨Z3314,Z7476,Z3314,Z3314⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3378,(R (R (R Z7520 u55 55) u94 94) u119 119),(R u1 Z18 1)⟩,⟨Z904,Z4957,Z904,Z904⟩,⟨Z1630,(R Z5710 u36 36),Z1630,Z1630⟩,⟨Z2647,Z6788,Z2647,Z2647⟩⟩,⟨⟨Z284,Z3614,Z7788,Z284⟩,⟨Z1039,Z5111,Z1039,Z1039⟩,⟨(R u37 Z1973 37),Z5858,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R Z2805 u102 102),(R (R Z6944 u55 55) u119 119),(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R u44 Z583 44),Z3861,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1242,Z5338,Z1242,Z1242⟩,⟨(R u44 (R Z2249 u36 36) 44),(R (R (R Z6164 u55 55) u71 71) u119 119),(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7083 u71 71),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z747,(R Z4830 u8 8),Z747,Z747⟩,⟨(R u91 Z1426 91),Z5490,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u44 Z2447 44),(R (R Z6596 u55 55) u119 119),(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3253,Z7367,Z3253,Z3253⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3446,(R (R Z7562 u55 55) u119 119),(R u65 Z64 65)⟩,⟨Z933,Z4997,Z933,Z933⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5752,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2679,(R Z6830 u94 94),Z2679,Z2679⟩⟩,⟨⟨Z395,Z3691,Z7811,Z395⟩,⟨Z1109,(R Z5156 u36 36),Z1109,Z1109⟩,⟨Z2046,Z5998,Z2046,Z2046⟩,⟨Z2899,(R Z6983 u94 94),Z2899,Z2899⟩⟩,⟨⟨Z648,Z4657,Z648,Z648⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5374 u36 36),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2329,(R Z6308 u94 94),Z2329,Z2329⟩,⟨(R Z3101 u108 108),(R (R Z7122 u71 71) u94 94),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z787,(R (R Z4861 u8 8) u36 36),Z787,Z787⟩,⟨Z1506,Z5529,Z1506,Z1506⟩,⟨Z2476,(R (R Z6668 u55 55) u119 119),Z2476,Z2476⟩,⟨Z3276,(R (R Z7397 u55 55) u119 119),Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3496,Z7674,(R Z139 u71 71)⟩,⟨Z989,Z5036,Z989,Z989⟩,⟨(R Z1814 u97 97),(R Z5779 u36 36),(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u37 Z2708 37),(R (R Z6872 u55 55) u119 119),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R Z455 u74 74),Z3752,(R (R Z7846 u55 55) u119 119),(R Z455 u74 74)⟩,⟨Z1137,Z5190,Z1137,Z1137⟩,⟨Z2117,Z6053,Z2117,Z2117⟩,⟨(R u121 Z2931 121),Z7022,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z679,(R Z4757 u8 8),Z679,Z679⟩,⟨(R u27 Z1377 27),Z5405,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2377 u102 102),Z6386,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨(R u121 Z3150 121),(R (R (R Z7161 u55 55) u71 71) u119 119),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z811,(R Z4898 u8 8),Z811,Z811⟩,⟨Z1525,Z5605,Z1525,Z1525⟩,⟨(R u121 Z2532 121),(R (R Z6710 u55 55) u119 119),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3297,(R Z7439 u94 94),Z3297,Z3297⟩⟩⟩,⟨⟨⟨Z186,Z3566,(R (R (R Z7725 u55 55) u94 94) u119 119),Z186⟩,⟨Z1018,Z5077,Z1018,Z1018⟩,⟨(R u37 Z1880 37),Z5819,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2776 u38 38),(R Z6900 u71 71),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u91 Z544 91),Z3809,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1212,(R Z5276 u36 36),Z1212,Z1212⟩,⟨(R Z2221 u108 108),(R Z6114 u71 71),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u57 Z2950 57),(R Z7060 u71 71),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z712,(R Z4793 u8 8),Z712,Z712⟩,⟨Z1394,Z5443,Z1394,Z1394⟩,⟨Z2431,(R (R Z6486 u55 55) u119 119),Z2431,Z2431⟩,⟨Z3187,Z7314,Z3187,Z3187⟩⟩,⟨⟨Z828,Z4919,Z828,Z828⟩,⟨(R u91 Z1591 91),Z5650,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u98 Z2584 98),(R (R Z6737 u71 71) u94 94),(R u98 Z2584 98),(R u98 Z2584 98)⟩,⟨Z3319,Z7480,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3385,Z7536,(R u65 Z25 65)⟩,⟨Z908,Z4963,Z908,Z908⟩,⟨Z1641,Z5728,Z1641,Z1641⟩,⟨Z2652,Z6797,Z2652,Z2652⟩⟩,⟨⟨(R (R Z296 u69 69) u102 102),Z3619,Z7793,(R (R Z296 u69 69) u102 102)⟩,⟨(R u85 Z1072 85),Z5124,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R (R Z2009 u71 71) u119 119),Z5871,(R (R Z2009 u71 71) u119 119),(R (R Z2009 u71 71) u119 119)⟩,⟨Z2872,Z6950,Z2872,Z2872⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z3868,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨Z1246,Z5347,Z1246,Z1246⟩,⟨(R u37 Z2284 37),(R Z6250 u94 94),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7089 u71 71),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z757,(R Z4838 u8 8),Z757,Z757⟩,⟨(R u91 Z1430 91),Z5494,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2451,Z6614,Z2451,Z2451⟩,⟨(R Z3263 u119 119),Z7372,(R Z3263 u119 119),(R Z3263 u119 119)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3469,(R (R (R Z7641 u55 55) u94 94) u119 119),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u27 Z945 27),(R Z5013 u36 36),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u98 Z1758 98),(R Z5763 u36 36),(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨Z2686,Z6848,Z2686,Z2686⟩⟩,⟨⟨Z399,Z3701,(R (R Z7817 u55 55) u119 119),Z399⟩,⟨Z1113,Z5168,Z1113,Z1113⟩,⟨Z2057,Z6014,Z2057,Z2057⟩,⟨Z2903,Z7001,Z2903,Z2903⟩⟩,⟨⟨(R Z666 u69 69),(R Z4733 u8 8),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1307,(R Z5378 u36 36),Z1307,Z1307⟩,⟨(R Z2354 u38 38),Z6330,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u57 Z3110 57),(R Z7139 u71 71),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R Z798 u8 8),(R (R Z4866 u8 8) u36 36),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1510,(R Z5550 u36 36),Z1510,Z1510⟩,⟨(R Z2483 u108 108),(R (R Z6682 u55 55) u119 119),(R Z2483 u108 108),(R Z2483 u108 108)⟩,⟨Z3280,Z7405,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3512,Z7679,(R (R Z163 u8 8) u36 36)⟩,⟨Z1002,Z5049,Z1002,Z1002⟩,⟨(R u98 Z1847 98),(R Z5784 u36 36),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u101 (R u85 Z2736 85) 101),Z6878,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨(R u10 Z475 10),Z3757,(R (R Z7852 u55 55) u119 119),(R u10 Z475 10)⟩,⟨Z1154,Z5197,Z1154,Z1154⟩,⟨(R u98 Z2160 98),Z6068,(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨(R u121 Z2936 121),Z7028,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u10 Z683 10),(R Z4764 u8 8),(R u10 Z683 10),(R u10 Z683 10)⟩,⟨(R u91 Z1381 91),Z5413,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2382,Z6392,Z2382,Z2382⟩,⟨Z3166,(R (R (R Z7165 u55 55) u71 71) u119 119),Z3166,Z3166⟩⟩,⟨⟨Z816,(R Z4902 u8 8),Z816,Z816⟩,⟨(R u27 Z1558 27),(R Z5610 u36 36),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2554,(R Z6720 u94 94),Z2554,Z2554⟩,⟨Z3303,Z7458,Z3303,Z3303⟩⟩⟩,⟨⟨⟨Z190,Z3574,Z7770,Z190⟩,⟨Z1025,Z5082,Z1025,Z1025⟩,⟨(R u37 Z1885 37),Z5833,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2780,Z6927,Z2780,Z2780⟩⟩,⟨⟨(R u91 Z554 91),Z3816,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1227 u8 8),Z5314,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u44 Z2227 44),(R Z6134 u71 71),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2973 121),(R (R (R Z7066 u55 55) u71 71) u119 119),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z721 u94 94),(R Z4802 u8 8),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u27 Z1399 27),Z5460,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2435,(R (R (R Z6525 u55 55) u94 94) u119 119),Z2435,Z2435⟩,⟨Z3201,Z7335,Z3201,Z3201⟩⟩,⟨⟨(R u1 Z840 1),Z4926,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u91 Z1598 91),Z5661,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2589,(R Z6744 u71 71),Z2589,Z2589⟩,⟨Z3339,(R (R Z7484 u55 55) u119 119),Z3339,Z3339⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3355,Z7504,(R u1 Z6 1)⟩,⟨(R u85 (R u65 Z868 65) 85),Z4935,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1621,Z5689,Z1621,Z1621⟩,⟨Z2623,(R Z6768 u94 94),Z2623,Z2623⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3589,Z7775,(R u37 (R u1 Z207 1) 37)⟩,⟨Z1031,Z5089,Z1031,Z1031⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102),Z5849,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102)⟩,⟨Z2792,(R Z6935 u94 94),Z2792,Z2792⟩⟩,⟨⟨(R u44 Z574 44),Z3833,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1235,Z5323,Z1235,Z1235⟩,⟨(R u44 Z2236 44),(R Z6156 u71 71),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z2978 121),(R Z7073 u71 71),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z728,(R Z4811 u8 8),Z728,Z728⟩,⟨(R u27 Z1404 27),(R Z5470 u36 36),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u44 Z2440 44),Z6572,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨(R Z3209 u94 94),(R Z7344 u94 94),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3415,(R (R Z7544 u55 55) u119 119),(R u1 Z36 1)⟩,⟨Z922,Z4984,Z922,Z922⟩,⟨Z1652,Z5737,Z1652,Z1652⟩,⟨Z2662,(R (R Z6804 u55 55) u119 119),Z2662,Z2662⟩⟩,⟨⟨(R Z323 u8 8),Z3647,Z7804,(R Z323 u8 8)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5144,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R (R Z2035 u8 8) u38 38),Z5966,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨Z2877,(R Z6971 u94 94),Z2877,Z2877⟩⟩,⟨⟨Z618,Z3880,Z618,Z618⟩,⟨Z1252,Z5359,Z1252,Z1252⟩,⟨(R u101 Z2310 101),Z6278,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u44 Z3071 44),(R Z7110 u71 71),(R u44 Z3071 44),(R u44 Z3071 44)⟩⟩,⟨⟨(R Z774 u71 71),(R Z4852 u8 8),(R Z774 u71 71),(R Z774 u71 71)⟩,⟨(R u85 Z1493 85),Z5507,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2463,(R (R Z6624 u55 55) u119 119),Z2463,Z2463⟩,⟨Z3269,(R (R Z7386 u55 55) u119 119),Z3269,Z3269⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3483,Z7657,(R u1 Z100 1)⟩,⟨(R u91 Z970 91),(R Z5020 u36 36),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),(R Z5771 u36 36),(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨Z2695,Z6855,Z2695,Z2695⟩⟩,⟨⟨(R Z404 u71 71),Z3742,Z7837,(R Z404 u71 71)⟩,⟨(R u85 Z1124 85),Z5177,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R Z2063 u102 102),(R (R Z6021 u55 55) u119 119),(R Z2063 u102 102),(R Z2063 u102 102)⟩,⟨(R Z2908 u119 119),(R (R Z7007 u55 55) u119 119),(R Z2908 u119 119),(R Z2908 u119 119)⟩⟩,⟨⟨(R u10 Z672 10),(R Z4740 u8 8),(R u10 Z672 10),(R u10 Z672 10)⟩,⟨Z1329,Z5398,Z1329,Z1329⟩,⟨Z2361,(R (R Z6344 u55 55) u119 119),Z2361,Z2361⟩,⟨(R u121 Z3136 121),(R Z7144 u71 71),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R Z803 u8 8),(R Z4879 u8 8),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1515,Z5587,Z1515,Z1515⟩,⟨(R u57 Z2499 57),(R (R Z6694 u55 55) u119 119),(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3290,Z7426,Z3290,Z3290⟩⟩⟩,⟨⟨⟨Z174,Z3542,(R (R Z7687 u55 55) u119 119),Z174⟩,⟨Z1008,Z5066,Z1008,Z1008⟩,⟨(R u98 Z1856 98),Z5789,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨Z2755,(R Z6887 u71 71),Z2755,Z2755⟩⟩,⟨⟨(R u10 Z483 10),Z3787,(R u10 Z483 10),(R u10 Z483 10)⟩,⟨(R (R Z1199 u71 71) u119 119),Z5224,(R (R Z1199 u71 71) u119 119),(R (R Z1199 u71 71) u119 119)⟩,⟨(R u44 Z2175 44),(R (R Z6093 u55 55) u119 119),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u121 Z2941 121),Z7033,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u10 Z688 10),(R Z4780 u8 8),(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R u91 Z1387 91),Z5432,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2404,Z6458,Z2404,Z2404⟩,⟨Z3174,(R Z7171 u71 71),Z3174,Z3174⟩⟩,⟨⟨Z821,Z4909,Z821,Z821⟩,⟨(R u27 Z1570 27),Z5630,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u98 Z2573 98),Z6727,(R u98 Z2573 98),(R u98 Z2573 98)⟩,⟨Z3311,(R (R Z7466 u55 55) u119 119),Z3311,Z3311⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3373,(R (R Z7510 u55 55) u119 119),(R u1 Z11 1)⟩,⟨Z892,Z4948,Z892,Z892⟩,⟨Z1627,Z5702,Z1627,Z1627⟩,⟨Z2644,Z6776,Z2644,Z2644⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3602,(R (R Z7785 u55 55) u119 119),(R (R Z270 u8 8) u38 38)⟩,⟨Z1036,Z5099,Z1036,Z1036⟩,⟨(R u37 Z1962 37),Z5853,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R Z2802 u102 102),Z6941,(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨(R u10 Z579 10),Z3858,(R u10 Z579 10),(R u10 Z579 10)⟩,⟨Z1239,Z5329,Z1239,Z1239⟩,⟨(R u44 (R Z2245 u36 36) 44),(R Z6160 u71 71),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u121 Z2982 121),(R Z7079 u71 71),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z735,(R Z4826 u8 8),Z735,Z735⟩,⟨(R u91 Z1423 91),Z5477,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2444,Z6590,Z2444,Z2444⟩,⟨Z3234,Z7362,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3441,Z7558,(R u1 Z41 1)⟩,⟨Z930,Z4991,Z930,Z930⟩,⟨(R Z1656 u94 94),Z5749,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2674,Z6824,Z2674,Z2674⟩⟩,⟨⟨Z392,Z3666,Z7808,Z392⟩,⟨Z1106,(R Z5152 u36 36),Z1106,Z1106⟩,⟨Z2043,(R Z5986 u94 94),Z2043,Z2043⟩,⟨Z2896,Z6978,Z2896,Z2896⟩⟩,⟨⟨Z640,Z4297,Z640,Z640⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5370,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z2317 101),Z6290,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3096,(R Z7115 u71 71),Z3096,Z3096⟩⟩,⟨⟨Z780,(R Z4858 u8 8),Z780,Z780⟩,⟨Z1503,Z5518,Z1503,Z1503⟩,⟨Z2470,(R (R Z6665 u55 55) u119 119),Z2470,Z2470⟩,⟨Z3273,Z7392,Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3491,Z7664,(R u65 Z118 65)⟩,⟨(R u91 Z979 91),Z5029,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R Z1788 u36 36),(R Z5775 u36 36),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2699,Z6869,Z2699,Z2699⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z3747,Z7843,(R u10 (R u1 Z415 1) 10)⟩,⟨(R u85 Z1131 85),Z5187,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u121 Z2100 121),(R Z6030 u71 71),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2915 57),Z7013,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u10 Z676 10),(R Z4751 u8 8),(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R (R Z1358 u74 74) u94 94),Z5402,(R (R Z1358 u74 74) u94 94),(R (R Z1358 u74 74) u94 94)⟩,⟨Z2371,Z6366,Z2371,Z2371⟩,⟨(R u121 Z3143 121),(R Z7151 u71 71),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z807,(R Z4888 u8 8),Z807,Z807⟩,⟨Z1519,Z5596,Z1519,Z1519⟩,⟨(R u121 Z2523 121),(R (R Z6704 u55 55) u119 119),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3294,Z7431,Z3294,Z3294⟩⟩⟩,⟨⟨⟨Z180,Z3550,(R (R (R Z7710 u55 55) u94 94) u119 119),Z180⟩,⟨Z1013,Z5074,Z1013,Z1013⟩,⟨(R Z1869 u108 108),Z5799,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2766,(R Z6897 u71 71),Z2766,Z2766⟩⟩,⟨⟨(R u27 Z522 27),Z3795,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1206,Z5261,Z1206,Z1206⟩,⟨(R Z2217 u108 108),(R Z6106 u71 71),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2945 121),(R Z7056 u71 71),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z699,(R (R Z4789 u8 8) u36 36),Z699,Z699⟩,⟨(R u91 Z1391 91),Z5439,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2425,Z6478,Z2425,Z2425⟩,⟨Z3181,(R (R Z7305 u55 55) u119 119),Z3181,Z3181⟩⟩,⟨⟨Z825,Z4914,Z825,Z825⟩,⟨(R u91 Z1585 91),Z5644,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u98 Z2581 98),(R Z6732 u71 71),(R u98 Z2581 98),(R u98 Z2581 98)⟩,⟨Z3315,(R (R Z7477 u55 55) u119 119),Z3315,Z3315⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3380,Z7531,(R u65 Z19 65)⟩,⟨Z905,Z4959,Z905,Z905⟩,⟨Z1631,(R Z5713 u36 36),Z1631,Z1631⟩,⟨Z2648,Z6790,Z2648,Z2648⟩⟩,⟨⟨Z287,Z3615,(R (R Z7789 u55 55) u119 119),Z287⟩,⟨Z1040,Z5116,Z1040,Z1040⟩,⟨(R u101 Z1985 101),Z5863,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z2859,Z6945,Z2859,Z2859⟩⟩,⟨⟨Z596,Z3862,Z596,Z596⟩,⟨Z1243,Z5340,Z1243,Z1243⟩,⟨Z2276,(R Z6166 u71 71),Z2276,Z2276⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7084 u71 71) u94 94),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z751,(R Z4831 u8 8),Z751,Z751⟩,⟨(R u91 Z1427 91),Z5491,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u44 Z2448 44),Z6600,(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨(R Z3258 u119 119),(R (R Z7368 u55 55) u119 119),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3449,(R (R Z7564 u55 55) u119 119),(R u98 (R u65 Z65 65) 98)⟩,⟨Z934,Z4999,Z934,Z934⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z5757 u36 36),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2680,(R Z6833 u94 94),Z2680,Z2680⟩⟩,⟨⟨Z396,Z3692,(R (R Z7813 u55 55) u119 119),Z396⟩,⟨Z1110,Z5158,Z1110,Z1110⟩,⟨Z2054,Z6006,Z2054,Z2054⟩,⟨Z2900,(R Z6986 u94 94),Z2900,Z2900⟩⟩,⟨⟨Z650,Z4659,Z650,Z650⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5375 u36 36),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2350 u38 38),Z6318,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R Z3102 u108 108),(R (R Z7124 u71 71) u94 94),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z789,(R (R Z4863 u8 8) u36 36),Z789,Z789⟩,⟨Z1507,Z5530,Z1507,Z1507⟩,⟨Z2477,Z6674,Z2477,Z2477⟩,⟨Z3277,Z7399,Z3277,Z3277⟩⟩⟩,⟨⟨⟨Z141,Z3508,Z7675,Z141⟩,⟨Z992,Z5037,Z992,Z992⟩,⟨(R Z1815 u97 97),(R Z5780 u36 36),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R (R Z2722 u21 21) u55 55),Z6874,(R (R Z2722 u21 21) u55 55),(R (R Z2722 u21 21) u55 55)⟩⟩,⟨⟨(R u10 Z462 10),Z3753,(R (R Z7848 u55 55) u119 119),(R u10 Z462 10)⟩,⟨Z1140,Z5191,Z1140,Z1140⟩,⟨(R u44 (R u10 Z2121 10) 44),Z6054,(R u44 (R u10 Z2121 10) 44),(R u44 (R u10 Z2121 10) 44)⟩,⟨(R u121 Z2932 121),Z7023,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z680,(R (R Z4758 u8 8) u36 36),Z680,Z680⟩,⟨(R u91 Z1378 91),Z5408,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2379 u102 102),Z6389,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3155,(R Z7162 u71 71),Z3155,Z3155⟩⟩,⟨⟨Z812,(R Z4899 u8 8),Z812,Z812⟩,⟨Z1526,Z5606,Z1526,Z1526⟩,⟨(R Z2537 u97 97),(R Z6713 u71 71),(R Z2537 u97 97),(R Z2537 u97 97)⟩,⟨Z3299,(R Z7441 u94 94),Z3299,Z3299⟩⟩⟩,⟨⟨⟨Z187,Z3568,(R (R (R Z7728 u55 55) u94 94) u119 119),Z187⟩,⟨Z1019,(R Z5078 u36 36),Z1019,Z1019⟩,⟨(R u37 Z1881 37),Z5820,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R Z2777 u38 38),Z6917,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u91 Z546 91),Z3811,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1219,Z5285,Z1219,Z1219⟩,⟨Z2222,(R Z6116 u71 71),Z2222,Z2222⟩,⟨(R u57 Z2953 57),(R Z7062 u71 71),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R Z718 u74 74) u94 94),(R Z4794 u8 8),(R (R Z718 u74 74) u94 94),(R (R Z718 u74 74) u94 94)⟩,⟨(R u27 Z1395 27),Z5450,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2432,(R (R Z6487 u55 55) u119 119),Z2432,Z2432⟩,⟨Z3192,Z7317,Z3192,Z3192⟩⟩,⟨⟨Z829,Z4922,Z829,Z829⟩,⟨(R u91 Z1592 91),Z5656,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2585,(R Z6739 u71 71),Z2585,Z2585⟩,⟨Z3321,(R (R Z7481 u55 55) u119 119),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3386,(R (R Z7537 u55 55) u119 119),(R u65 Z26 65)⟩,⟨Z909,Z4964,Z909,Z909⟩,⟨Z1642,Z5732,Z1642,Z1642⟩,⟨Z2654,Z6798,Z2654,Z2654⟩⟩,⟨⟨(R (R Z297 u69 69) u102 102),Z3620,(R (R Z7794 u55 55) u119 119),(R (R Z297 u69 69) u102 102)⟩,⟨(R u85 Z1073 85),Z5131,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨Z2011,Z5872,Z2011,Z2011⟩,⟨Z2873,Z6951,Z2873,Z2873⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z3873,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨Z1247,Z5348,Z1247,Z1247⟩,⟨(R u37 Z2285 37),Z6258,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7090 u71 71),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z760,(R Z4845 u8 8),Z760,Z760⟩,⟨Z1447,Z5496,Z1447,Z1447⟩,⟨(R u44 Z2452 44),Z6618,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3264,Z7373,Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z88,Z3470,Z7652,Z88⟩,⟨(R u27 Z951 27),(R Z5014 u36 36),(R u27 Z951 27),(R u27 Z951 27)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),(R Z5764 u36 36),(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,⟨Z2688,Z6850,Z2688,Z2688⟩⟩,⟨⟨(R Z400 u71 71),Z3726,Z7833,(R Z400 u71 71)⟩,⟨Z1114,Z5173,Z1114,Z1114⟩,⟨(R Z2058 u102 102),Z6016,(R Z2058 u102 102),(R Z2058 u102 102)⟩,⟨Z2904,Z7003,Z2904,Z2904⟩⟩,⟨⟨(R Z668 u69 69),(R Z4734 u8 8),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1318,(R Z5379 u36 36),Z1318,Z1318⟩,⟨(R Z2355 u38 38),Z6333,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u57 Z3112 57),(R Z7140 u71 71),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R Z799 u8 8),(R (R Z4867 u8 8) u36 36),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1511,Z5567,Z1511,Z1511⟩,⟨Z2485,(R (R Z6684 u55 55) u119 119),Z2485,Z2485⟩,⟨Z3281,Z7406,Z3281,Z3281⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3515,(R (R Z7680 u55 55) u119 119),(R (R Z164 u8 8) u36 36)⟩,⟨Z1003,Z5051,Z1003,Z1003⟩,⟨(R u98 Z1848 98),(R Z5785 u36 36),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R (R Z6879 u55 55) u119 119),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R u10 Z478 10),Z3763,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨Z1156,Z5204,Z1156,Z1156⟩,⟨(R (R Z2166 u74 74) u108 108),Z6070,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,⟨(R u121 Z2937 121),(R (R Z7029 u55 55) u119 119),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u10 Z684 10),(R Z4765 u8 8),(R u10 Z684 10),(R u10 Z684 10)⟩,⟨(R u91 Z1382 91),Z5414,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2388,(R (R Z6393 u55 55) u119 119),Z2388,Z2388⟩,⟨Z3168,(R Z7167 u71 71),Z3168,Z3168⟩⟩,⟨⟨Z817,Z4904,Z817,Z817⟩,⟨(R u27 Z1559 27),(R Z5613 u36 36),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2556,Z6722,Z2556,Z2556⟩,⟨Z3305,(R (R Z7459 u55 55) u119 119),Z3305,Z3305⟩⟩⟩,⟨⟨⟨Z191,Z3575,Z7771,Z191⟩,⟨Z1027,Z5084,Z1027,Z1027⟩,⟨(R (R u37 Z1888 37) u38 38),Z5839,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2781,Z6928,Z2781,Z2781⟩⟩,⟨⟨(R u91 Z555 91),Z3817,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1229,Z5315,Z1229,Z1229⟩,⟨(R u44 Z2229 44),(R Z6138 u71 71),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2974 121),(R Z7067 u71 71),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R (R Z722 u74 74) u94 94),(R Z4805 u8 8),(R (R Z722 u74 74) u94 94),(R (R Z722 u74 74) u94 94)⟩,⟨(R u27 Z1400 27),Z5462,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u44 Z2436 44),(R (R (R Z6526 u55 55) u94 94) u119 119),(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3205,Z7337,Z3205,Z3205⟩⟩,⟨⟨(R Z852 u21 21),(R Z4927 u36 36),(R Z852 u21 21),(R Z852 u21 21)⟩,⟨Z1606,Z5662,Z1606,Z1606⟩,⟨Z2594,(R Z6745 u71 71),Z2594,Z2594⟩,⟨Z3341,(R (R Z7486 u55 55) u119 119),Z3341,Z3341⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38245 ok38245)
