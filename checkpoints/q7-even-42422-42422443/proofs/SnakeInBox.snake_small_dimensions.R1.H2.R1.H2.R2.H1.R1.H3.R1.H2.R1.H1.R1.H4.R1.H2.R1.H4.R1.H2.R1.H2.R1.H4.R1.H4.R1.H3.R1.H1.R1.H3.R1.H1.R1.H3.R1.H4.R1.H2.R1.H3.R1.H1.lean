import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1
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
private def s41817 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359031) (lf 8781343810401557757964) (lf 57349)) (node (lf 95119098552453) (lf 117661972848726) (lf 95119098552453) (lf 95119098552453)) (node (lf 139100906021037) (lf 1026937274816561196) (lf 139100906021037) (lf 139100906021037)) (node (lf 15906726115) (lf 846754799298174990) (lf 15906726115) (lf 15906726115))) (node (node (lf 4899020807) (lf 3178861) (lf 9445471634152094990350) (lf 4899020807)) (node (lf 1417261) (lf 756688307798474776) (lf 1417261) (lf 1417261)) (node (lf 178127595175940) (lf 9150485886046581620800) (lf 178127595175940) (lf 178127595175940)) (node (lf 1007667) (lf 90163376373796) (lf 1007667) (lf 1007667))) (node (node (lf 10182836929063844724740) (lf 1026906486276390940) (lf 9445624759837960749076) (lf 10182836929063844724740)) (node (lf 35737416605737) (lf 8486340029205837201436) (lf 35737416605737) (lf 35737416605737)) (node (lf 14698569875) (lf 1135043459767304312) (lf 14698569875) (lf 14698569875)) (node (lf 16980599019) (lf 1044943972181000243) (lf 16980599019) (lf 16980599019))) (node (node (lf 4093878285) (lf 878300895061114926) (lf 9445795905419894161444) (lf 4093878285)) (node (lf 2023575) (lf 810740299420041256) (lf 2023575) (lf 2023575)) (node (lf 1892455) (lf 1112497968739041288) (lf 1892455) (lf 1892455)) (node (lf 1157563659344150720) (lf 738665108498317320) (lf 1157563659344150720) (lf 1157563659344150720)))) (node (node (node (lf 1204359) (lf 3440961) (lf 1152998479011069964) (lf 1204359)) (node (lf 6912598055) (lf 1026938372113596502) (lf 6912598055) (lf 6912598055)) (node (lf 9298023808193998979228) (lf 9150620983040286703660) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 13429734148749317144620) (lf 1152999578522771470) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 1138699) (lf 3391859) (lf 8707709957593427836942) (lf 1138699)) (node (lf 59926672416781) (lf 9371846792941266337816) (lf 59926672416781) (lf 59926672416781)) (node (lf 7047028807) (lf 1116998268758130752) (lf 7047028807) (lf 7047028807)) (node (lf 1728691) (lf 1071955128611618852) (lf 1728691) (lf 1728691))) (node (node (lf 7822230220957885309060) (lf 963877533244899358) (lf 846761396367867930) (lf 7822230220957885309060)) (node (lf 97318457409704) (lf 1026937273742819356) (lf 97318457409704) (lf 97318457409704)) (node (lf 8120885321) (lf 9150621013826612281444) (lf 8120885321) (lf 8120885321)) (node (lf 114852675792889672658419772) (lf 1153057309863182440) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 4228112399) (lf 1144021519413788718) (lf 1153030364848504874) (lf 4228112399)) (node (lf 12953526441) (lf 9150485872852442087464) (lf 12953526441) (lf 12953526441)) (node (lf 1908841) (lf 806222408020246540) (lf 1908841) (lf 1908841)) (node (lf 3244301) (lf 7305703361494888349704) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2483134469) (lf 3342663) (lf 8707908114877520871436) (lf 2483134469)) (node (lf 89464347826477860678582308) (lf 1135032463510175844) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 12819325087) (lf 1144030865262624814) (lf 12819325087) (lf 12819325087)) (node (lf 69826572574827) (lf 1044933529773604884) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1171471) (lf 3359103) (lf 8707556838504631844884) (lf 1171471)) (node (lf 846773498580074636) (lf 7084306414808068325404) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 181426532761610) (lf 8486529204579442917448) (lf 181426532761610) (lf 181426532761610)) (node (lf 16443547861) (lf 135805524607018) (lf 16443547861) (lf 16443547861))) (node (node (lf 10268893321) (lf 878304193193394216) (lf 8560181047596826542106) (lf 10268893321)) (node (lf 93091568025198314593337364) (lf 1116978477548830748) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 192422991282254) (lf 135802974158899) (lf 192422991282254) (lf 192422991282254)) (node (lf 1153061709118619886) (lf 8781280757807751200776) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 12953297049) (lf 878307492936286266) (lf 8781695110963702595632) (lf 12953297049)) (node (lf 1126004372998078618) (lf 1116985074618597416) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 57731139051561) (lf 1112485874379390988) (lf 57731139051561) (lf 57731139051561)) (node (lf 3490073) (lf 9445777875628221857800) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2617368583) (lf 3293533) (lf 6051225688587089690638) (lf 2617368583)) (node (lf 101716705222793) (lf 1135043458626453624) (lf 101716705222793) (lf 101716705222793)) (node (lf 17248559295) (lf 1135006070466281524) (lf 17248559295) (lf 17248559295)) (node (lf 70926084202605) (lf 846775146571595802) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 3288440841) (lf 1134990678310223896) (lf 1071938082556952596) (lf 3288440841)) (node (lf 131403384938639) (lf 7084333436405832597532) (lf 131403384938639) (lf 131403384938639)) (node (lf 5302181903) (lf 117661972168790) (lf 5302181903) (lf 5302181903)) (node (lf 8121032761) (lf 1112518862144634928) (lf 8121032761) (lf 8121032761))) (node (node (lf 120407060603027) (lf 878297596391964716) (lf 6936768495413189017636) (lf 120407060603027)) (node (lf 466983) (lf 123159530684446) (lf 466983) (lf 466983)) (node (lf 7047258149) (lf 693629112828510216) (lf 7047258149) (lf 7047258149)) (node (lf 14167680481138641338432) (lf 6493920521460625080328) (lf 14167680481138641338432) (lf 14167680481138641338432))) (node (node (lf 29140078370853) (lf 1035935129564659776) (lf 8781695123058330501190) (lf 29140078370853)) (node (lf 68723839311917) (lf 9150422824656682041388) (lf 68723839311917) (lf 68723839311917)) (node (lf 136904835899561) (lf 1153057303689166860) (lf 136904835899561) (lf 136904835899561)) (node (lf 3408169) (lf 6051198665889813790732) (lf 3408169) (lf 3408169))))) (node (node (node (node (lf 90119) (lf 3359035) (lf 6936714439023520940044) (lf 90119)) (node (lf 125906229502117) (lf 125358554243172) (lf 125906229502117) (lf 125906229502117)) (node (lf 139101174472885) (lf 1144030865128407084) (lf 139101174472885) (lf 139101174472885)) (node (lf 1126030764565946594) (lf 891811142040076302) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 79791760605869319544422404) (lf 3342701) (lf 1044913185855193102) (lf 79791760605869319544422404)) (node (lf 59926672416811) (lf 9297933715856727310360) (lf 59926672416811) (lf 59926672416811)) (node (lf 12027736550504854519879) (lf 1026937276158738496) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 2007267) (lf 806241101328810020) (lf 2007267) (lf 2007267))) (node (node (lf 117108257235091) (lf 1116999920441557020) (lf 8781713109969049321492) (lf 117108257235091)) (node (lf 62126769446957) (lf 8412580074508629049372) (lf 62126769446957) (lf 62126769446957)) (node (lf 134154714497172) (lf 1117010363386036310) (lf 134154714497172) (lf 134154714497172)) (node (lf 17114816731) (lf 1062958375723958342) (lf 17114816731) (lf 17114816731))) (node (node (lf 12684861595) (lf 116561320198190) (lf 1044931877552914474) (lf 12684861595)) (node (lf 3825639465) (lf 837761897184313384) (lf 3825639465) (lf 3825639465)) (node (lf 131407277777123) (lf 1062924286098300936) (lf 131407277777123) (lf 131407277777123)) (node (lf 3293443) (lf 8560027915313891016712) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1335435) (lf 3547567) (lf 8707655913298387664908) (lf 1335435)) (node (lf 15503532199) (lf 15033983088) (lf 15503532199) (lf 15503532199)) (node (lf 4362592287) (lf 9298276000423524368428) (lf 4362592287) (lf 4362592287)) (node (lf 139104127639781) (lf 738671706172063764) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 352267) (lf 3252619) (lf 8707754993589701623822) (lf 352267)) (node (lf 59927477723149) (lf 1035944472729141272) (lf 59927477723149) (lf 59927477723149)) (node (lf 57729259986953) (lf 9372062987713613070400) (lf 57729259986953) (lf 57729259986953)) (node (lf 8121131109) (lf 98418102239274) (lf 8121131109) (lf 8121131109))) (node (node (lf 10671562903) (lf 107212987826206) (lf 1153006175592464410) (lf 10671562903)) (node (lf 1466419) (lf 1135023664799907868) (lf 1466419) (lf 1466419)) (node (lf 189124053745736) (lf 1117019159479058534) (lf 189124053745736) (lf 189124053745736)) (node (lf 141304224653501) (lf 1153052358504087662) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 12819095707) (lf 900827139937992756) (lf 1071986461069115434) (lf 12819095707)) (node (lf 16711622825) (lf 1026937274548125736) (lf 16711622825) (lf 16711622825)) (node (lf 57731273498665) (lf 1112470481216372748) (lf 57731273498665) (lf 57731273498665)) (node (lf 3162383) (lf 9445525674049088651272) (lf 3162383) (lf 3162383)))) (node (node (node (lf 303109) (lf 3260747) (lf 9445795892225754628108) (lf 303109)) (node (lf 97318121824421) (lf 126456924340326) (lf 97318121824421) (lf 97318121824421)) (node (lf 17114325151) (lf 7379535397975390371892) (lf 17114325151) (lf 17114325151)) (node (lf 69826438324327) (lf 1112518860265586708) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 5301854223) (lf 3309953) (lf 6493992585651732906004) (lf 5301854223)) (node (lf 1062952877763625100) (lf 8412471988117571960860) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1679499) (lf 9371972920119112007752) (lf 1679499) (lf 1679499)) (node (lf 2023543) (lf 140749501890602) (lf 2023543) (lf 2023543))) (node (node (lf 12416393353) (lf 116559507161099) (lf 8707908122574102265882) (lf 12416393353)) (node (lf 101716973625493) (lf 9372080982320913285148) (lf 101716973625493) (lf 101716973625493)) (node (lf 6913040483) (lf 140754065293363) (lf 6913040483) (lf 6913040483)) (node (lf 1148555360443678910) (lf 6051171642093026263048) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 105563720745112) (lf 1035935129162006586) (lf 9445804919216218685488) (lf 105563720745112)) (node (lf 35738222026781) (lf 7895990184446622285868) (lf 35738222026781) (lf 35738222026781)) (node (lf 66527500509225) (lf 1112497969007476748) (lf 66527500509225) (lf 66527500509225)) (node (lf 3277083) (lf 5460875833932270125068) (lf 3277083) (lf 3277083)))) (node (node (node (lf 9597689991) (lf 3244383) (lf 7305604285601620901902) (lf 9597689991)) (node (lf 6789194545579406164104) (lf 1144052856904466556) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 141300197728433) (lf 9298059835337991585850) (lf 141300197728433) (lf 141300197728433)) (node (lf 70926084202545) (lf 1112497969947000858) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 1204243) (lf 756690508633669660) (lf 8560081965106489327636) (lf 1204243)) (node (lf 1071953480082833550) (lf 783712104586002460) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 15101173961) (lf 125359359688804) (lf 15101173961) (lf 15101173961)) (node (lf 1153058410315284712) (lf 891816085010481203) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 8043618171440365453450) (lf 116561320181804) (lf 8781442902787499622436) (lf 8043618171440365453450)) (node (lf 1564857) (lf 7379472340983537303592) (lf 1564857) (lf 1564857)) (node (lf 128108474425509) (lf 738665113665699848) (lf 128108474425509) (lf 128108474425509)) (node (lf 141304358969569) (lf 8707529810309797806088) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 88253503491431971867082756) (lf 1116999922857476160) (lf 9445804931310846591046) (lf 88253503491431971867082756)) (node (lf 68723570810909) (lf 8412580083304722071596) (lf 68723570810909) (lf 68723570810909)) (node (lf 1117020816129425576) (lf 693632411363393550) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3162411) (lf 7305577262904345001996) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 286739) (lf 3178813) (lf 8781388846397831544844) (lf 286739)) (node (lf 8412526040113757855906) (lf 136353670062200) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 139100905971885) (lf 9371909854331165917228) (lf 139100905971885) (lf 139100905971885)) (node (lf 68726792478821) (lf 1044913186862333966) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 110511187370117) (lf 3260783) (lf 6936768483318561112078) (lf 110511187370117)) (node (lf 33538124898317) (lf 9297969744653746339864) (lf 33538124898317) (lf 33538124898317)) (node (lf 127007083520135) (lf 1144030866470584384) (lf 127007083520135) (lf 127007083520135)) (node (lf 2023651) (lf 891811143516471332) (lf 2023651) (lf 2023651))) (node (node (lf 117110136316053) (lf 774706006654812190) (lf 6493992588950267789338) (lf 117110136316053)) (node (lf 7583703081) (lf 954873082634895388) (lf 7583703081) (lf 7583703081)) (node (lf 1761367) (lf 126458870497382) (lf 1761367) (lf 1761367)) (node (lf 9372081034554964132026) (lf 1153057307581481030) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 10537312397) (lf 1035923581135798318) (lf 891816085010481194) (lf 10537312397)) (node (lf 4362543129) (lf 8486367057400671240232) (lf 4362543129) (lf 4362543129)) (node (lf 128108608413863) (lf 1071931485487259656) (lf 128108608413863) (lf 128108608413863)) (node (lf 3547567) (lf 792708304429465608) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597603) (lf 3260741) (lf 8560136003903971360780) (lf 1597603)) (node (lf 15503581351) (lf 139653010710654) (lf 15503581351) (lf 15503581351)) (node (lf 8523341883) (lf 810743597954924590) (lf 8523341883) (lf 8523341883)) (node (lf 139104127590573) (lf 135799618486292) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1155085) (lf 3449251) (lf 8781695092272004923406) (lf 1155085)) (node (lf 130304007577765) (lf 963853890657894424) (lf 130304007577765) (lf 130304007577765)) (node (lf 7047028745) (lf 1026937276695609416) (lf 7047028745) (lf 7047028745)) (node (lf 7852564533) (lf 135802302988330) (lf 7852564533) (lf 7852564533))) (node (node (lf 10671546503) (lf 1135014319085289502) (lf 8707655920994969059354) (lf 10671546503)) (node (lf 417811) (lf 1144037461124431900) (lf 417811) (lf 417811)) (node (lf 16846119067) (lf 9372081032898448162936) (lf 16846119067) (lf 16846119067)) (node (lf 1153060609606910140) (lf 5682227753418909384712) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 105014032031887) (lf 1026927929504596020) (lf 8707709976285125509168) (lf 105014032031887)) (node (lf 33539064422427) (lf 1144030864859971624) (lf 33539064422427) (lf 33539064422427)) (node (lf 66527500755017) (lf 1112479277309526028) (lf 66527500755017) (lf 66527500755017)) (node (lf 3490065) (lf 8781496930589865377800) (lf 3490065) (lf 3490065)))) (node (node (node (lf 10000375941) (lf 3195219) (lf 666610812995141646) (lf 10000375941)) (node (lf 128104984289447) (lf 1144040762276560998) (lf 128104984289447) (lf 128104984289447)) (node (lf 96718788228421268288241712) (lf 9150422829054728552500) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 110621361578709332299202606) (lf 1153057304226037780) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 783713206178758790) (lf 878296495538143256) (lf 8707601874500905631764) (lf 783713206178758790)) (node (lf 61026184060971) (lf 9297915703657241051164) (lf 61026184060971) (lf 61026184060971)) (node (lf 1794187) (lf 1117002666804641864) (lf 1794187) (lf 1794187)) (node (lf 974935) (lf 1112492473865175088) (lf 974935) (lf 974935))) (node (node (lf 32437673615379) (lf 1035920282600914984) (lf 9445804907121590779930) (lf 32437673615379)) (node (lf 134702322458773) (lf 7084324430306089467934) (lf 134702322458773) (lf 134702322458773)) (node (lf 15369789603) (lf 1112466082901360648) (lf 15369789603) (lf 15369789603)) (node (lf 70927023841345) (lf 7305550239107557474312) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 123158188490904) (lf 1116999922454822970) (lf 9445624781828193304636) (lf 123158188490904)) (node (lf 68723570860085) (lf 954862088592195628) (lf 68723570860085) (lf 68723570860085)) (node (lf 108807751488355205353373736) (lf 1062947927746248716) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3359007) (lf 6493893502061884063756) (lf 3359007) (lf 3359007)))) (node (node (node (lf 10134610055) (lf 3514795) (lf 9445426598155821203470) (lf 10134610055)) (node (lf 8560118009301034123400) (lf 7895909108658213191704) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 17248559289) (lf 9150611983537613340730) (lf 17248559289) (lf 17248559289)) (node (lf 70926084153393) (lf 1062934181702950938) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 14161191059) (lf 837755301926486044) (lf 7305757411287486660628) (lf 14161191059)) (node (lf 1450033) (lf 7379508363183486566428) (lf 1450033) (lf 1450033)) (node (lf 1835212) (lf 125358553563236) (lf 1835212) (lf 1835212)) (node (lf 1153058410315186360) (lf 1062952878165819452) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 33537051025429) (lf 94567329038380) (lf 9445579732637779984420) (lf 33537051025429)) (node (lf 1564851) (lf 774711502401011752) (lf 1564851) (lf 1564851)) (node (lf 134705812644005) (lf 792708304630841352) (lf 134705812644005) (lf 134705812644005)) (node (lf 141304224751809) (lf 693629112224530440) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 88255274414894044227608580) (lf 1144021520621748288) (lf 9445804952201567518828) (lf 88255274414894044227608580)) (node (lf 95509714816837451367415836) (lf 954873083708637228) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1925227) (lf 738668412200583182) (lf 1925227) (lf 1925227)) (node (lf 3309867) (lf 9445399575458545303564) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1204357) (lf 3326269) (lf 891789696731267084) (lf 1204357)) (node (lf 8412526040113757855876) (lf 139652204945534) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 9298023808194401697964) (lf 8486529189186280128556) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 62129722662957) (lf 1062927585371848718) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 900803497552822404) (lf 3441009) (lf 8781442890692871716878) (lf 900803497552822404)) (node (lf 26941055082509) (lf 864774698855563288) (lf 26941055082509) (lf 26941055082509)) (node (lf 8486466154191170060422) (lf 1135030264285593664) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2056403) (lf 1062939679261089828) (lf 2056403) (lf 2056403))) (node (node (lf 7822122132367603810436) (lf 837756401438113822) (lf 8707601877799440515098) (lf 7822122132367603810436)) (node (lf 106114751783081) (lf 9150485866255372320796) (lf 106114751783081) (lf 106114751783081)) (node (lf 135254360342726) (lf 1135043460572610680) (lf 135254360342726) (lf 135254360342726)) (node (lf 70926889492541) (lf 1071984262045827123) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 846763051944411276) (lf 1116988374428614702) (lf 1153024867290284074) (lf 846763051944411276)) (node (lf 12953526453) (lf 954873083440201768) (lf 12953526453) (lf 12953526453)) (node (lf 9076870068535266394278) (lf 1152996279987888136) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3293449) (lf 1062924286098227208) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1409359877) (lf 3211591) (lf 8560181039900245147660) (lf 1409359877)) (node (lf 26940786647049) (lf 125357412712548) (lf 26940786647049) (lf 26940786647049)) (node (lf 12953575599) (lf 900815590502498350) (lf 12953575599) (lf 12953575599)) (node (lf 1135037413930401964) (lf 846775146168942612) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 918820095354028164) (lf 3219847) (lf 693635709294297108) (lf 918820095354028164)) (node (lf 103915460010125) (lf 1116976278525575192) (lf 103915460010125) (lf 103915460010125)) (node (lf 15638012041) (lf 1144030867007455304) (lf 15638012041) (lf 15638012041)) (node (lf 16712114357) (lf 127550328561706) (lf 16712114357) (lf 16712114357))) (node (node (lf 1677893641) (lf 878296496611885096) (lf 8560136011600552755226) (lf 1677893641)) (node (lf 1466515) (lf 1035913683719208988) (lf 1466515) (lf 1466515)) (node (lf 23354900508) (lf 135800692301860) (lf 23354900508) (lf 23354900508)) (node (lf 8658083951) (lf 6936606350433440595976) (lf 8658083951) (lf 8658083951))) (node (node (lf 15100797085) (lf 1135006071473012788) (lf 8707755012281399296048) (lf 15100797085)) (node (lf 855787295844221082) (lf 9150611973642008690728) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 62129454227529) (lf 135799081615372) (lf 62129454227529) (lf 62129454227529)) (node (lf 3227925) (lf 8781541966586139164680) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1105927) (lf 3178845) (lf 8559955861018387841038) (lf 1105927)) (node (lf 128104984289445) (lf 138551552344176) (lf 128104984289445) (lf 128104984289445)) (node (lf 11806492703664571351088) (lf 864790092018352180) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 131407344877742) (lf 84665818234906) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 783713206178758790) (lf 123158389784600) (lf 846758097832984596) (lf 783713206178758790)) (node (lf 131403519221927) (lf 954857689471877148) (lf 131403519221927) (lf 131403519221927)) (node (lf 1679501) (lf 9372062992111659581512) (lf 1679501) (lf 1679501)) (node (lf 2023639) (lf 1044931877552939056) (lf 2023639) (lf 2023639))) (node (node (lf 10404224881745549475850) (lf 1116985075893731368) (lf 1044925280483098660) (lf 10404224881745549475850)) (node (lf 9002839869819446395028) (lf 9371720695450234617886) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8634112179769926238370) (lf 1112467182413004808) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 70926889590897) (lf 9445372551661757775880) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 15235063971) (lf 116561320345664) (lf 8781713131959281877052) (lf 15235063971)) (node (lf 35738221977645) (lf 9371756731943835041836) (lf 35738221977645) (lf 35738221977645)) (node (lf 136904835915977) (lf 1071955127001006092) (lf 136904835915977) (lf 136904835915977)) (node (lf 3260709) (lf 8707502790911056789516) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13356032135) (lf 3359079) (lf 7305649321597894688782) (lf 13356032135)) (node (lf 90068884478223274941366282) (lf 7084306412609045069848) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1728707) (lf 1135009369001164858) (lf 1728707) (lf 1728707)) (node (lf 13577380161132188991536) (lf 1071941381091909658) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 1220629) (lf 116558702665756) (lf 9445579723841686962196) (lf 1220629)) (node (lf 62125695688745) (lf 7084387479601361141788) (lf 62125695688745) (lf 62125695688745)) (node (lf 14698586323) (lf 126458065191014) (lf 14698586323) (lf 14698586323)) (node (lf 8389615675) (lf 1071960073394044988) (lf 8389615675) (lf 8389615675))) (node (node (lf 4093878299) (lf 1135001673426501676) (lf 8707908128071660404772) (lf 4093878299)) (node (lf 1564823) (lf 1008901985317273640) (lf 1564823) (lf 1564823)) (node (lf 1062977070778040484) (lf 846751500763291656) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 1157564759124410560) (lf 8559982879317617229832) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 99517413499043) (lf 1035937878545055816) (lf 99517413499043) (lf 99517413499043)) (node (lf 139101174472891) (lf 9150485875051465343020) (lf 139101174472891) (lf 139101174472891)) (node (lf 7449960547) (lf 792711603165724686) (lf 7449960547) (lf 7449960547)) (node (lf 3391797) (lf 6936669403027247153164) (lf 3391797) (lf 3391797)))))) (node (node (node (node (node (lf 90117) (lf 3408183) (lf 9445426597056309575692) (lf 90117)) (node (lf 125905692598437) (lf 15034122379) (lf 125905692598437) (lf 125905692598437)) (node (lf 139100906021021) (lf 116559776186412) (lf 139100906021021) (lf 139100906021021)) (node (lf 16846266603) (lf 846775145766289422) (lf 16846266603) (lf 16846266603))) (node (node (lf 2751668233) (lf 3244397) (lf 792711602964348942) (lf 2751668233)) (node (lf 26941055131685) (lf 6641602569237720039448) (lf 26941055131685) (lf 26941055131685)) (node (lf 178127595175940) (lf 9298059838636526469184) (lf 178127595175940) (lf 178127595175940)) (node (lf 111830139851395718072385586) (lf 98417296883748) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10182836931262867980292) (lf 85771236016156) (lf 8707908119275567382548) (lf 10182836931262867980292)) (node (lf 3288703017) (lf 9297996768450533867548) (lf 3288703017) (lf 3288703017)) (node (lf 8043744303020015894674) (lf 1144050659022061688) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16980599003) (lf 1044943977214443590) (lf 16980599003) (lf 16980599003))) (node (node (lf 10478020865789331144716) (lf 878304193596047406) (lf 9445804912619148918820) (lf 10478020865789331144716)) (node (lf 9076653869361316282518) (lf 9297969753449839362088) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 61029942616135) (lf 1044909887320383496) (lf 61029942616135) (lf 61029942616135)) (node (lf 3162371) (lf 6493992579054663139336) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1335431) (lf 3473729) (lf 6936768482219049484300) (lf 1335431)) (node (lf 11342766243) (lf 1117010368419266646) (lf 11342766243) (lf 11342766243)) (node (lf 1564735) (lf 1116987273641852972) (lf 1564735) (lf 1564735)) (node (lf 13429788193594314407980) (lf 1153019920428040206) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 106507) (lf 3473779) (lf 8781496933888400261134) (lf 106507)) (node (lf 33538124849165) (lf 963886878691082264) (lf 33538124849165) (lf 33538124849165)) (node (lf 4899528713) (lf 1135012667536048192) (lf 4899528713) (lf 4899528713)) (node (lf 9224480056518695862450) (lf 1153019921904435236) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1237015) (lf 1026907585788018718) (lf 1044919782924959770) (lf 1237015)) (node (lf 105564995961004) (lf 1035944472997576732) (lf 105564995961004) (lf 105564995961004)) (node (lf 5839069209) (lf 1117018059967430756) (lf 5839069209) (lf 5839069209)) (node (lf 141304224768189) (lf 1071986461069115443) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 10551816850382935736334) (lf 837768496066019380) (lf 1062977062656868394) (lf 10551816850382935736334)) (node (lf 12953526425) (lf 9371846801737359360040) (lf 12953526425) (lf 12953526425)) (node (lf 62129454243941) (lf 639588120886624268) (lf 62129454243941) (lf 62129454243941)) (node (lf 3260685) (lf 8560081958509419560968) (lf 3260685) (lf 3260685)))) (node (node (node (lf 106501) (lf 3162443) (lf 8781695091172493295628) (lf 106501)) (node (lf 89464347790445215167578120) (lf 1144039659006836836) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 17114325179) (lf 9150611976940543574062) (lf 17114325179) (lf 17114325179)) (node (lf 69826572574823) (lf 1112516661242298388) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 2080497671) (lf 3383707) (lf 8781343814799604269076) (lf 2080497671)) (node (lf 1062952877965025444) (lf 7379454319987958022172) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1679555) (lf 1026930673720262728) (lf 1679555) (lf 1679555)) (node (lf 16443547829) (lf 130849266098218) (lf 16443547829) (lf 16443547829))) (node (node (lf 10268876937) (lf 864783496760524840) (lf 8707755000186771390490) (lf 10268876937)) (node (lf 93091568007182266614972436) (lf 1134992876326748188) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 192420306862110) (lf 135805256138803) (lf 192420306862110) (lf 192420306862110)) (node (lf 9445881521099734106302) (lf 9445363544462503018504) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 15100780697) (lf 116561320296506) (lf 9445777897618454413360) (lf 15100780697)) (node (lf 1548349) (lf 1134999473396514856) (lf 1548349) (lf 1548349)) (node (lf 66528037642313) (lf 846775145632071692) (lf 66528037642313) (lf 66528037642313)) (node (lf 3162395) (lf 8781713103371979554824) (lf 3162395) (lf 3162395)))) (node (node (node (lf 4764852231) (lf 3342685) (lf 693632410759413774) (lf 4764852231)) (node (lf 128105521225897) (lf 1144050654123114616) (lf 128105521225897) (lf 128105521225897)) (node (lf 106115557171377) (lf 8412580091001303466042) (lf 106115557171377) (lf 106115557171377)) (node (lf 62129856946225) (lf 1112492472388780058) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 149536802717708) (lf 1135014318682636312) (lf 1153002877057581076) (lf 149536802717708)) (node (lf 131404458745999) (lf 954858788983521308) (lf 131404458745999) (lf 131404458745999)) (node (lf 909391) (lf 1117010369560117334) (lf 909391) (lf 909391)) (node (lf 113643749955258445950943288) (lf 1071953475719815216) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 6862900449933387776138) (lf 878300894926897196) (lf 7305703376888051138596) (lf 6862900449933387776138)) (node (lf 516147) (lf 1135023664934125598) (lf 516147) (lf 516147)) (node (lf 7315693605) (lf 806229004821676040) (lf 7315693605) (lf 7315693605)) (node (lf 141304359002361) (lf 6936642379230459625480) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 55528357437477) (lf 105562445316160) (lf 9445777909713082318918) (lf 55528357437477)) (node (lf 68723839311901) (lf 9297996777246626889772) (lf 68723839311901) (lf 68723839311901)) (node (lf 128108474212521) (lf 666610813599121422) (lf 128108474212521) (lf 128108474212521)) (node (lf 3424553) (lf 666609713483513868) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 155655) (lf 3391803) (lf 7305649320498383061004) (lf 155655)) (node (lf 125905692565637) (lf 126458065870950) (lf 125905692565637) (lf 125905692565637)) (node (lf 106115557073053) (lf 1008923975818592300) (lf 106115557073053) (lf 106115557073053)) (node (lf 1941613) (lf 1112497969141694478) (lf 1941613) (lf 1941613))) (node (node (lf 92919001325703) (lf 3162479) (lf 1062927584633110542) (lf 92919001325703)) (node (lf 33538124898341) (lf 9371720692151699734552) (lf 33538124898341) (lf 33538124898341)) (node (lf 12027664488512367419398) (lf 116561118363712) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 2007251) (lf 846766893926080548) (lf 2007251) (lf 2007251))) (node (node (lf 99516339658901) (lf 1134992877333479452) (lf 9445795896623801139220) (lf 99516339658901)) (node (lf 7583703085) (lf 864776897878818844) (lf 7583703085) (lf 7583703085)) (node (lf 134154714497172) (lf 1144031961552912470) (lf 134154714497172) (lf 134154714497172)) (node (lf 17114816699) (lf 1112518863621029958) (lf 17114816699) (lf 17114816699))) (node (node (lf 86322065875085) (lf 963877534318641198) (lf 1062946276330831914) (lf 86322065875085)) (node (lf 3825639449) (lf 9297996775047603634216) (lf 3825639449) (lf 3825639449)) (node (lf 128108608643271) (lf 1062947927477813256) (lf 128108608643271) (lf 128108608643271)) (node (lf 3318163) (lf 8707601867903835865096) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597579) (lf 3178821) (lf 8781442889593360089100) (lf 1597579)) (node (lf 11745419427) (lf 136354475368568) (lf 11745419427) (lf 11745419427)) (node (lf 8523358271) (lf 9372062976718496792620) (lf 8523358271) (lf 8523358271)) (node (lf 130307900350637) (lf 806234503185203220) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 1155211) (lf 3375481) (lf 8781541969884674048014) (lf 1155211)) (node (lf 90673421238059478307602444) (lf 116558434009112) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 860233) (lf 9372081002112122585152) (lf 860233) (lf 860233)) (node (lf 8121131061) (lf 135801497583658) (lf 8121131061) (lf 8121131061))) (node (node (lf 14429659287) (lf 1116979578335592478) (lf 6936768489915630878746) (lf 14429659287)) (node (lf 434227) (lf 1144030864054665244) (lf 434227) (lf 434227)) (node (lf 189121771929624) (lf 1135043453861691504) (lf 189121771929624) (lf 189121771929624)) (node (lf 139104664527037) (lf 1153057310265835630) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10671546511) (lf 116561320247348) (lf 1153052355081388074) (lf 10671546511)) (node (lf 16711622809) (lf 116559507750952) (lf 16711622809) (lf 16711622809)) (node (lf 66528037642343) (lf 806229005090111500) (lf 66528037642343) (lf 66528037642343)) (node (lf 3211535) (lf 7305757404690416893960) (lf 3211535) (lf 3211535)))) (node (node (node (lf 9463472261) (lf 3293515) (lf 9445804899425009385484) (lf 9463472261)) (node (lf 92919941079177) (lf 1117019160754192486) (lf 92919941079177) (lf 92919941079177)) (node (lf 1581121) (lf 8412553066105004310580) (lf 1581121) (lf 1581121)) (node (lf 69826438291503) (lf 1071938082557026324) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 5301985295) (lf 702645114081869848) (lf 6936714443421567451156) (lf 5301985295)) (node (lf 8707709976289488437388) (lf 8486258964412544385052) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1794243) (lf 1035937872975020104) (lf 1794243) (lf 1794243)) (node (lf 991351) (lf 140754065293354) (lf 991351) (lf 991351))) (node (node (lf 828746454143238280) (lf 116561320149032) (lf 8781695098869074690074) (lf 828746454143238280)) (node (lf 103915996881045) (lf 6641584558137745408030) (lf 103915996881045) (lf 103915996881045)) (node (lf 7181475939) (lf 630578718045208584) (lf 7181475939) (lf 7181475939)) (node (lf 2105473) (lf 639585916695986184) (lf 2105473) (lf 2105473))) (node (node (lf 123155906789528) (lf 102263910432826) (lf 8560181066288524214332) (lf 123155906789528)) (node (lf 68723839311931) (lf 1008901985585709100) (lf 68723839311931) (lf 68723839311931)) (node (lf 108807456308923179341512744) (lf 1044933529236733964) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3293467) (lf 5682236762817187397644) (lf 3293467) (lf 3293467)))) (node (node (node (lf 10134560903) (lf 3277151) (lf 8559982882616152113166) (lf 10134560903)) (node (lf 8560118009301034123428) (lf 6198808653873847435288) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 17248559293) (lf 9371846811632964010042) (lf 17248559293) (lf 17248559293)) (node (lf 70926084186217) (lf 1044919782925033498) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1812111379) (lf 878294296783290396) (lf 8707655917696434176020) (lf 1812111379)) (node (lf 1071961176731410574) (lf 9297942725255005323292) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 15034056904) (lf 15034122352) (lf 15034056904) (lf 15034056904)) (node (lf 9445854497302812360888) (lf 1044938474622779443) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 8043618172539877081226) (lf 123158389948460) (lf 9445525689442251440164) (lf 8043618172539877081226)) (node (lf 1515687) (lf 1008900885805629480) (lf 1515687) (lf 1515687)) (node (lf 130307497681061) (lf 74770213584904) (lf 130307497681061) (lf 130307497681061)) (node (lf 141304358969537) (lf 8781316786604770230280) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 88255274378863047984037892) (lf 1135012668542779456) (lf 8781713156148537688168) (lf 88255274378863047984037892)) (node (lf 68723570745373) (lf 864785693971841068) (lf 68723570745373) (lf 68723570745373)) (node (lf 1049465172316979368) (lf 693632415926796302) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3195179) (lf 8559955859918876213260) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 9518673074317735018500) (lf 3244349) (lf 9445471633052583362572) (lf 9518673074317735018500)) (node (lf 8412490009117514285188) (lf 136353670520952) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 139100905971869) (lf 1026943871886327852) (lf 139100905971869) (lf 139100905971869)) (node (lf 59930565189677) (lf 1112516660839645198) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 110512261111941) (lf 3285391) (lf 7305703364793423233038) (lf 110512261111941)) (node (lf 59927477723179) (lf 954865385784950808) (lf 59927477723179) (lf 59927477723179)) (node (lf 1035945575462789314) (lf 9371909865326282195008) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 2023635) (lf 1112497970618089508) (lf 2023635) (lf 2023635))) (node (node (lf 99516339626117) (lf 878296495940796446) (lf 6936714446720102334490) (lf 99516339626117)) (node (lf 7583834161) (lf 7896107269240841109532) (lf 7583834161) (lf 7583834161)) (node (lf 712787) (lf 136354475212912) (lf 712787) (lf 712787)) (node (lf 2072701) (lf 1062977062656868403) (lf 2072701) (lf 2072701))) (node (node (lf 12684861589) (lf 1035935128356700206) (lf 1044938474622779434) (lf 12684861589)) (node (lf 8120705081) (lf 864783494948585512) (lf 8120705081) (lf 8120705081)) (node (lf 131407143526599) (lf 1071955126732570632) (lf 131407143526599) (lf 131407143526599)) (node (lf 3383707) (lf 846751500763217928) (lf 3383707) (lf 3383707)))) (node (node (node (lf 7158066364012550996100) (lf 3293509) (lf 8707709956493916209164) (lf 7158066364012550996100)) (node (lf 15503515783) (lf 1035953267949748324) (lf 15503515783) (lf 15503515783)) (node (lf 8523341871) (lf 954868685796278318) (lf 8523341871) (lf 8523341871)) (node (lf 1135037413930598604) (lf 792714901700608020) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 3020136461) (lf 3473785) (lf 9445777878926756741134) (lf 3020136461)) (node (lf 103915728511117) (lf 8486529178191163850776) (lf 103915728511117) (lf 103915728511117)) (node (lf 15638012103) (lf 116561655234632) (lf 15638012103) (lf 15638012103)) (node (lf 16980582645) (lf 108856349188138) (lf 16980582645) (lf 16980582645))) (node (node (lf 14429708439) (lf 1144001176099864606) (lf 8781442897289941483546) (lf 14429708439)) (node (lf 1482931) (lf 1026906484464451612) (lf 1482931) (lf 1482931)) (node (lf 137453652033690) (lf 135798813253640) (lf 137453652033690) (lf 137453652033690)) (node (lf 1139548161054703804) (lf 6051162634893771505672) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 855771350710796430) (lf 1035935128759353396) (lf 8781496952580097933360) (lf 855771350710796430)) (node (lf 94905178124558541550665770) (lf 1026943871617892392) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 66527500754985) (lf 76969236840460) (lf 66527500754985) (lf 66527500754985)) (node (lf 3522833) (lf 9445579717244617195528) (lf 3522833) (lf 3522833)))) (node (node (node (lf 11074117765) (lf 3211609) (lf 6493920524759159963662) (lf 11074117765)) (node (lf 128104447402121) (lf 136348770959472) (lf 128104447402121) (lf 128104447402121)) (node (lf 11806492703664705601592) (lf 9297996781644673400884) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 131407411994799) (lf 738675004706947098) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 86871016292486) (lf 878297595049787416) (lf 8781388850795878055956) (lf 86871016292486)) (node (lf 61026184060943) (lf 6641602571436743295004) (lf 61026184060943) (lf 61026184060943)) (node (lf 1925259) (lf 1135017065582559304) (lf 1925259) (lf 1925259)) (node (lf 2040055) (lf 891809487940640816) (lf 2040055) (lf 2040055))) (node (node (lf 85231410240267290920763402) (lf 1035935127954047016) (lf 792723697592254500) (lf 85231410240267290920763402)) (node (lf 6936804533563976614036) (lf 954857689606094878) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 15772475619) (lf 639585917299965960) (lf 15772475619) (lf 15772475619)) (node (lf 70927023808625) (lf 8559928836122088685576) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 1335331) (lf 1135009370007896122) (lf 8707908141265799938108) (lf 1335331)) (node (lf 33539064438813) (lf 8412526040109193527340) (lf 33539064438813) (lf 33539064438813)) (node (lf 136904835916005) (lf 1062926485860220940) (lf 136904835916005) (lf 136904835916005)) (node (lf 3490079) (lf 6936615359831718608908) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11208351879) (lf 3391845) (lf 738668407033200654) (lf 11208351879)) (node (lf 8560118009301034107016) (lf 6641539518842936737816) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 17248559281) (lf 1035930176393625658) (lf 17248559281) (lf 17248559281)) (node (lf 111225898279995991999184944) (lf 1062947928685772826) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 10403111059) (lf 864776899690758172) (lf 8560136008302017871892) (lf 10403111059)) (node (lf 3288719405) (lf 954862087518453788) (lf 3288719405) (lf 3288719405)) (node (lf 1835208) (lf 1117018066141511780) (lf 1835208) (lf 1835208)) (node (lf 2056315) (lf 1112518862949941308) (lf 2056315) (lf 2056315))) (node (node (lf 1946378261) (lf 107213927350316) (lf 8560181053094384680996) (lf 1946378261)) (node (lf 1466535) (lf 9150359772062875484200) (lf 1466535) (lf 1466535)) (node (lf 134706081079461) (lf 806241099449761800) (lf 134706081079461) (lf 134706081079461)) (node (lf 141304224555201) (lf 6493947543058389352456) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 95119098552483) (lf 116561654906891) (lf 95119098552483) (lf 95119098552483)) (node (lf 95509714830349899516968988) (lf 7896107278036934131756) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 7449976939) (lf 78068748468238) (lf 7449976939) (lf 7449976939)) (node (lf 3326251) (lf 6051225687487578062860) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1335429) (lf 3350935) (lf 1044912086343565324) (lf 1335429)) (node (lf 1368103) (lf 139652205404286) (lf 1368103) (lf 1368103)) (node (lf 9298023808194401697948) (lf 1026915280557473836) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 68727060930605) (lf 1112518859862933518) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 900812293645844612) (lf 3457393) (lf 9445525677347623534606) (lf 900812293645844612)) (node (lf 59926672416805) (lf 9298023787849274884120) (lf 59926672416805) (lf 59926672416805)) (node (lf 1035945575395639430) (lf 1144037463540351040) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 2056371) (lf 1062947929356861476) (lf 2056371) (lf 2056371))) (node (node (lf 7822230220957885309074) (lf 864777999202385950) (lf 8781388854094412939290) (lf 7822230220957885309074)) (node (lf 106114751766697) (lf 9298059818845317169180) (lf 106114751766697) (lf 106114751766697)) (node (lf 135254360342678) (lf 1144050659827368056) (lf 135254360342678) (lf 135254360342678)) (node (lf 8658067517) (lf 1071984266676387944) (lf 8658067517) (lf 8658067517))) (node (node (lf 1302559) (lf 1116999921649516590) (lf 1044943972181000234) (lf 1302559)) (node (lf 12416622761) (lf 8412616109902717845544) (lf 12416622761) (lf 12416622761)) (node (lf 9076843046387410583718) (lf 1153019920025387016) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3326217) (lf 1071931485487185928) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2483101701) (lf 3227975) (lf 8707754992490189996044) (lf 2483101701)) (node (lf 57727649128485) (lf 1117018061242564708) (lf 57727649128485) (lf 57727649128485)) (node (lf 12953575583) (lf 9371846805035894243374) (lf 12953575583) (lf 12953575583)) (node (lf 9298226494919463764140) (lf 1112492471986126868) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 918828891447050372) (lf 3391869) (lf 6493947549655459119124) (lf 918828891447050372)) (node (lf 130304812884133) (lf 1008893188418813980) (lf 130304812884133) (lf 130304812884133)) (node (lf 127556839325832) (lf 963880278936961096) (lf 127556839325832) (lf 127556839325832)) (node (lf 16980549861) (lf 127555362160682) (lf 16980549861) (lf 16980549861))) (node (node (lf 10330428896601853558792) (lf 878297596123529256) (lf 8707709964190497603610) (lf 10330428896601853558792)) (node (lf 1482805) (lf 9150620974244193681436) (lf 1482805) (lf 1482805)) (node (lf 23354900508) (lf 16576307242) (lf 23354900508) (lf 23354900508)) (node (lf 115457138711704186634747966) (lf 7305541231908302716936) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 12953313433) (lf 1135014320561684532) (lf 8781541988576371720240) (lf 12953313433)) (node (lf 1126004373065261234) (lf 9298185926231953539112) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 62129454227497) (lf 792710503654096908) (lf 62129454227497) (lf 62129454227497)) (node (lf 3277077) (lf 9445624753240890982408) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1006706695) (lf 3195229) (lf 8707529813608332689422) (lf 1006706695)) (node (lf 101716168319113) (lf 139647305891952) (lf 101716168319113) (lf 101716168319113)) (node (lf 12953575613) (lf 9298023803242437673012) (lf 12953575613) (lf 12953575613)) (node (lf 139654017663150) (lf 135800021139482) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 1006739465) (lf 1026904287253135384) (lf 891794094777778196) (lf 1006739465)) (node (lf 105015240155279) (lf 1008900885000323100) (lf 105015240155279) (lf 105015240155279)) (node (lf 15906480269) (lf 9372081006510169096264) (lf 15906480269) (lf 15906480269)) (node (lf 2039929) (lf 1044933531652653104) (lf 2039929) (lf 2039929))) (node (node (lf 10404224882845061103626) (lf 1116999921246863400) (lf 1062939679261016100) (lf 10404224882845061103626)) (node (lf 9002857884217955877012) (lf 954873082769113118) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1876069) (lf 666607515064238088) (lf 1876069) (lf 1876069)) (node (lf 70926889590849) (lf 5682263782215928414216) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 1017911383462019235) (lf 963877535526600768) (lf 9445795918614033694780) (lf 1017911383462019235)) (node (lf 35738221977629) (lf 7084387488397454164012) (lf 35738221977629) (lf 35738221977629)) (node (lf 136904835915945) (lf 1071933685114978316) (lf 136904835915945) (lf 136904835915945)) (node (lf 3309861) (lf 8781289767206029213708) (lf 3309861) (lf 3309861)))) (node (node (node (lf 7305658333200028598407) (lf 3408231) (lf 8560027918612425900046) (lf 7305658333200028598407)) (node (lf 90068884532267570048622602) (lf 954855490180153368) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1859779) (lf 9298276008120105762874) (lf 1859779) (lf 1859779)) (node (lf 1007733) (lf 1071955127940530202) (lf 1007733) (lf 1007733))) (node (node (lf 29139004497941) (lf 116561320050716) (lf 8560181044298291658772) (lf 29139004497941)) (node (lf 4362477615) (lf 7379535384781250838556) (lf 4362477615) (lf 4362477615)) (node (lf 14295916691) (lf 136353669906544) (lf 14295916691) (lf 14295916691)) (node (lf 8523833451) (lf 1112519962461585468) (lf 8523833451) (lf 8523833451))) (node (node (lf 33537050976269) (lf 1135014320024813612) (lf 8781695104366632828964) (lf 33537050976269)) (node (lf 2023615) (lf 8412499016312405999656) (lf 2023615) (lf 2023615)) (node (lf 1099005867797004452) (lf 846775145363636232) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 9482770506747171569856) (lf 8707556831907562078216) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 125905692565667) (lf 109964249923656) (lf 125905692565667) (lf 125905692565667)) (node (lf 103916399665325) (lf 9371846803936382615596) (lf 103916399665325) (lf 103916399665325)) (node (lf 8255299691) (lf 806241099852414990) (lf 8255299691) (lf 8255299691)) (node (lf 3424565) (lf 7305604284502109274124) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 155653) (lf 3424567) (lf 738667307521572876) (lf 155653)) (node (lf 125906229469349) (lf 15034122435) (lf 125906229469349) (lf 125906229469349)) (node (lf 106115557138605) (lf 1117009267364134956) (lf 106115557138605) (lf 106115557138605)) (node (lf 16040943843) (lf 1112492471583473678) (lf 16040943843) (lf 16040943843))) (node (node (lf 4899151881) (lf 3260781) (lf 846754799298101262) (lf 4899151881)) (node (lf 33538393350187) (lf 954857689203441688) (lf 33538393350187) (lf 33538393350187)) (node (lf 21744091140) (lf 9371846814931498893376) (lf 21744091140) (lf 21744091140)) (node (lf 2023669) (lf 135800692228132) (lf 2023669) (lf 2023669))) (node (node (lf 10182836931263069331460) (lf 107212853608476) (lf 8781695095570539806740) (lf 10182836931263069331460)) (node (lf 62125695672361) (lf 954868684588318748) (lf 62125695672361) (lf 62125695672361)) (node (lf 16376307922) (lf 1144052858045317244) (lf 16376307922) (lf 16376307922)) (node (lf 16980598971) (lf 1112516664597741638) (lf 16980598971) (lf 16980598971))) (node (node (lf 10537361557) (lf 878307492130979886) (lf 846773490995822634) (lf 10537361557)) (node (lf 1515577) (lf 8412553059507934543912) (lf 1515577) (lf 1515577)) (node (lf 61029942616103) (lf 1044933528968298504) (lf 61029942616103) (lf 61029942616103)) (node (lf 3227907) (lf 6936714436824497684488) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1597575) (lf 3506497) (lf 7305703363693911605260) (lf 1597575)) (node (lf 11745435815) (lf 1135024766928781398) (lf 11745435815) (lf 11745435815)) (node (lf 4362592315) (lf 1135001672419770412) (lf 4362592315) (lf 4362592315)) (node (lf 13429788191944845590572) (lf 693635709898276884) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 122891) (lf 3506547) (lf 9445579720543152078862) (lf 122891)) (node (lf 59927477723173) (lf 123159530635288) (lf 59927477723173) (lf 59927477723173)) (node (lf 7047028807) (lf 1144019866925006912) (lf 7047028807) (lf 7047028807)) (node (lf 2007157) (lf 1153057305299779620) (lf 2007157) (lf 2007157))) (node (node (lf 2080579607) (lf 1035935127282958366) (lf 1062934181702877210) (lf 2080579607)) (node (lf 105564995961000) (lf 116558702444572) (lf 105564995961000) (lf 105564995961000)) (node (lf 8120885273) (lf 1144039658134306916) (lf 8120885273) (lf 8120885273)) (node (lf 139105067180221) (lf 1071986465699643500) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10671579287) (lf 878304193998700596) (lf 1071984262045827114) (lf 10671579287)) (node (lf 16711688377) (lf 963886879764824104) (lf 16711688377) (lf 16711688377)) (node (lf 66527500755045) (lf 1112467182681440268) (lf 66527500755045) (lf 66527500755045)) (node (lf 3293453) (lf 8707655911099364409352) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2483200005) (lf 3195211) (lf 9445777877827245113356) (lf 2483200005)) (node (lf 89464347826477860678582280) (lf 1144039662764933220) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 12819226783) (lf 1035923579323858990) (lf 12819226783) (lf 12819226783)) (node (lf 62129856897071) (lf 1062930883168067604) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 3154239495) (lf 3441023) (lf 9445426601454356086804) (lf 3154239495)) (node (lf 1062946280693858444) (lf 954855490448588828) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1794253) (lf 9150611991234194735176) (lf 1794253) (lf 1794253)) (node (lf 16443416757) (lf 130853897093162) (lf 16443416757) (lf 16443416757))) (node (node (lf 12416393365) (lf 878307491728326696) (lf 8781541976481743814682) (lf 12416393365)) (node (lf 103916265447589) (lf 1144000075715706908) (lf 103916265447589) (lf 103916265447589)) (node (lf 192422991216670) (lf 135805524607027) (lf 192422991216670) (lf 192422991216670)) (node (lf 1153061709118619838) (lf 5460875831733246869512) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 15101075613) (lf 1026922978950807610) (lf 8781713125362212110384) (lf 15101075613)) (node (lf 35738222026805) (lf 7379481350381815316524) (lf 35738222026805) (lf 35738222026805)) (node (lf 66528037642281) (lf 1112492471449255948) (lf 66528037642281) (lf 66528037642281)) (node (lf 3195163) (lf 9445795890026731372552) (lf 3195163) (lf 3195163)))) (node (node (node (lf 4764917767) (lf 3162463) (lf 6493947546356924235790) (lf 4764917767)) (node (lf 128104984289417) (lf 1144050657881211000) (lf 128104984289417) (lf 128104984289417)) (node (lf 12953559225) (lf 9298023806540972556346) (lf 12953559225) (lf 12953559225)) (node (lf 70926084202601) (lf 891797393312735258) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 149536802717704) (lf 1144021517937393688) (lf 6936768486617095995412) (lf 149536802717704)) (node (lf 855780697969049742) (lf 1008901984511967260) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 647183) (lf 1135024768069632086) (lf 647183) (lf 647183)) (node (lf 141303956283625) (lf 1071955129416925232) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 8043492070650799079562) (lf 864785695783780396) (lf 8560081973902582349860) (lf 8043492070650799079562)) (node (lf 93696104730989123072213014) (lf 6641602578033813061672) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 107598678076773038304280612) (lf 738665109102297096) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 141304359002337) (lf 7305577260705321746440) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 55528894308389) (lf 107215269527616) (lf 8781713137456840015942) (lf 55528894308389)) (node (lf 33538661785629) (lf 7379562415175108132908) (lf 33538661785629) (lf 33538661785629)) (node (lf 136904835670185) (lf 666610818162524174) (lf 136904835670185) (lf 136904835670185)) (node (lf 3457321) (lf 6493920523659648335884) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 286727) (lf 3440955) (lf 8560027917512914272268) (lf 286727)) (node (lf 125906229436549) (lf 14228217968) (lf 125906229436549) (lf 125906229436549)) (node (lf 139101174472877) (lf 8486466138791496826924) (lf 139101174472877) (lf 139101174472877)) (node (lf 68727060930667) (lf 1044913185855266830) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 110511187370119) (lf 3211631) (lf 1071934784022069262) (lf 110511187370119)) (node (lf 24741897609229) (lf 954862087250018328) (lf 24741897609229) (lf 24741897609229)) (node (lf 12027736546106405347334) (lf 1117009268706312256) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 2007219) (lf 846775147242684452) (lf 2007219) (lf 2007219))) (node (node (lf 99516071190661) (lf 1135014318951071772) (lf 9445804903823055896596) (lf 99516071190661)) (node (lf 4362477609) (lf 9298023790048298139676) (lf 4362477609) (lf 4362477609)) (node (lf 134154714497172) (lf 1035953273654001764) (lf 134154714497172) (lf 134154714497172)) (node (lf 16846250171) (lf 1071965570347876403) (lf 16846250171) (lf 16846250171))) (node (node (lf 103914386186389) (lf 1026916381881040942) (lf 1071953475719790634) (lf 103914386186389)) (node (lf 8120639541) (lf 954868685393625128) (lf 8120639541) (lf 8120639541)) (node (lf 131407277777095) (lf 1062924286836965384) (lf 131407277777095) (lf 131407277777095)) (node (lf 3326211) (lf 8781388844198808289288) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1335443) (lf 3195205) (lf 9445525676248111906828) (lf 1335443)) (node (lf 15503515811) (lf 136354475827320) (lf 15503515811) (lf 15503515811)) (node (lf 4228341807) (lf 7084360467899201519662) (lf 4228341807) (lf 4228341807)) (node (lf 139104127639725) (lf 1112479277846396948) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1171595) (lf 3408249) (lf 9445624756539425865742) (lf 1171595)) (node (lf 103915728511141) (lf 1117009266021957656) (lf 103915728511141) (lf 103915728511141)) (node (lf 598025) (lf 963886881912307784) (lf 598025) (lf 598025)) (node (lf 8389566565) (lf 103358119960618) (lf 8389566565) (lf 8389566565))) (node (node (lf 10671546515) (lf 1116999920575774750) (lf 7305703371390492999706) (lf 10671546515)) (node (lf 483379) (lf 1008923974744850460) (lf 483379) (lf 483379)) (node (lf 189124053631000) (lf 1144050653250650224) (lf 189124053631000) (lf 189124053631000)) (node (lf 1153060609606975724) (lf 5239505895649074839560) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 12819095695) (lf 963877534721294388) (lf 7305757426680649449520) (lf 12819095695)) (node (lf 9150449853405299277976) (lf 1117009267095699496) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 62129454243913) (lf 1112473779751305228) (lf 62129454243913) (lf 62129454243913)) (node (lf 3440913) (lf 8560136001704948105224) (lf 3440913) (lf 3440913)))) (node (node (node (lf 10000343173) (lf 3342667) (lf 5682263785514463297550) (lf 10000343173)) (node (lf 128104447402149) (lf 1117019164512288870) (lf 128104447402149) (lf 128104447402149)) (node (lf 70922862567473) (lf 8486340042399976734772) (lf 70922862567473) (lf 70922862567473)) (node (lf 110620845065368920025317422) (lf 1071955127537877012) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 81605370723245044522893318) (lf 711652313336627224) (lf 7305649324896429572116) (lf 81605370723245044522893318)) (node (lf 1433647) (lf 756690506821730332) (lf 1433647) (lf 1433647)) (node (lf 1925315) (lf 9150620998433449492552) (lf 1925315) (lf 1925315)) (node (lf 1040503) (lf 846773490995847216) (lf 1040503) (lf 1040503))) (node (node (lf 1269787) (lf 1026913083346157608) (lf 9445777885523826507802) (lf 1269787)) (node (lf 134702859460773) (lf 7084306415907579953182) (lf 134702859460773) (lf 134702859460773)) (node (lf 7181492323) (lf 806221308240166920) (lf 7181492323) (lf 7181492323)) (node (lf 70927023841401) (lf 6493893499862860808200) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 123158188507292) (lf 107214866874426) (lf 8707755018878469062716) (lf 123158188507292)) (node (lf 33539064504365) (lf 6862999537914772619308) (lf 33539064504365) (lf 33539064504365)) (node (lf 108807751456828358694338600) (lf 1112516660705427468) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3326235) (lf 6051171644292049518604) (lf 3326235) (lf 3326235)))) (node (node (node (lf 11208302727) (lf 3318163) (lf 8707556835206096961550) (lf 11208302727)) (node (lf 8560081976655523119240) (lf 7379400274593406222360) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 12953526449) (lf 123159530913850) (lf 12953526449) (lf 12953526449)) (node (lf 62129722695729) (lf 1044933530176258074) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10134659219) (lf 783712106397941788) (lf 8781442893991406600212) (lf 10134659219)) (node (lf 8781505959783715618958) (lf 6862999529118679597084) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 15034056904) (lf 136354475966584) (lf 15034056904) (lf 15034056904)) (node (lf 1153058410315284664) (lf 1044938479656304700) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1286173) (lf 1026915282369413164) (lf 8560136017098110894116) (lf 1286173)) (node (lf 1515671) (lf 8412490009113151242280) (lf 1515671) (lf 1515671)) (node (lf 134706081112293) (lf 98415417835528) (lf 134706081112293) (lf 134706081112293)) (node (lf 141304358772929) (lf 9445399573259522048008) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 88255274414891845003001860) (lf 1135014321366990912) (lf 9445795942803289505896) (lf 88255274414891845003001860)) (node (lf 95507501207548606221221916) (lf 9150449846254446313516) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 1117020816129196200) (lf 738668407637180430) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3244331) (lf 8707529812508821061644) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1106053) (lf 3277117) (lf 792710503452721164) (lf 1106053)) (node (lf 8412526037914533249156) (lf 138552693317756) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 139100905906333) (lf 123156845953068) (lf 139100905906333) (lf 139100905906333)) (node (lf 68726792478765) (lf 1062927584633184270) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 110512261243017) (lf 3309935) (lf 8560081961807954444302) (lf 110512261243017)) (node (lf 59926403964941) (lf 954868684319883288) (lf 59926403964941) (lf 59926403964941)) (node (lf 963880284776317062) (lf 123158188130368) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 2023603) (lf 1044933530847346724) (lf 2023603) (lf 2023603))) (node (node (lf 117110136348821) (lf 783713205909569566) (lf 7305649328194964455450) (lf 117110136348821)) (node (lf 97318524526761) (lf 8486403079600620503068) (lf 97318524526761) (lf 97318524526761)) (node (lf 712775) (lf 138553498501232) (lf 712775) (lf 712775)) (node (lf 8389615725) (lf 1062977067421630568) (lf 8389615725) (lf 8389615725))) (node (node (lf 12684861581) (lf 95666840666158) (lf 1062952873400696874) (lf 12684861581)) (node (lf 8120639529) (lf 9298023796645367906344) (lf 8120639529) (lf 8120639529)) (node (lf 131407143297191) (lf 1071931486091722760) (lf 131407143297191) (lf 131407143297191)) (node (lf 3211529) (lf 891787497708011528) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1089541) (lf 3342661) (lf 8781496932788888633356) (lf 1089541)) (node (lf 8486285992611741450374) (lf 1035953271707844708) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8523341855) (lf 954873083842854958) (lf 8523341855) (lf 8523341855)) (node (lf 1135037413930598572) (lf 806241100255068180) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 9887652997285959254020) (lf 3539321) (lf 8781713106670514438158) (lf 9887652997285959254020)) (node (lf 130304812916909) (lf 1026904285441196056) (lf 130304812916909) (lf 130304812916909)) (node (lf 13490512009) (lf 1117009269243183176) (lf 13490512009) (lf 13490512009)) (node (lf 16712114405) (lf 108863664209962) (lf 16712114405) (lf 16712114405))) (node (node (lf 7895918115861830975622) (lf 1144021518340046878) (lf 9445525683944693301274) (lf 7895918115861830975622)) (node (lf 1532083) (lf 9150611967044938924060) (lf 1532083) (lf 1532083)) (node (lf 2850940) (lf 135799215906830) (lf 2850940) (lf 2850940)) (node (lf 1153060609204256956) (lf 630578717441228808) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 10671595673) (lf 107214464221236) (lf 9445579739234849751088) (lf 10671595673)) (node (lf 94905178124558541550665754) (lf 8486529186987256873000) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 57731273269289) (lf 98415686270988) (lf 57731273269289) (lf 57731273269289)) (node (lf 3178773) (lf 8560181037701221892104) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11074183301) (lf 3227993) (lf 6936642382528994508814) (lf 11074183301)) (node (lf 101716705222821) (lf 136352529055856) (lf 101716705222821) (lf 101716705222821)) (node (lf 11806492703664705601584) (lf 9371783757939645825076) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 140203773452463) (lf 806234503587856410) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 95667109314694) (lf 116561320017944) (lf 9445471637450629873684) (lf 95667109314694)) (node (lf 61026049810447) (lf 6862963500321660567580) (lf 61026049810447) (lf 61026049810447)) (node (lf 1053962173263921290) (lf 1144024264971518024) (lf 1053962173263921290) (lf 1053962173263921290)) (node (lf 2089207) (lf 891811144321777712) (lf 2089207) (lf 2089207))) (node (node (lf 10404098780955983101962) (lf 92368305782824) (lf 846766893926006820) (lf 10404098780955983101962)) (node (lf 9002857885867424759972) (lf 1008900885134540830) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15504007331) (lf 806222407751811080) (lf 15504007331) (lf 15504007331)) (node (lf 70927023808577) (lf 8707502788712033533960) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 2885984291) (lf 1135014320964337722) (lf 8781695117560772362300) (lf 2885984291)) (node (lf 68723570860077) (lf 810742498443296812) (lf 68723570860077) (lf 68723570860077)) (node (lf 128108608659657) (lf 1112518859728715788) (lf 128108608659657) (lf 128108608659657)) (node (lf 3178789) (lf 7305550241306580729868) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13355835527) (lf 3424613) (lf 6493992582353198022670) (lf 13355835527)) (node (lf 32438747504683) (lf 6862900447727854010392) (lf 32438747504683) (lf 32438747504683)) (node (lf 9445602264933595545776) (lf 9150620990736868098106) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 13577380161132323242032) (lf 1062934182441615386) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 14161207443) (lf 900805696709787676) (lf 8707709960891962720276) (lf 14161207443)) (node (lf 35737416622121) (lf 810733702350274588) (lf 35737416622121) (lf 35737416622121)) (node (lf 185823237136402) (lf 1135032464651026532) (lf 185823237136402) (lf 185823237136402)) (node (lf 8523849851) (lf 1071960072789655603) (lf 8523849851) (lf 8523849851))) (node (node (lf 33537051025421) (lf 1116987274916986924) (lf 8707755005684329529380) (lf 33537051025421)) (node (lf 1466519) (lf 6641611585233067819048) (lf 1466519) (lf 1466519)) (node (lf 1099008067021611234) (lf 792708309194244104) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 141303956119745) (lf 6936669400828223897608) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 99517145063587) (lf 116561655914568) (lf 99517145063587) (lf 99517145063587)) (node (lf 106115557187765) (lf 8412616112101741101100) (lf 106115557187765) (lf 106115557187765)) (node (lf 7315742819) (lf 98415820488718) (lf 7315742819) (lf 7315742819)) (node (lf 3457325) (lf 693631311247785996) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1597573) (lf 3375425) (lf 1062926485121482764) (lf 1597573)) (node (lf 3154452519) (lf 123159664746582) (lf 3154452519) (lf 3154452519)) (node (lf 9298023808194401632412) (lf 9150611975841031946284) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 68726792429613) (lf 1071934784022142990) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 900812294652502150) (lf 3482023) (lf 7305757407988951777294) (lf 900812294652502150)) (node (lf 33538393350157) (lf 954873082366459928) (lf 33538393350157) (lf 33538393350157)) (node (lf 1646665) (lf 1026926275673751616) (lf 1646665) (lf 1646665)) (node (lf 1859795) (lf 1112518861339328548) (lf 1859795) (lf 1859795))) (node (node (lf 7822230218758660702340) (lf 116561320067102) (lf 9445471640749164757018) (lf 7822230218758660702340)) (node (lf 864788446912544936) (lf 9371846795140289593372) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1108003719927611542) (lf 1144052858850623612) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8389566573) (lf 1112519965414375528) (lf 8389566573) (lf 8389566573))) (node (node (lf 2080595983) (lf 1135002772938129454) (lf 1062958370958917674) (lf 2080595983)) (node (lf 12416622745) (lf 8486403086197690269736) (lf 12416622745) (lf 12416622745)) (node (lf 9076870068535266164902) (lf 1153057303420731400) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3178765) (lf 1152996279987814408) (lf 3178765) (lf 3178765)))) (node (node (node (lf 73733) (lf 3260743) (lf 8781541968785162420236) (lf 73733)) (node (lf 57727112224777) (lf 1117018065000661092) (lf 57727112224777) (lf 57727112224777)) (node (lf 17114341567) (lf 123159530815534) (lf 17114341567) (lf 17114341567)) (node (lf 1135037413527748780) (lf 891794094777851924) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 918828892453707914) (lf 3416479) (lf 6936669407425293664276) (lf 918828892453707914)) (node (lf 130303739076749) (lf 8412426952121298173980) (lf 130303739076749) (lf 130303739076749)) (node (lf 876623) (lf 9371909869724328706120) (lf 876623) (lf 876623)) (node (lf 16980549845) (lf 135805256138794) (lf 16980549845) (lf 16980549845))) (node (node (lf 10268893333) (lf 878300894658461736) (lf 8781496940485470027802) (lf 10268893333)) (node (lf 33538661720085) (lf 9298194926834138529820) (lf 33538661720085) (lf 33538661720085)) (node (lf 23354900508) (lf 135801497608240) (lf 23354900508) (lf 23354900508)) (node (lf 141304358985967) (lf 8559919828922833928200) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 15100797081) (lf 1144021519816441908) (lf 9445624775231123537968) (lf 15100797081)) (node (lf 9224227824150620029082) (lf 1035920280788975656) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 66527500738633) (lf 806241099718197260) (lf 66527500738633) (lf 66527500738633)) (node (lf 3326229) (lf 8707908112678497615880) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4764803079) (lf 3244381) (lf 8781316789903305113614) (lf 4764803079)) (node (lf 128105521160357) (lf 139651063988336) (lf 128105521160357) (lf 128105521160357)) (node (lf 12953575601) (lf 9298059832039456702516) (lf 12953575601) (lf 12953575601)) (node (lf 139654017630382) (lf 792718200235491354) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 3288457229) (lf 107212585173016) (lf 1044916484390076436) (lf 3288457229)) (node (lf 131404458762415) (lf 774704905331245084) (lf 131404458762415) (lf 131404458762415)) (node (lf 647239) (lf 123159665344598) (lf 647239) (lf 647239)) (node (lf 8121131113) (lf 1062946276330856496) (lf 8121131113) (lf 8121131113))) (node (node (lf 102815008792731) (lf 1135014319756378152) (lf 1071946878649974820) (lf 102815008792731)) (node (lf 466995) (lf 8412616104405159706654) (lf 466995) (lf 466995)) (node (lf 7315726437) (lf 806225706286743560) (lf 7315726437) (lf 7315726437)) (node (lf 70926889525313) (lf 6051198663690790535176) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 1351717) (lf 1026926277485690944) (lf 9445804925813288452156) (lf 1351717)) (node (lf 68723839311925) (lf 8412553061706957799468) (lf 68723839311925) (lf 68723839311925)) (node (lf 128108608430249) (lf 1112519959240359948) (lf 128108608430249) (lf 128108608430249)) (node (lf 3326245) (lf 9445372553860781031436) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1122313) (lf 3424615) (lf 8707601871202370748430) (lf 1122313)) (node (lf 90068884532266470469812234) (lf 8412471985918548705304) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 21744091208) (lf 954873085050814528) (lf 21744091208) (lf 21744091208)) (node (lf 958563) (lf 1112519960179884058) (lf 958563) (lf 958563))) (node (node (lf 10182728842672787832836) (lf 963856091493089308) (lf 8707754996888236507156) (lf 10182728842672787832836)) (node (lf 62126769446959) (lf 954865386053386268) (lf 62126769446959) (lf 62126769446959)) (node (lf 14698602707) (lf 138552693194864) (lf 14698602707) (lf 14698602707)) (node (lf 8523833403) (lf 1153024870713393212) (lf 8523833403) (lf 8523833403))) (node (node (lf 1946329101) (lf 1144008872681259052) (lf 9445777891021384646692) (lf 1946329101)) (node (lf 1368215) (lf 783718701655769128) (lf 1368215) (lf 1368215)) (node (lf 1099008066820260004) (lf 1112492471180820488) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 1157564759124213952) (lf 8781343808202534502408) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 125906229436579) (lf 1117002671837872200) (lf 125906229436579) (lf 125906229436579)) (node (lf 139100906021045) (lf 963886880033259564) (lf 139100906021045) (lf 139100906021045)) (node (lf 7449960491) (lf 792711607729127438) (lf 7449960491) (lf 7449960491)) (node (lf 3473717) (lf 8559982881516640485388) (lf 3473717) (lf 3473717)))))) (node (node (node (node (node (lf 286725) (lf 3522871) (lf 6493992581253686394892) (lf 286725)) (node (lf 99517413499013) (lf 125358553784420) (lf 99517413499013) (lf 99517413499013)) (node (lf 106115557138589) (lf 1135023665873649708) (lf 106115557138589) (lf 106115557138589)) (node (lf 16846282987) (lf 891790796242968590) (lf 16846282987) (lf 16846282987))) (node (node (lf 4899282953) (lf 3309933) (lf 891790796242894862) (lf 4899282953)) (node (lf 26941055131661) (lf 8412490000317058220056) (lf 26941055131661) (lf 26941055131661)) (node (lf 1630279) (lf 123159530963008) (lf 1630279) (lf 1630279)) (node (lf 2056437) (lf 792723697793630244) (lf 2056437) (lf 2056437))) (node (node (lf 99516071190675) (lf 1116978478823964700) (lf 9445777882225291624468) (lf 99516071190675)) (node (lf 4362477613) (lf 1008911880116764700) (lf 4362477613) (lf 4362477613)) (node (lf 14295908500) (lf 9150621006130030886998) (lf 14295908500) (lf 14295908500)) (node (lf 17114816747) (lf 1062958370958917683) (lf 17114816747) (lf 17114816747))) (node (node (lf 10537361549) (lf 116559910625326) (lf 891809487940616234) (lf 10537361549)) (node (lf 4362543157) (lf 8486340035802906968104) (lf 4362543157) (lf 4362543157)) (node (lf 108203214782563847118798886) (lf 1112516660436992008) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3260675) (lf 7305649318299359805448) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1204363) (lf 3522881) (lf 8560081960708442816524) (lf 1204363)) (node (lf 11342766215) (lf 125359359549540) (lf 11342766215) (lf 11342766215)) (node (lf 4362592303) (lf 1144008871808729132) (lf 4362592303) (lf 4362592303)) (node (lf 13429788193594314358828) (lf 806229005626982420) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 221195) (lf 3539315) (lf 8560181040999756775438) (lf 221195)) (node (lf 59926403915789) (lf 1026937273474383896) (lf 59926403915789) (lf 59926403915789)) (node (lf 4899528713) (lf 9298276011418640646208) (lf 4899528713) (lf 4899528713)) (node (lf 8389599349) (lf 96760446189610) (lf 8389599349) (lf 8389599349))) (node (node (lf 10268893331) (lf 86870747643934) (lf 1071941381091835930) (lf 10268893331)) (node (lf 105564995944616) (lf 1117009266290393116) (lf 105564995944616) (lf 105564995944616)) (node (lf 8120770585) (lf 9298276031209849946212) (lf 8120770585) (lf 8120770585)) (node (lf 141304224719085) (lf 1112519965682810988) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10671579279) (lf 878307492533633076) (lf 1153049056546455594) (lf 10671579279)) (node (lf 12416524441) (lf 123159530766376) (lf 12416524441) (lf 12416524441)) (node (lf 57731273498697) (lf 806225706555179020) (lf 57731273498697) (lf 57731273498697)) (node (lf 3326221) (lf 8781442887394336833544) (lf 3326221) (lf 3326221)))) (node (node (node (lf 172037) (lf 3244363) (lf 8781713105571002810380) (lf 172037)) (node (lf 89464347826477860678565896) (lf 126453166243942) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 17114325167) (lf 7084387492795500675124) (lf 17114325167) (lf 17114325167)) (node (lf 69826572574767) (lf 1062947928283119636) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 3154370575) (lf 3473791) (lf 738671705568083988) (lf 3154370575)) (node (lf 1062952877965025420) (lf 1008898685977034780) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1925325) (lf 9298185943824139583560) (lf 1925325) (lf 1925325)) (node (lf 9298276040562678857908) (lf 135805658841130) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 101715094446217) (lf 900827139132686376) (lf 9445624763136495632410) (lf 101715094446217)) (node (lf 103916265447573) (lf 9298275991627431346204) (lf 103916265447573) (lf 103916265447573)) (node (lf 2105569) (lf 135805658841139) (lf 2105569) (lf 2105569)) (node (lf 1153061708850118846) (lf 5682236760618164142088) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 15101075609) (lf 1026927929907249210) (lf 9445795912016963928112) (lf 15101075609)) (node (lf 35738222026797) (lf 954858790057263148) (lf 35738222026797) (lf 35738222026797)) (node (lf 62129453998121) (lf 891811141905858572) (lf 62129453998121) (lf 62129453998121)) (node (lf 3244315) (lf 9445804897225986129928) (lf 3244315) (lf 3244315)))) (node (node (node (lf 4765048839) (lf 3211615) (lf 6936669404126758780942) (lf 4765048839)) (node (lf 128105521160329) (lf 1144052853146370172) (lf 128105521160329) (lf 128105521160329)) (node (lf 12953559217) (lf 900822187572265018) (lf 12953559217) (lf 12953559217)) (node (lf 62129856913457) (lf 891811142845382682) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 149536802701320) (lf 711654512359882780) (lf 7305703368091958116372) (lf 149536802701320)) (node (lf 1071961176731410598) (lf 8412499009715336232988) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 7449731087) (lf 1144031967324389462) (lf 7449731087) (lf 7449731087)) (node (lf 141303956185273) (lf 1153057306105086000) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 8043618172539944263818) (lf 900827139401121836) (lf 8707655926492527198244) (lf 8043618172539944263818)) (node (lf 1515699) (lf 6862963506918730334248) (lf 1515699) (lf 1515699)) (node (lf 130307766132963) (lf 806234502379896840) (lf 130307766132963) (lf 130307766132963)) (node (lf 141304359002305) (lf 8559955857719852957704) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 55528894341157) (lf 1116998270033264704) (lf 9445795924111591833670) (lf 55528894341157)) (node (lf 68723570810925) (lf 954868685662060588) (lf 68723570810925) (lf 68723570810925)) (node (lf 1117020816129425608) (lf 1112470481350590478) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3522857) (lf 6936642381429482881036) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 286731) (lf 3506491) (lf 8707601870102859120652) (lf 286731)) (node (lf 6641602578041397330052) (lf 14228676720) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 103915996946589) (lf 963864885774172204) (lf 103915996946589) (lf 103915996946589)) (node (lf 62129722712109) (lf 1044933529370951694) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 110512261111943) (lf 3244399) (lf 1152999578522697742) (lf 110512261111943)) (node (lf 59926403964965) (lf 8412526029114077249560) (lf 59926403964965) (lf 59926403964965)) (node (lf 127008023060679) (lf 1135023667215827008) (lf 127008023060679) (lf 127008023060679)) (node (lf 2056439) (lf 891802890870874148) (lf 2056439) (lf 2056439))) (node (node (lf 117108257235077) (lf 756691608145297438) (lf 738675004102967322) (lf 117108257235077)) (node (lf 62126769446953) (lf 9371810766343270563868) (lf 62126769446953) (lf 62126769446953)) (node (lf 16376307860) (lf 125359358869604) (lf 16376307860) (lf 16376307860)) (node (lf 16846119099) (lf 1071965574978715718) (lf 16846119099) (lf 16846119099))) (node (node (lf 103914386186381) (lf 1026927929101942830) (lf 1153018270220419114) (lf 103914386186381)) (node (lf 4362543145) (lf 8412580081105698816040) (lf 4362543145) (lf 4362543145)) (node (lf 131407277777063) (lf 1112518859460280328) (lf 131407277777063) (lf 131407277777063)) (node (lf 3514795) (lf 9445471630853560107016) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597587) (lf 3227973) (lf 7305757406889440149516) (lf 1597587)) (node (lf 11745419399) (lf 138553499082876) (lf 11745419399) (lf 11745419399)) (node (lf 4228341791) (lf 8412526041208705155118) (lf 4228341791) (lf 4228341791)) (node (lf 139104127590605) (lf 81367283351572) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1269899) (lf 3424633) (lf 8707908115977032499214) (lf 1269899)) (node (lf 97318390243469) (lf 1135023664531472408) (lf 97318390243469) (lf 97318390243469)) (node (lf 7047028745) (lf 123159531028552) (lf 7047028745) (lf 7047028745)) (node (lf 8389566517) (lf 103366105989162) (lf 8389566517) (lf 8389566517))) (node (node (lf 14429642899) (lf 1134993976845107230) (lf 8560081968405024210970) (lf 14429642899)) (node (lf 417827) (lf 9150548916650155622428) (lf 417827) (lf 417827)) (node (lf 14698569883) (lf 1144052852273938544) (lf 14698569883) (lf 14698569883)) (node (lf 1153060609606975676) (lf 5460866824533992112136) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 87421577519247) (lf 1026919680415924276) (lf 8560136023695180660784) (lf 87421577519247)) (node (lf 1531963) (lf 1135023665605214248) (lf 1531963) (lf 1531963)) (node (lf 62129454243881) (lf 806234502648332300) (lf 62129454243881) (lf 62129454243881)) (node (lf 3457297) (lf 8707709954294892953608) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11074084997) (lf 3162451) (lf 6051198666989325418510) (lf 11074084997)) (node (lf 97318121824393) (lf 1135033563021803622) (lf 97318121824393) (lf 97318121824393)) (node (lf 11806208975238779568176) (lf 837768494254080052) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 110621361578709332567638062) (lf 1153019920830693396) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 96217938911367) (lf 878288798956634136) (lf 8560027921910960783380) (lf 96217938911367)) (node (lf 26941189349391) (lf 9150341751067296202780) (lf 26941189349391) (lf 26941189349391)) (node (lf 1925339) (lf 9371981927318366765128) (lf 1925339) (lf 1925339)) (node (lf 974951) (lf 846775148047990832) (lf 974951) (lf 974951))) (node (node (lf 32437673631771) (lf 1026927928699289640) (lf 8781713113267584204826) (lf 32437673631771)) (node (lf 134702859460757) (lf 9297915704756752678942) (lf 134702859460757) (lf 134702859460757)) (node (lf 15504023779) (lf 630578722608611336) (lf 15504023779) (lf 15504023779)) (node (lf 70927023841393) (lf 6936615357632695353352) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 123158188507288) (lf 1116994971498381370) (lf 8781541995173441486908) (lf 123158188507288)) (node (lf 33539064504349) (lf 7084360466799689891884) (lf 33539064504349) (lf 33539064504349)) (node (lf 108807751488355205487591464) (lf 1062926485121556492) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3490077) (lf 639588115719241740) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13355786375) (lf 3342687) (lf 8781343811501069385742) (lf 13355786375)) (node (lf 8560118005452542083208) (lf 954848893110288408) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 141300197695665) (lf 1135023666813173818) (lf 141300197695665) (lf 141300197695665)) (node (lf 70926084186161) (lf 1112516661644951578) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 10403094675) (lf 810733704162213916) (lf 9445525680646158417940) (lf 10403094675)) (node (lf 1071961176664227982) (lf 7084360458003596869660) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1671368) (lf 138553499222140) (lf 1671368) (lf 1671368)) (node (lf 1121531563521933496) (lf 1112516663926652988) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 15944730714125) (lf 1026927928967725100) (lf 8707709969688055742500) (lf 15944730714125)) (node (lf 2023609) (lf 8486276985408123666472) (lf 2023609) (lf 2023609)) (node (lf 130307766132901) (lf 135798813179912) (lf 130307766132901) (lf 130307766132901)) (node (lf 141304224751841) (lf 6051225685288554807304) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 88255274414894044026257412) (lf 1144019867797536832) (lf 9445804950002544263272) (lf 88255274414894044026257412)) (node (lf 95509714830349899919622172) (lf 9298023798844391161900) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 1117020815994978472) (lf 806234502782550030) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3260715) (lf 8781316788803793485836) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 1138821) (lf 3309885) (lf 846753699786473484) (lf 1138821)) (node (lf 8412526040113556504708) (lf 138552693776508) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7084401006900703232156) (lf 1144037462198173740) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 68727060930661) (lf 1062947927880466446) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 756688309476966532) (lf 3342703) (lf 8707655914397899292686) (lf 756688309476966532)) (node (lf 33538393350181) (lf 8412580072309605793816) (lf 33538393350181) (lf 33538393350181)) (node (lf 1035937878814244998) (lf 1117015865776078912) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 2056419) (lf 1112516662316040228) (lf 2056419) (lf 2056419))) (node (node (lf 6641530511650192507012) (lf 878297595452440606) (lf 8560027925209495666714) (lf 6641530511650192507012)) (node (lf 106114751783085) (lf 900805694897848348) (lf 106114751783085) (lf 106114751783085)) (node (lf 118211661586583) (lf 139653010145392) (lf 118211661586583) (lf 118211661586583)) (node (lf 8658067565) (lf 1112518865902731368) (lf 8658067565) (lf 8658067565))) (node (node (lf 103914386137229) (lf 107214061568046) (lf 1071960072789655594) (lf 103914386137229)) (node (lf 8120639513) (lf 9371810772940340330536) (lf 8120639513) (lf 8120639513)) (node (lf 9076870068535266394310) (lf 1112519958971924488) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3227913) (lf 1044909887320309768) (lf 3227913) (lf 3227913)))) (node (node (node (lf 872488965) (lf 3162439) (lf 9445579719443640451084) (lf 872488965)) (node (lf 1384489) (lf 125353654616164) (lf 1384489) (lf 1384489)) (node (lf 12953575611) (lf 8412616113201252728878) (lf 12953575611) (lf 12953575611)) (node (lf 1067481769849749676) (lf 846758097833058324) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 774704907278172292) (lf 3187075) (lf 9445804900524521013262) (lf 774704907278172292)) (node (lf 130304007577741) (lf 1035911484695953432) (lf 130304007577741) (lf 130304007577741)) (node (lf 128106595147913) (lf 1135023667752697928) (lf 128106595147913) (lf 128106595147913)) (node (lf 16712114389) (lf 135802974158890) (lf 16712114389) (lf 16712114389))) (node (node (lf 1253401) (lf 774711504212951080) (lf 7305757414586021543962) (lf 1253401)) (node (lf 1466531) (lf 9371972895929856196636) (lf 1466531) (lf 1466531)) (node (lf 2850844) (lf 135800021213210) (lf 2850844) (lf 2850844)) (node (lf 2089087) (lf 6493884492663606050824) (lf 2089087) (lf 2089087))) (node (node (lf 12953313437) (lf 1116999922052169780) (lf 8560181059691454447664) (lf 12953313437)) (node (lf 105016045559963) (lf 1026913081534218280) (lf 105016045559963) (lf 105016045559963)) (node (lf 66528037642341) (lf 76973800243212) (lf 66528037642341) (lf 66528037642341)) (node (lf 3195157) (lf 8707754990291166740488) (lf 3195157) (lf 3195157)))) (node (node (node (lf 738671712145571973) (lf 3277145) (lf 7305577264003856629774) (lf 738671712145571973)) (node (lf 97318121808009) (lf 138547794247792) (lf 97318121808009) (lf 97318121808009)) (node (lf 11806492703664705568816) (lf 8412580087702768582708) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 139654017663206) (lf 1112479278249050138) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 95668115988618) (lf 123155503996952) (lf 792714901499232276) (lf 95668115988618)) (node (lf 97318524477583) (lf 7084324429206577840156) (lf 97318524477583) (lf 97318524477583)) (node (lf 1941709) (lf 9298276015816687157320) (lf 1941709) (lf 1941709)) (node (lf 2023655) (lf 1112497971423395888) (lf 2023655) (lf 2023655))) (node (node (lf 10404224882845128286218) (lf 107213658914856) (lf 891802890870800420) (lf 10404224882845128286218)) (node (lf 9002857885867424759956) (lf 774706004842872862) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15772442787) (lf 639585921863368712) (lf 15772442787) (lf 15772442787)) (node (lf 70927023743041) (lf 8781289765007005958152) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 11208532131) (lf 116561118584896) (lf 9445777904215524180028) (lf 11208532131)) (node (lf 68723570860061) (lf 9297969755648862617644) (lf 68723570860061) (lf 68723570860061)) (node (lf 128108608659625) (lf 1071933684510515212) (lf 128108608659625) (lf 128108608659625)) (node (lf 3227941) (lf 8559928838321111941132) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13355901063) (lf 3457381) (lf 6936714440123032567822) (lf 13355901063)) (node (lf 90067113590792198824411146) (lf 9297870665461944008728) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1630403) (lf 1116994970223247418) (lf 1630403) (lf 1630403)) (node (lf 13577380161132323209264) (lf 1112518860668239898) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 7748434236364146507923) (lf 900827138327379996) (lf 8781496937186935144468) (lf 7748434236364146507923)) (node (lf 3288719401) (lf 9297969746852769595420) (lf 3288719401) (lf 3288719401)) (node (lf 14430150867) (lf 1144039663905783908) (lf 14430150867) (lf 14430150867)) (node (lf 8389615723) (lf 1071960077420576828) (lf 8389615723) (lf 8389615723))) (node (node (lf 1946378253) (lf 1116999921515298860) (lf 8781541981979301953572) (lf 1946378253)) (node (lf 1564839) (lf 7084333443002902364200) (lf 1564839) (lf 1564839)) (node (lf 9003074085041039229092) (lf 1112485874110955528) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 1157564759124410592) (lf 7305604282303086018568) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 125905424130211) (lf 1026930679290298440) (lf 125905424130211) (lf 125905424130211)) (node (lf 106115557187757) (lf 900814490990870572) (lf 106115557187757) (lf 106115557187757)) (node (lf 7315742763) (lf 135799215833102) (lf 7315742763) (lf 7315742763)) (node (lf 3375413) (lf 6493947545257412608012) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1138823) (lf 3408193) (lf 1071933684510441484) (lf 1138823)) (node (lf 6912548903) (lf 123159665205334) (lf 6912548903) (lf 6912548903)) (node (lf 9298010295745849426076) (lf 1035922479812231212) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 13429788193594314408036) (lf 1071955127135223822) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 900812294652502148) (lf 3539313) (lf 8560136005003482988558) (lf 900812294652502148)) (node (lf 59927477755949) (lf 900803495874592792) (lf 59927477755949) (lf 59927477755949)) (node (lf 598087) (lf 9150611986836148224064) (lf 598087) (lf 598087)) (node (lf 1859763) (lf 1071946878650048548) (lf 1859763) (lf 1859763))) (node (node (lf 7822230220957683957892) (lf 963857191004717086) (lf 792718200034115610) (lf 7822230220957683957892)) (node (lf 864788446912544936) (lf 123159530668060) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 135254360244374) (lf 1035953266137808996) (lf 135254360244374) (lf 135254360244374)) (node (lf 8389500989) (lf 1153049059969204328) (lf 8389500989) (lf 8389500989))) (node (node (lf 2080563215) (lf 1135014320159031342) (lf 1071965570347876394) (lf 2080563215)) (node (lf 16711622837) (lf 900812291967615016) (lf 16711622837) (lf 16711622837)) (node (lf 9076870067985174806694) (lf 639588116323221516) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3195149) (lf 6936768480020026228744) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1409392645) (lf 3293511) (lf 9445624755439914237964) (lf 1409392645)) (node (lf 57727649128457) (lf 1135032459752079460) (lf 57727649128457) (lf 57727649128457)) (node (lf 12819325103) (lf 116559910404142) (lf 12819325103) (lf 12819325103)) (node (lf 1957999) (lf 1044916484390150164) (lf 1957999) (lf 1957999))) (node (node (lf 7527046286980775231620) (lf 3539325) (lf 7305604288900155785236) (lf 7527046286980775231620)) (node (lf 130304812884109) (lf 6420223628153316507676) (lf 130304812884109) (lf 130304812884109)) (node (lf 647179) (lf 1144037464077221960) (lf 647179) (lf 647179)) (node (lf 16980549813) (lf 129754385449002) (lf 16980549813) (lf 16980549813))) (node (node (lf 84122774184073) (lf 837761898996252712) (lf 9445579727140221845530) (lf 84122774184073)) (node (lf 93091568025198314593337380) (lf 9371981903129110954012) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8523538463) (lf 135802302988339) (lf 8523538463) (lf 8523538463)) (node (lf 140204578824383) (lf 8707493781512778776584) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 15101075615) (lf 864793392365174842) (lf 8707908134668730171440) (lf 15101075615)) (node (lf 1126003273486450842) (lf 9150620980841263448104) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 66527500738601) (lf 792710508217499660) (lf 66527500738601) (lf 66527500738601)) (node (lf 3424537) (lf 8781695088973470040072) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1543626759) (lf 3277149) (lf 9445399576558056931342) (lf 1543626759)) (node (lf 128104447385737) (lf 1135043454868357240) (lf 128104447385737) (lf 128104447385737)) (node (lf 141300197744817) (lf 9371846808334429126708) (lf 141300197744817) (lf 141300197744817)) (node (lf 62129856946281) (lf 806241100657721370) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3288457225) (lf 1116999920173121560) (lf 1062930883167993876) (lf 3288457225)) (node (lf 131403519221903) (lf 9150359765465805717532) (lf 131403519221903) (lf 131403519221903)) (node (lf 7449731143) (lf 1026938377012543574) (lf 7449731143) (lf 7449731143)) (node (lf 8658034793) (lf 1062947930162167856) (lf 8658034793) (lf 8658034793))) (node (node (lf 120407194837147) (lf 1144021519011135528) (lf 1153011673150603300) (lf 120407194837147)) (node (lf 516153) (lf 9371846796239801221150) (lf 516153) (lf 516153)) (node (lf 59930430971941) (lf 666607519627640840) (lf 59930430971941) (lf 59930430971941)) (node (lf 70926621089857) (lf 666607514460258312) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 29139809902627) (lf 1026927930309902400) (lf 8707908146763358076998) (lf 29139809902627)) (node (lf 35738221912093) (lf 837764096207568940) (lf 35738221912093) (lf 35738221912093)) (node (lf 136904835899593) (lf 1153019920293822476) (lf 136904835899593) (lf 136904835899593)) (node (lf 3375401) (lf 5682263784414951669772) (lf 3375401) (lf 3375401)))) (node (node (node (lf 1677795335) (lf 3309929) (lf 8781388847497343172622) (lf 1677795335)) (node (lf 90068884532267569981440010) (lf 8486258962213521129496) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 21743861764) (lf 900825486107148352) (lf 21743861764) (lf 21743861764)) (node (lf 958515) (lf 1153019921233346586) (lf 958515) (lf 958515))) (node (node (lf 10182836931263069331474) (lf 123155772432412) (lf 8781541973183208931348) (lf 10182836931263069331474)) (node (lf 7583703087) (lf 1008908581581832220) (lf 7583703087) (lf 7583703087)) (node (lf 14430134419) (lf 139652204839024) (lf 14430134419) (lf 14430134419)) (node (lf 17114833147) (lf 1153057306910392380) (lf 17114833147) (lf 17114833147))) (node (node (lf 4093878293) (lf 1144021519279570988) (lf 8781713118765142343716) (lf 4093878293)) (node (lf 2023591) (lf 8412526037910170271784) (lf 2023591) (lf 2023591)) (node (lf 1099008067021611172) (lf 891787497708085256) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 1157564758855778496) (lf 9445426594857286320136) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 99517413531813) (lf 1135017070347386952) (lf 99517413531813) (lf 99517413531813)) (node (lf 103916399599773) (lf 123159530799148) (lf 103916399599773) (lf 103916399599773)) (node (lf 16040960235) (lf 1112485874513608718) (lf 16040960235) (lf 16040960235)) (node (lf 3506485) (lf 8707556834106585333772) (lf 3506485) (lf 3506485)))))))
set_option maxRecDepth 524288 in
private def p41817 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x71427851c985ca08c432b4ee7a5c22302531c6d32465296e1d59232923f18cc1624919893a13ba488c74d0eb2296a487ca630e9e294a1dac32d029e0ed245fc32d076922be2f284ee904f23fc3a580ab25be1da448c892712561be41e586cb07261a9c2288821104e22c441488af117e1b8c39085c50b6e182c30d890f1246244410182c491ff1094215891925be24ca47ec8c3118123b636983a90dd523360ce8154905b22e441648cb91fe02b484d80af226a02ac8168ee7002e007c06d8fa91196235c0bb88cd037a111497a8096919b005c00f80ad11ce070c46680970132499c11284b512560b9429283790a3e247a46bc4c909e1232e26484f1231e02b484d88ff11ae0b548e480ab205a036c7d480af226a3b9c2698017003e05dc46588e70386025c04c9267097212d44958659124e470c2db82292576248a465c4d3002e007c0de81b9012e02644659267120e196c29292c111f9235e055902d015e44d448a88d7037205dc47648ff815a426c057819d2269235e47f81b511ad28ae0aa8a1da4221e7246bc0ad213602ac816930f1dce005c00f8099012e499c46b8a2b0a4a280c9858a1ca4cf1794933530b896a04cc98848ffa61623fa988c4f70a394c3e06d8fa8a61b1e9c40d8834a61702bc89a80ab02ee40b2984c827105222fa3fdc8b10ff52026461880892fb1114172497592ea25f2983c3fd252525d64b2875512e94c16114859aa60702cc0a78fdea60310e497c52ff8c8e190c4c852fd8ace1a8a97dd2cf06814ad636983a925694be6112831905c94bde36985e10dd54bd611282e4a5e7089417752f18d321cba977c4470cb14bb635f8358a5d715c410a52e9830243ca96fc44325bd0d06195834094331b5437f874093af28643aa89d6a5cf23cc3af8902a5cb02bc055817d02e63cc2971c33308120e6435f8356a5c3230c4554a5794ae1d6c3ac89e294af295c3af89ea8fcb22743f252df815e4b7619a870b078126764858759120526564ca875913394b6e41092d9916222ba96bc9d30eb2272a96ac6bb0e5d4b4e10a82c886b70ccc1ad52c5815e0cd496252d18fca227445952cf8ff222b2966c6970e594b0622492c0a59705dc85e52c98d7e1cba3c8c791104d4b1e2a785748f7f22c43df52c5886e0ee2961c0af01563de40bb8f3ca58302bc05692bf826606ca95ec6d30d720e7c37552bb8a9e166a95cc81f0ff322f43fc48018e161d123c9c79310020d9295bc8210fc722c43f14879918621e295ac6b30dd5226e44e889aa5671a6c1c152b18d860d62957c6d5088e1d143a3869b255b0b641c152ab8dfe1cb415a872e8f8304d41c1478f8f1e1f02954c3350daa1c2c351435586660d521acc33306b14a9e0558029002e08541098411058d4a7e055929f254b4a8c8c582a720294a8e146828f20514a8652f8a630ea2279a8c2c2a923090ece19683b2a53f02ac8a9d167200e0a548a9529d852a17dc311529b8dfe1d0a175c2eb25363cfc1478f34a5370bac1539299851a3e62175c0ab1e663e0414a8f8a85d30ba41bb82eaa52f1eec07e529583ae08d23ddc8310e6b224c3dd435386660d4a398c7350d0e1cc2949c3350e0a0efa948c6d9025613dc28d528f8da61ad4930528d866a0ee2943c6d3250d2a5e54c8a970c2e2a6a945c6bd0e654976369925ca5131b5c11685550b3115fe34386990a1115e62bc86890afd4a1e1d486b70ddd4a1664d8d170ebe346a941c36906ee09ba940cca11a561d44696527f8d8215d293ec76d087a1d1293dc3a704e149e6029920ca4ef052c93ac19124e702ac02880b888bf11bc22f838290ff49342ae85cb9066172c3c5c78b10fd49c605582bd09b6014c05d526f910620be454882ea4db0ddc23a526b874a1bc2429c82d1172214a24bc477092d49a6369926787521bc2287c55d0cd6348a139c27306f21d1a283c5070d16143a932c6870d321412931c2af017509ce36a851b0d321d02136c26d06d609ca930c3a90ddd497e1d586f0a4bb0eac377525b815a035292cc2310a9e166292bc6b50dd1495605680d301aa026c04c8133088a0e9c90352538cda492a906c0ab241909e60548278a4a322dc3f4524f837213c2926c55d007a1202925c55d0c4149263d192479126217a922c5630901490e2b1804909011fc63c587f0a483135c0188029247f17fc26a523d89ae13c291dc049090207bc91cc8330fb721b43ed47eb8bfe18da3d5c7ab0fd548de38f8624a46b17f41688278a4671acc3765231809208ec2b081eaa45f008c00d922d84ca026a915c3a904d1228645e88a0906f22dc41b52298046006c04d52278cc61882912c5f70c41488e1b287f711862002910c4d909dd487e12b809aa43b1fa445b879ca437097c04d521989ae13ba90bc4490dfe482290ac2b10c6d1ea645b87a8a42705041c15211916e1f0a3d5c8b90f55483e443886d0f49483626c80baa4171e843ebc8a90fad482636a87650e89481e36b822907050ef6221870b0779481636a8655240708c42cf5201a40234a42dd8bbea403168c2d48bc0a3ff168c2d38cd0a3fb08a42cc51fb84521774247859aa3f3168c2a485649a230e1c19581e707b20cfa686cd111a1a16ac6874d118b6e169468851f78256146a8fac26304a20e0a683c6cf0da2341a8f9c387078a1142100c5490b0d07ce0f982010065) (q (ReplayFast.packedGroup 6 0x1b5c95d527d8daa49f292bc6d324ad49ae369926aa4c31b4c93052598dae49620b3c0af02cd058e057816282d302bc0b4416b815e05aa926c4af2499126e23b849a892711dc24940d9815a03623a0c6d50e810f0619a83c0877f0cd41df47498daa1d223a1c6d50e85059605781648a0711e428140bd815602f205fc0ab017d02de05580b68ddf1b4c37746eb8da61baa374c6d30dd11d1e36a874681ef0ce407b435786660d5a2cdc6d70b35480e36b92028b3f1b5c2cf45978dae165a688c6b11a2147f636b91fc8b331b5c2cc459d8dae167224cc4770931125623b84948ab311ec2ac41db866e076a8fdc6d923f5034e05680d2817702ac05d40b9815602e28fbc6d923ed146636c85188a371b6428d451f8db2147a4e7c695139d23fe21488fea51f17849474d078d96341a9b8c64f0a8a2246448886b912621aa515c0a302de03ac51580b4a6df0e0c0a28349022d4db64168794a6d71ce469640d182864ce4130824f110e03440e453698a2a13042458845117220e29b3c2d7070522564368894a6cb1ce4327536385be1962068c887015a117418c838300e203429abc14326ad4d862369358a6bf0154109535d826e066c0e5535980d64d629adc45d05ba0c929acc06d07054d5e08c8021012d4d56240926f0c414d4e2ae90308f37206c3cd409f84ca027604e8015013d297e38f853891430d9434188a1100512fe25f8a5e843309741c142118432006c10840d5815a01cc17080d4a6a31aec399534f87320e8c08b534d89f214ca9a5c26707054d263f887ca900f0d944148806a6331df498c877e8f8b22e43e25347805a04729a2c5ef0bda153c2cf534185424d023cfc8b90f3d4d0e101826ca6830a2480b43bd866a0ef299fc53b08fe217e42f889310614cf60708f58a6771c2437653278e3e188a3f4d3270fd14ce60349337809a025a998c4bd0e3e4cc292fc6d324bd4cd626c84f087770cd41dd451d8db2147243ec8b110f94cce3738382a663483c311532f8046084a996c023041d1f4e43887d2a657009426a47b791721eda994c22505cd1ee645487b88f871f0c993c8b710554c96034925aa64701a4990c04b0135035e05680d694bf297c1d887ef0f92055a98fc46107061b9c3c0531d809e052412d809ea6371a2434b8732a6331acc39953158e0a0eea989c47b0d454c3e3f488b71021297e25f84bd14bd4b5e22382e6a543494444052678286026240ac89310291e9e40d87a690b722e442d520f910a299e923853894bf0ec413d49ef815a01a406949eb8aba15848bf49cf86e61a7c2cc49b9898e163432c45cb8b961202499c78b10651f2644987c8863b0ab418e492f90022182230c46108e20e0a495c4c30992249e19c83370065246e9078622922b08e40f448c1a40e125a443c1ab035a0e0a413c21f0401200643688868e8b04bc28d46f18daa110c40046ed8daa1d12085c33302160e741ab43b9866a0ee21a7c017004e05b44dc92d7069e0d1c0a28116869f26e41e186f1015a297c1a7874b0dda246c49788ff08aa207446188c11256209c49389330d9a1bd439d863f0c8e2452495c6f114be05b40e646eda4ce05dc05580ad033a3f421a7ca5f24ce1bc4465834f1256053c37692df137e274c3ad89ce8ddb4a8453389eb0e9a27ba1a7d2d7137205b400b80270da61bb41a786b7023d297e96b89b902da1bc4987834f26260dec52f931308924c52533c7550eb6299a989c9b925ae1bc40b6930f069e02bc05681b307024c4c52fc8cb0dda295e52b89e714be1d74529531393724b5c378816d01564c3c1a59313083a0b1405680af03660df4172834f09a6132431993190cb2153c2bd85d3262d4c6696b816d015a02bc0d9813d262a009c00b8119070249943a453178a8e1e0298ac6f10a8e1df2989c6f102da26e496b930f066602bc1e08027002e02b40d9813d24ca0462987c0af002e009c056841b022e110409e81b2a617158491d52d7a4ce02ac96b81731fc94be605780ad06da0da40d9492b923624bc3ad892aa5af05dc933c0ab015e3fdc0569065137205b43788017003e009c0be90bb01b63dcc0a180990392045c04b84b9068e0d2c135837d06ee06ca426c84d098126e64dc80ab24cd0ee622083b8a4cf05e40bb9022937302bc055930a933b10f423a49998da61bb24cac405022d239e056930091c31b4c93346f189921bc4278479791521e5a378c8e711c24b0446584d3099202bc05681c5132a37fc832871b0e2e05dc8489097133a241c23286330de215b43764995a582238447381c5038e06fc26484ef119602bc00b801f015a036c4dc89990eb224444ce892725be10f406392d725f226524ccc0af002e007c056890f120e24ac96f843d018e273c4cc92f9829e4be404b8f729373232c26984c90da60e9437884b90bbe18cc38b8fa492f3036c7d248e791c24b0446584d3099202bc0558017004e02b47fb8fd111ae07140e381bf033a1c6c38b88e7204640a40b98fe5022e101431c491585d22452470c4c911c213c405580ad1fa202bc7fb81bf033a24ba470d30f015e005c01388d7038a071c0df890b11c224bc059897907ee10144e989b9022e053c07d90baa6231b4c378530f899213c496289d3015e02ac0e281bf121624bc0a7930ba25606047fb52f58a8e13c2970c1bf09e14b062a388d6a467) (ReplayFast.packedGroup 6 0x506aa58c25905620c9aa57c0a3051a0754a56c0b50f0a1e82a55d4630a6d52a634e8608a94f0b3406b54a5827203f2a51c473064d1f763ee8888a94307540f5549fa0620a548c9549d80921fa4922549b809215849189499a4721202a4bc55d0cda4d52a4ac82d08fd524e2ff865aa8ff1b0ca3f549181da0e0a9bed37d1009523e3369374a8ef029c2fb884d0f9a1fcca3b548da47207aaa2ac28928a94ffe26f93fea917008408e5477a8ee0552a44c8011009521e0248563090952162fb8802a90749941dd548190762112a3fc20906a951f62888494a8f70b3c13b42798bee0a2413c54798bee09e2458c06f116151de0088278a8eb0e3437154738a8651c642788588f1b1e3441a8480a8df112c192546d888205a2a35c04708fd51a64398720a8cf0adc05d546585aa1eaaa31d247098151863e48012a8bf158c913545d80d24d9c45d81472671516e099851ea44f17cc91354598a2a515e23f885390a614aa9a5c253269551562fb9252a8a7138c401544780d2511ca2448b1892a22c424b536781a64d9c92d54518a061a8aa27c39d06ad5136a0f80b48f7b1ef4431544b85c20b8c1c1544980d24cdaa23c0d324b6051c09f9367888a4d9aa22c04f00d2487aa21c4d502d21c341dd544183fa00caa1fc5fd04f150f6038807307054de626f93788887110c38583baa877008c10a543988ee48faa1bc079070550d602580b88f131fc43c445eb8b1a17aaa19c4db057a014c05f543189b60adc05e542f8e6a1e8aa16c7b90f8d4fde35c93f6a857067445454218a2a5082a14c1170d8a0462a13c0d5284b221c4f7542387360d52a10c4df0b061222a0fd30d09015076301941b8c021a8aa0cc6df26d5505e08b81190d8a0d52a0ac7130a75504e361835aa823083c109857306ad503e36f86650ba15036319940b8e2614d2a04c28d2719501e41d885ca80b1e2c2e854038a2a122a9c6c5fd03aa4e32a00c02702314ffe2fe8842a7fb210c43353fb8b324fe634e851aa78f137c9e353f7873e26629afc02d042504869af83568237048400c811aa7eb069c06c53f38a5e1a8a9f8c91105be03540d681ab110e21ee8fa846d0649159643d886d0ac94fbe0d39390a7db10fc41453b382de4eca90ac5ff24294fae25093e4a7d301a40da81ad03564f9e45d8096a7cb158424051f3856247ca9f1c7130c654f863c0877f27bf1bfc3a453dd88861c2c3a452fd8ada4bf29edc54f0b3121262b2887710914f6644380d301ae01c416d8382a7af034c0388382a7ab13dc28d53d38f9213029e8c55b0c6d4f3e02e84a30f1a20d423f51f3809e095c190935b064e0b648f992138292484a9e6d3cb08fd4f1e2b084a1278d4f2e41b882aa79315842578480a78f12042c1882b106e12329e2c56f0c6d4f0e2a193c190d620f29dfc6bd0e5d4eae9d593b6a77b014c15780b6a777158c0ea8625254209e29ccc04727314ee60378098a76f03ac0b98154a76b04b40988032a76703ac0aa47ab819a1eac13c53b18e2e19bc31353af8d8215f29d6c6110a75185602386150c2614ec42f8484a7571f0c24253a983aa09e29d3c69d0af9124e2c68492a74b200c41553a380de00ca9d0c7170cde188a9cfc5f710854e7600a80d2a72f4e5c13c539ba6b2025a9ccc62124de12129cbc7f310994e561648326a72711cc0e75391830a4c529c7c26506494e3616a8278a7171c3c06b938985b60eea9c3c1d700654e162398324a70705f401f80b4919b061446653818a9e15da9bfc14111754dbe02a936ea6fb2254326537b81d605629bcc58309194dde3269361912a20fa99bc04f266d4d0612b8326a66f095c04b531581de0592951c09724c711749b0525582864cda91ac2df24b547fe8fa85eaa3e74d8404b4a2b827a05141c1491185be035a487c473039923360778118846b163c11a48c98be60b4c32748c385020c9a45ec58d092d22ee1278261070522e603a80d2916f096419348b180d24952454c03f1455229e14f934090ff12bc43f48a59222243a451c0a71199209e3678826913b0a0c95142738daa09ca449c0ab24c509de054827684fb02a413e42018d9e08022c3c6cf0b0d09fe054827e84f702a413d488b815248d2371c6cb0dc51cee366873a82b7029c0ad4153814e054a0acc0a702b1055e053815690eb16948ff4155814e055219fc32b067d0d0e1958342819b02940664871884a47ca05ac0a3016920a619a93148fcf20a43f347b390521eca1b2c8b106c9206e45888748f1b206c3c64819903620623f9c81b0fe51f7640d87dc8f9b206c3e647bd90361ef227ac8b909e9210e45c88428f9f21c43e747b190e21ec243bc89d10ed1fd644e87f48f5f22743d74873917a22ea436c8bd10e5202e45e880a8fa3230c3e8486590da232240bc86d102d215e44988568f0b22a43c248559152215241dc8a91075211e45b8846900722dc4014783916e1e0a428c8b71115213e45b88648d07229c341484b914a1a0a424c8a30d0513d642884f4908f213c27a44c190921302422c8470981210e42284c0900b212c2604803908613021b2c80506c91e1e401836480271e1c009478d8f1a004a3c4c78900251e163c280128f071e0c0095375895e157401e9354a6e7061c05c84c502c9296e3698a5aa60b1b5c982474589fe1d1294dc6d525354bde1d492f6a577))) (q (ReplayFast.packedGroup 6 0x55d4abbd18520460a4c80a5575aaae40a2ab9c515204955c6153829522a92f8e5eb8be317de403c145901c97df0a44151915a97c72f5c1528293055240125ebd57117de2f5c1e28be2aae355c45ed83d1179d55c61e583dd179955be6598cb70c362fc2ab6c29f05120a6c8aa5185852a4612aadc1112ab555ae150955683e308ec19e81f0a48b4914ab4d30d0169559e3ed81e8aacb48e40f855638fb655863d280b4aabf016c0318f3aaabb164c24d555b8d8a0d62aacc2a9054e4582aabd55723620a8c8b35557853a0a648b75555aa9a40cc14b900e825b04b40195553a01a158c820479391fa1b3421994ed0d021e4aaa8c3670ddd553e03184e1019954de1f483cf18d154d6a9b9534aa9b0a8414d829f2011552e26784c50c6551d63559474aa934b6444c55478b662ce2aa2c5c50b5e3332aa1c5ad0b86171c5df55418dae1b5432b553f80ee125aa9ec055022d54ee0768116954b2a94676852519b954e62ea92baa923015408d811906665242a9bd5372a72171c2dc8bb8aa7354dc5e085c11a4554de2e185c90b7a2edaa9ad5352a6e330c2df8cd0aa6f16ec2e28cc4aa6b2e7c5d085b7173554ce9248536aa6320b4a35552f80de12529cfc0a9273d54b6031848caa57136405c5529826204a404c55058096519a9e9c7390a89445e15980bca19f1f2c3f8827a965f213c415491b874e09ba3cfc91b016912fe25f900d222e3e2406d907b0f3e433ca828537165e21640cd81a724224f4aa31c4670645445e3cf90cf097e403401f911720f6139405195050a6e2174431882f0f4e121405a94630502156c2f8861322f2549e26b8636aa4b1454a91c063091554860de84f2a22f12fc806879f219e54144f795070336445ca8fd3b32a3b4844a84c8590a6d45ce9bd810307a214ea25fc4bf1062491c8b953d3a76e445a25fc4bf29fa3e2225fc79f219e541402584bf22f2136c05c8187032a445c8b6915907624dec908885922e7541429b5165859a496a25fc4bf20f601a402584d913de02e40da8195013245b438f9164897f012c26c920d0172061c0ca9117097e45b28b2c79f219e541402394f91d2b217c29d44bf85020294a828e9522b2032606580c9097d3a563cf90cf2a0a45641d885f727a64dea40cc81910c51e7e3cf8b1389b249d2538c7cd10c51e7e8068a71030a064c88b8b1320f6036c7c4804d0286036c7c4916d2a0a547404c806f22e613940ce85150a86219c3cf885b0f8a14e44518157000a0f5405a4b13a01a541474a916501c23e24026814316253a568068a71030a445c0c9916d01463a5c74a95091f1200dca8f89111172035c8bd9173059a137c8ac85fd05220ec442687f304f5547e8b6900d2a0a06e40db951f064613c426b82c8aa3f028c16f917b22b2138c2fe82911006544e3ce80b4aa1301349f489ee94e3541474b8e9514e254240d381a9034a41ec06e80db22ca3e2445d81432a3a0272a84ce971d2a5422538ce971d2a29c4a84cb2f20f6037406d91651f12050ca8981c8965f028c4f788b901ae034c7c4917300b2038426e8515094e459424582df107245ec9ff915894e33a5c74a8a7120f606ac597951f24b654848b280e11f12050c99c950903a154869b3814508da0742a8fc1ad1d2e3a5403480731f12221c51580e103a211b48b24b2f8336028c74b8e950a8e06f40df8b2f1f1203848b2951f004200540678073022e221c1cd8324aa3f45f491a917b09c61ce48ac854528e717f49fe4b2faa0a0134589c0692a3a0262538d5051d2e3a5406080dd01b645947c49513009a050c0e8854709ca51cc0d983692622547404c806f22e6147c28a8a711626149c597551d893a546e021951988fe543e42f8536a8e701340cd95050262026425a91730a6e1454a395509844a0e844435505aa1254647c4950f22ca541480680db20f6546c0b68e971d2a069c06980d7030201cc16d916d1456119c0e4550faa323e24a84816d01c2543aa8cd50902da543ca84951922ca037483d89ef034e546e0bb9116aa33050c026816d1d2e3a54a8981c902ee060488b916d01de545e0d481a52a2b540c9ac93e6aa27050c026845d08ce11b4a0b935901da4f9aa88c1af28b95416a84816d2a09543ea82900caa13542480690cf02da05fc0b9916d222e1364a1a80bd01723e24159801522ca037c83d950d834e034aa85c36b029554260be90ceaa0f069c4f7550589b249caa81c1472a030d1c08b54ff8bee09f29d6d3ad090953f601e94fb895a11faa7cc49d08fd519e26d9466a9ef01a491a54f58e8e1d041b48687133118f62f292608c6b18d4263863ca9e708c42cc54f18066249c1158382a56f4adc22b54ef8e021c0c26a54ed88661ceaa75c5a5040153a600a8023042d0b8e17194e7835a035aa72c2d104f5538e25b806f117953863bf877d0d664982a6fc07524b5537637a873aa9b71d442158452a9b310a422954d78826042aa6ad4d517422e742d28b9aa9ab53542df85b31981535666685a91989534e96d8452a9a317fc31c54cf8dfe1bb2a66c4490e91532e281941aa993069c98a54c78be21c4c31c541d8a065072a62c80329872204311489380a6224aa60c5ff0c6552fe3f287fca8db51b498a54bd899e18daa5dc6e325b61142a5cc1770a6d52de26094b5a48e14d2a59c6d30bd1506e31e86370e02) (q (ReplayFast.packedGroup 6 0xd3e4c6946f084e054433d8029002e4a7c473834f0425239e0a8867b2582232c47393f714761d6c3aa8a3f1432290a473d29f03ba02ac0148017135e0e1c4738217058e0f0c22792b9067d4a7e055929f058a25b2473c6a50d5628ec1d489988cf702b417882fb05d226320a8c151146e0ece17f83130622239a0a8d64109924bd431f80ad09e213bc51b92a70cf628fc96289012c4207140dc88db13ba248c47f83910eba115c410881d10461fec40488fd0f5e537452192df138a0f2c37c88bf07660544b22840f135e1abc19f8341008a04e407380e5018652bab22c19d21494b1631f8a370cf628fc05780ad2c8a4fdc51d964713ba06fc18b8405258a248c4c689c5018e053c1eb9066ac8f1a9c3ac83e307261164410881d10464b6440487af0dc616842e285ab129a28cc18a81ff073658a4114898d07f609bc21389c500fa1be40738177117d591651f8a37135e0fa496989dd070e591c95c9644a5a702ac01480170636119c96956478eba1162b22ca3f135e0fa4357816d09a602bc055833f0682077407c82c9140e119c2bf841b25be0f04b21c43f0cb519eeb1c95cb0e6227144ee83c3082210944d78387089e208440e87fb11fa590c1a0867b0d4a4aac52187570e75590e07c8a070afe5612953c8cb069e238451d875f0eb22774ae58a3e869f02ac16282c70052005c10a92a7081e0d3c48048e7931a2774473894cac8325b426492f50c7e13c42778a37061658fc4ee963d11960c9c4708a3b072602840598901038606e446d88ff0a4a115c5038a21104613dc44d85190cee123c2d58a32814302ac05080ad20423f7482485f709ca186ca5b563f861602ac0e281bf1202248c059963f08ce1cc451f861b07d640cab1fc0af015602b47e8819d1fed58f64b68a37061600a400b89dd2c7a1d7c94f8a3b27ee085ab1eca3713ba0c9c3af88e1147558ee0bb9476ac7302bc200929293a71ad492e49bf8bb2195a4d1c9bf13460f744e95637a4a2484413b801102b123a647485c5120d58d61cd86c3040a0d62b18c4b31179018635c963080bf017c0308364a56f0e3c95b8240ac670e7c1ab5631873e1bbab17c39f0d720d52b16c1d503d14b9e9738906ac571bb432b530b851a4c2ab14c4d3099202ac1cd81ff05920d5436186bf0c65589e1668324ac4b1a5c2ba52c587ea4b12b11c2b50c7158860e188d6ac3f0a5405a558d88ee11e4ac6561d874a1dac4ce5373834e4dcc01080d2aa53026ca94934aac371adc92e48918ca222442a05619a4be49a404e5349876257849a494e4ac2f0df4173561591c2497c04b561380965772445c1d5111558460b180d7076e0b9ab07c0750065583692e81d0ac0f014cb03560b80a60ae405d560980a654aa0abc3b12bc200440ab5607857202fa1f7c44d07dd53962fe94e4a2cb01648b2560580ea22e424a819b2c0714442a15601873a0d4aaffc06f013557f60319378abf7029c2fe8802abf30b7ca6f55f7854602d2afac0ef272214bcaf9d4290a0a0462997c015265d4dde0119289092d123626f9377091957c632688978fe6225aaf7c4b52bdb01bc24b55eb802a4832af4c04b24190fbe38d83eeabcf06a40e454838352520aaf2c7cb2bc71fc413e55e1876205e40ac40f381e606940b255df87360d4aaeec195016d576e1a5820eabb3064c2358420abaf092c0eb820eabab15cc2b586a2a6e3034c92d819b059a4dc2ae9c1b9117152f626294bc86870e341a155d18e3e17cc3cf55cf873a04440a555cd80aa0d2c10a802d066e075c9b755cb881a1cc2ae4c5f7291d571e05385f705260ec426088050f921fc40ac801129fd571626d82bf0179529e25394a6ab87136444954a780ba14549e1848a82af4844928815704ee066ca5355c1808611fa246c05d091956fe25e82a70c4156f625a84eeab7711fcadcc85f0a6956de21c82e6ab5320cc400861eab4f569c26e90feab4f3934272905d2b5212d445880350096013c7f790d32b4e13bc26b9109054e158cadac0b50f4220bc24255b389ee56c6099851aab5f1a2428655ad8ade18d2ad4cf6b09ca417403a84bd2b5a00d4ad7910909ae12b4ad4847f1fde20cc41880530fe2491c869925b0a6e0b340b680bd05024ea487055afab5a00d4272905d00ea12b4ad4847f1fde20cc41884d900a61fc492390d324b614dc166816d017a0a0487081d528f156b625695a9007a11fc7f788312a56491cad5c16d0a6d56a625684e520ba00dc23f8831248e14dcad3c177218656960d388b8ab4712d427955a1aa6602d2acfc4b31965567642e959b905e11f2accc7290c69565e2318255064d565626c9434a86f01dca1b55938dbe12ac65a5591805a006c08e534780aa4d1c10b558f80ea1252ac6c12b0a3950ee00a943aab1700b410a5589a876025aa45c04d2916025aa91c4e12a45509634686852849561e28a849f1959561635e872cab0711243a35581ab0241ec2ae907cab0315842b190aeaaf31b2c1cb812506c9043e08781090065551628d8aa487cb0f7c1f283d3188d2b4eabc8bef15a60f1456b4befaaf20f241e78bce97430aa45f74b9daa8a2e842d58b9caaff0ac4a68557daafa468c1549192aafb0a5414891d2943b287405a557b8a36126aabccad5179a0f6c5ed55759c6a0cf4744556b85220a748c2918aaaab55d4ab59554aaeb) (ReplayFast.packedGroup 6 0x12ac9c38fb3124601bc25a91db21f2032c81b80432992475c8cc91710ac2120441a87a727060a9c96251db809a499a8ccd3871f66248c25a806f019640dc027809b04ae4b02491d3871f66032c81b94c923ae028c77f8efd23a212842708063124646d4a94917129f620ac41b937923ba47cc8ed9485233154a68e884e12992475c25080cb206e010c9f5882b106e5492066c19b059a0332a7dd4c923ae128406595c1206d536e0a19336a43f013c90f54c9819640dca4691b529b6032c81b94fb21f200fca7a93871f6612e477f8efd00d227bc9929219088a476ca94804f22e2158ca6454fba70e3ecc25c8eff1dfa0134a7d90a500d227bc99284452a51248e0658922ac4327bc99295cb888a0b9aa7dc0cb206e5234960521b809e486aa7ad48d236a032c81b82872331536e06e90a4a91b52340659037270e3ecc0218265097201bc04d9219009e01348ed917121f2158c15394c9890a52969869382a91b4e1c7d991d1093e032c81b80430972099404e813728b151e6416888ca807160c2e5539d809a4d5a065cb1321f2032c24e93871f664a7eaca816d0f8b543ca3540cb819644fc9c38fb3273a012caca8b13253e43e4b2290a5276e13943e387c51076219ca92854323a21444a97539da70e3ecc95384ab23ad4e1e9c39037280644fc065c187019642949b9c1a7273a4dcaa37c7d70fd9500e01e94fb270e40dc58990f902e64e1c81b8b1321f203ac4188735271300f4a52538781c246d406d90a5007a53ec41892470a6e05b40bb817d227e43e40d394c901ae28fc2989388a62701645195309820e00ca97fc47926254b7e35b86e8a5a7137440146078cb2197422486070dd94b3ea4684808197032c24e9220819746640528b1309b254acaca90f9017a014c7d9828122e251ac06f81d5106620bc8da87f12862476c2fb94790196211205fc051017d4b1690c91daa58303748da52b9837a0262955c1c309e54a9e25c9220a53f01a44f781b50131100620093eca5271eac967947494874e74a954a3f81de058a51dc185027a0694afa4a3788ee01e49c34a3389ba500a510c7470de210f420e49dd8dea077ca6d49c58d5a1be430b8720935f1b14088944e840308843228200931b1aa42df894d872a1b8a269c4d3015a4724174492381ba40da480d0bb02ee3f9246dc38f0b8a1aac3af94ba919710fc172463d8d6e18f2366c6a70b8a1b8a33ac6af06810ece1c986a707961be422981dfa6121c8202fc05f03be28ec1d984d3099218cc3b788d68767077c51d86cd0cea017c26984c9015600a400b93f70c6618dc53182c1075208520efc05f09a6132431986cd0cea02bc94989c5015a28dc1d988db1196235c3b9876513ba290c1c984250dfa115c40e88fd03be1cec4c6863f05d1236e3a5875f0ea6248c4ee46cd8cea017c26984c90d9a236c51d8901146e18cc1d9840d11961d7c4ee490189a6132448048db80be134c26488db12031ca431948db80be134c264863327ee26bc3668675002e007c0138415081a298c52d8a371202045c4ee83a911b6025c18980fb129a020c7b048ff818e420a33ac05f09a6132433a86368f571aac19f467580be134c264863300be0ac415a8675129a58e44e287ab13ba25b451d88ff144226bc1e78901038a235a510c399140f1afc1aa496d8ee20e9453148ff946e171451b84c909e213bc3b988ff0ea6248e521843d299d23fe05580ad23ae429481b84b901b63eca3d5d639138a017c51b82b1056a19d44a682f10c160e3c21287ab11fe28ec3af85c50cf211443c8889e91ff1acc33a844b064a134c26480ad09e213bc3b78a630dd20dac1b485d905de229695586568f570f144d786bf078a0f244d7890106b60454503467585e2017c26984c9015e1b3418d8315056a27744c68a370c6658a49498427135e27141c383c5089e207441188fd1136077c52184d300be13243198a370c1613c4277854711c2286451d863f0ebe19d2366c05f09a6132431b467b8dbe4102320c29520e50d3e12b821285d71acc37441df8c8e1d5c37e94ec82a302bc0558f311e6a0ec479c4123838e0c9a050c4470e8d017e02f89dd11ae151c050896d2c7e28da050c05f13ba235c0df8923038e236c2a381510992005c00f80ad2b9628fc2778a3707664a9c18b831b08ba4b4c4c6894d012e1d1c9fb80c7010622947ac405f899213c40a880ad02460ba4166867b015e00a400b801f0a8e028446d839105d60a0418a894d012e28dc04188ff069e28ec9fb94f5135e0854521832b0d9a1d5c22b8f591f8e3e747bf8f8f1042017c273819d0c82077c3d548ff884610ac3a38a4285d7236c05684c905d6089427782ef11c20de451d8525140e4f5451042eb92da236c0558029002e007c4a68213012e020c17540a18a8e0544056812305d219ec22581bd038623fc4808a3312da02cc4b684c909de28dcb1e80a09467112c05780ab0052005c18a894d146e0d3c51d93f714b60eac10a899905921a1c473c41b0f5f10fc1e0434f871e1d7c2e2845710424b64a3a86e3135e1a9c51f84110e61048e0a8867b099202bc056898d084e0d3c27884ef146e151c4708a3b07261d7c22b881d10461ebc09188db2c4206f44808923018e038c3c9c17720e1048e4c68525140e288427b851904e6146c2478a4302464bfc51982210f25)))) (q (q (ReplayFast.packedGroup 6 0x16403180dd23b603bc0268329096a3b4c6a08143030a2334a1491d10f6b14bc28240139b0603747808013233238dc71981dd01de01341948143030a28ec3da809d2852045c69e8ed904ce4d2c81b83549c6f0ca48ed806f2b8212847698d411e4538ce3da8e871db2050c714c25f01391ed619481431e46027c6a1401381ba360c021801302fa06047198e370f6a391424285630aba38a471f82ad02453c3644086248f6b119c15a8123268238fc7148edd27c9004e06e8d8300860294198832f002638cc06187830f3a02d414081231c7e1ed4722847f1dbb127490c47b58aba1212061c04300b2018c71e84b526fe486472282a70ac602d49058edc802703746c180c51bae139c02180a528d644fc009849d0f6a1cd402c80630186213c3d193831e1a3b4cb0184949e1b127490f8281093a048c25584bf054e48647894f0181ba360c02180a51e023c347128e5d02fa51ac242913f0026127439a8059243e1e8c72993830ac20a040918e6a9e1b360c0628dd709ce010c0528331065e05dc78687c70f921ee43c284c1227e018c2f98e3d1c8a47fe25a92189e0303746c180a51e02466602194f89e03050c0218331065e476c04e805900de1e143e390f91cba399404f82571cd64fac7294e99830a03bc0578d3309ce0294194832f206e36646b28d6b0bfa0b54747c28d272d366602a91989b0703146eb84e7014a036cae0849d09e613bc2a384d71b32362438b85f3296d0316021832901b603747478d331ae203149c395c1090a35fc24e84ab0ab613bc6c184c7117a163403b8ee323fd031606d8e8f00860294198832f106620ac41887f10f06491c062832d065e14dc05982771ad53a3e74c84b91d1e53246a192c528bd3a3e74c84b5093a010c7478f010bfe5504962882b08fd4b1674c84b5093a3c1c962804d01ba010c052833106520cbc908878321f201640318e651da628ec0c2814327ce06a4afa52c580860294198832f28f638f2783c04302fa51ac3dd913e9d1f010c0528331065e1574240882b10621e0c39a805900c63a3c9628e3c9e03010c0528331065e51ec7834e8f81ba010c0528331065e1574240883310561f6c3c18edd00c63a3ca6d8ed29d33037402180a506620cbc90c8f012a2e3a64419882b0fb61e0c02c95db0aba3b748ed937f9c66487c7144edd854e45c274cc0a501ba4864780951700860cc419795e70f0a1f1c87c937f1dba01bc74c4edda4320ca476e84ef098e550471e8f231cc94dfe02184a108fd3b76769937f1db9579e02c8e999d32476c7194e99a432487c74c84ab0901576e8ed8e449d3315742b08e98aa2f010c0be913f00261cd402c8831090a15742b08edd243e3a62780c0dd00860294198832f1e0251ee031878328bf20ac9c350f982ee3c32780d5db28be576c0218331065e3c043ce878300b251eca7191db1c793c0602180b5050243e40378f0102463b4a87cd51721f1576e021817d227e54a63dc951f90ba14daa8bd51728bf05dca2f5517808602d4a3d94fb8502048aa64c4b9096a3c02a2fc16d0302517ca71806f28f7476c71f545f8652350471e8e651dd2476c02680ef206e540c9ac5387893e5702977c6c30ae94a8e5158116a1f33b4c45e8ed89e4701348ed8143030a3ecc93195e6919b01340a188cc9e1b0cc419681589dc74bbc32b4dd79e4643e46eb80db1b22037477181231e32029402192a300b2018c78684b526ee476c725817d227e1cd441884850ab6158474f834f809e0d3a951c04302463c64198832f0f061ed49518f0d096a01bc8ed8e4b258b05f489f41238972027c132812309e54a8e0218331065e1e0c4158d4706524b1425093eb28d63a7c725934104ae050c951537f86620cbc021855d09421e32987c82b09014b16198832f006a013c3c18e9f10564faa960c1a908ba073201fc331065600fc0be8102a3af3b0c1468e9ea3a303bc0b49315088201340a180f327cd46d602a95daa3330d2c51b8a2b2a7945c6197832b008207ba009c331065e44fc39a8012a1f33c8c05295e909b2364490680bd00b600d402890f91c9544fe198832b020543e6198832f0f0a1f1c196816d030e44fa791d1711b22016c87c8ee3014a46641408331065a0cbc15782b71d3e3c8c761803b0f1253fa8ccc0db1bad45c687c8ee32332375c6a3832922e23a7c8da816d030205f40bb8ef51c9639e42338143009a03bca8b81c8a2e30a04196832f055a0ac47618ef51e4653fc9879170a36b43e477191991bae0a04198832d065e010405a87a50fe23b0c13b80c5295d4666140832d065e0caca8282af1e463a7c76194ff0ac61fb43eb804903dd2456197832b122945c6196832b03021c7c1f850f985023b0c87c87ef0f920cb406f80dd1b22375caca8b13030e05b4725913fa6f639e287cc32d065e51ea852c29b28bd40de0c483b70352058a7d9cfb301324dfc04d4fb380da01ac90988bb01393bfe1fc840303913bf615f80ba924717fc32c448b8b061932065c0cb206e010ca6491d7270e3ecc77f8efd124642944f793252a0e066c0d581ad227e466424e84b523a2145426e926721f2050ca2e9339236a0894443825b22e24fac14c882b293620dc006848aa4cf4ecc3e391dd905e57028ccd3871f66248c85280692a0e44fc4f7819b019640dc8ed90f902fa547a491d4c923ae) (q (ReplayFast.packedGroup 6 0x12cc9e78e068cff135c90c85e30fd50d8e2c1848c84ff0074018820e83bf0d14108413186523c1c62a81df06420c8c1d0833106520cbc02180a301ae496c21d813100b201cc1c18785288e4d920efcc5506523c1c13f804301460b5c16d8c4b0ab6077c193847308da31441b188870f190d8e1968d3b1a86351c69f8d49052219945ef435d8d860d520efc04318c609fc1948f071896156c92c82db05ae3154178832d0656028c18c8c4d04aa08140ef8829179a02cc576923d03721e320efc35d0d020d8c33f8329065a0cac3058c5118a6313c5e68c4707c21d740ef844e98a33bfc1dd4c4d865a0cac137950307360ea41dd8c4f179a31446268e370b563baa625c2db05ae3154194827f18c618d4625832708e611b49eb86850d1e1cba625c2db0c6a20a416b8329189609549eb86850d1e475e91e85470e5d312e196832b04de0e6c1d48c4f179a31446258e370b6e3baa62ad4631c7e010c631827f06523c1ca59855b24b20b6c16b80a306323154102825523ae1c9491e94990f19475ea968eff8d1e4f5a62ac32d065609bc1cd83a72a0654b4394929b1dfe2f3462a91d69dff54b42018eff29320742a96c421083206241e055038d0e1a5c2bd54b39c7e18d439282db05ae0ca4783827f18c60c6426b9219247a18dc30091fd2966095425d807511723ba424d54b384de0e6c25d88b92933069c0dc83c1082d4f5e44393d6a6cb0ca46a388869e0f0b7c2ff9363246a196c190832301ae04c422483a1240d1e36198832f2432034c24e80590f193ba636c813307053b0e39494ce84ff0ca413f856f2962096431a821106420e6497182d700aa084c0118d39110e034a69cc6d7296509fe69c83291dd209fc190832301ae098c1288329087606ac0d38887251a3c1a13fcd3906523ba40568331065a0cbc02180a3059a0b6c9b288b909ae486491e80d3093a151c3a3802500b21e143c187ed105612042ad86350c6e20a4a7785f10c021cbc13f92030d7e315476154478fda34ec0628d3ea6cb0b6c1948ee90356069c946923d037e0c9c8fa8f079a8e0ca413191f5240e1a1436a835518a934e669c80d71a723c1c1948ee9065a0cbc1958043059a0b6c9b24d39a8c63c1c1948ee9065a0cbc1958043059a0b6c23381ab064e08dc69c91f4a6cb119c193823726ca34e669d8d471a7217f413f828d28de07a29b2c467064e47d403880d29e0f15bca5882590c6a10241084ee985be17fcaa092350cb60c8406b8131089247d2722c32106460e8413741ed865e0cac0f64c6380260cb4197804318c63ba470e8df30bfa048c7068e451bda095c6c18321064e381c16684a104fe1fb4417843909020bbc2ad822b069d3916197832b00860a342b0952d1c890ff619587291c4219941fe8f0701662f52783c40307fa2bd2774c01318c634d41949219093a12e47068df3261647cc6f641eda93207b2725c4e326c938f625084809c5f17f4051883310561fc406292d31dd1318e034925b05ae0b3406984452a4a318ca7b832d065e010c26b921909e2127425a8e4b0b3a38bc2fe827f0fda20bc240855b0c6e18d43018829242e315435f872f0ee60c9c12b8261140d3156196832b18aa313c3218c4c825b01a405688bb012604b2717c3291a7638f478394471c5d3c663f895609d671aec2bd4c63aa4a01f4178801306ba0d8c1e184671c7e03941919341049e09843d882db104a113c4f78329065a069c44386850d1e1a4475983c10af6318a231c463064d3ace69c85611a8538f60218eb31e0e38f4a81882b1d3f484487c4e4ba9ee0ca46a38f191d864c2c7838e9f288e392a985c32f06564c2aa96c7ed0fae07baa92c4b92431545e09f9338aa230d2c108550380d2034c92d84450652396469d95111c5d4b3e02492ce93bb1d444ee54d7830a57d2a57c2a92ba107c602281f0a94f0104a5753cf807a4f3a9d5c04727554eee14793ba9443286451048db861e236a9a4c28526910ece3ad83b297df1374a5343e587ca2fba9ffc0a927fd4f1e02493c69193198c464522d897248b248ac03b12294a4e1c69292a993136497a46cd8eb21b32a3dc4e12a49517e14495c8a7d70f0cab553c9854255628c2c2a123092e76aa18b9ca78b0134a81537f855255c297bc04927d54b1601d93c8a4170ac49e251d1808e12128ccc4b9245d3bf626d8efc8403168c10047ab871a1eaa89fc04f2bad3c4e270952c86871aac1a14f0189b202f276cc17326f5209e2d488269d731dbc52d4e99873a556a743c6bf29ad1d1636c87449ccb1ad497b4e1d9bae3872722c32d065e17f413e4e3f88ce0c9a090c121042103162fe80c49c7b3ae49f58e809c6f0a441518e809c6712849bc4d8380de12d490f4d7f8f4a17f4af14d4189664862062c32d065e0a4413e40c3897213ca009c043014a0cc41978013105620c43c1873500b6031401f8d5b01ba031400988310e6a00fc0618043014a0cc4197882b0f06018c71e805910661f6c05984b526fe48648b885631c89030e00988310e6a00fc0628043014a0cc4197882b0f0603740614d3d834a0722062c043014a0cc4197801310561e0c02d8063242243e44189247018a375c69e8d611afe3a646bc81810a6d34f602180a506620cbc009882b0f06018c02c921121f2476c69e84b51cc934f6009882b00860294198832f0f06) (ReplayFast.packedGroup 6 0x15962a485650b0d50be2f98663285d3bd677a8832a93b527413c54a78ac63bd2003c66d000d48c60a39230a94b103c10a549b86f2585aa4cc8331002189aa31c563259d511e34e8574a883158c9aa50cfa19e054aa1fd2d10dc550be024856305364d529f9c333066e08529afc2b926bd46362fb85f323194f960ff839b081e0d4a9ecc04728ad4d9602493e4a6bf065c05b530b86660cdc346869f0aea0852951c0ed2a794a8612d824b07054a6e0948382a4630d24a9e52258882106a8b8c83726f130e61688c3884f317dc14793a8800f15742fb828904f2001c9aa51658be64d5287cc1792b8d09e6a2a92a104f1429621f82e69deb0a6c40085f71dea3bfa78cc29f264d3c1e3a280329dff0a249124ef58fe21f6ca5082f927513bae2f9866329893b4e38f94b69d4f0a6c2fb8ea69d9b094c2c785ec8433093410c4ea79d4e39e20f5c0490ac642943ee81ea9d5b163c94a4e8185a20a247404ea7a5424ea274fc8bf10161e1a0c6c0ef031a54f2745c0a710053a0619492a1214939e62b1829b0c4139ae45c95cb29bd39760568069009e249a72cc06900ea12ea729c2db01ae10ec191420d841a510271bc21125c60c9a717c01926bd38961998337042d381e1a482109c03480c25985989aff010c0bb8d7f1be7492405a4d7f82ee14e26bcc34b032635ae23384209ac3131426786389a9301546a4821129d2085c124825518a20cdc9eb4d4986660d249ec837d1a8701cc9b34d3f80ea22e40d593669a771b5c36c8075093534d60c08177227934ce27b850498c702d4986847e98ab010c0ba83b11afe02d2628c2db035a036250ec12d01391f0ea3587c3276d20a68fb86a12425205e233847329191f262368263064d1e260a193388f075294a3543f18ac20cc60ea92ce865704b4a6f82db05ae22e423b8069015a0134a8b9339124e051ca2e8ee90dae126a096d4df05b622e4a7b806904ca09840968093092e12544e78133240d04b6130826529be0b6c16b88b908ee53dc03480ad124e22c4774849b0dae4a24096432983aa50fa0efcf9705223eb20adc5fd28a504c602e8e32818b09540ef403f86720cd40b4401380860cac197832d002600fc14080c50262056c7008329016a1e943f8881707da0bec13b8df286530604700415b8262031401f828100260cbc1958043057637cc6f6815b016a31443d282f72acd056e0628013026203846a9803f050205f40bb8de31a6a37a2098c0c5007e004c6fc82b51c02060406280131bf2135c01f82b11bda37cc15a8e0105020cb4197832b008602d441487a50ab61fc440b827d07e217c49f140c5807e0a0402180c505e203840ad813118aa35e46b08181143a43e20adc0c501c200fc19882bb02b61e0c6b2832918a24594a5343299a660ca40b6817d02ee356c6b081a701de28fc069903707f6005403992a28f07056c06289ef264a5494a8381ad059a34ec628415b807e0aec06280e11d0235ac4f793252a4a541c0cd81ad1a76056a062c03f05020ca402187830f920ac490c849d018a34fc7568e8b26163bac23f93f1096638bc77a40c580860604062878901691f2602180a31d9a06043e480b51cba3a7c3ce4783807e0ad463140c586620cbc02180a3030202d43d2879d0fe248443c190f900b2396491a80c51cf11e260d38331065e010c051879d0f0601640694785833601fe39b8544807f01fc00987891bf21e14700829d065a0cac0218181016a1e943ce87a1102e48443dc83ed21f200fc6f48de3030a0c4c56e478580fe004c3c48df906620cbc02180a301c2354c6a18de921f21f1c3dc882f0f0a00fc02c8de329f2476a6a1c789002601fc6fc80e11aa6350c69a8de3270650bc01f4d35831234d4194832f01de050c0269037278a28ec08b935927360d2c8ed934b1bda1274a4d8e0c9a870a1c6f9413181c2315402193252a4a0b346a18c51026239626a3c25b012d350e07089ef035a4c9469d8c5586620cbc02180a3034e541c0698d7900b2060414e94ac8f930cc41978c54826343e43e487a3026202d2626c84f0a811e2603f804318c603843c48c4d1ac243e40bb87c90f4602d41438d6a989b01fc631878913de4c94a9281ad059a34ec6268c51865a0cbc0218c50989b3964a8e90f882b70cc4196832f00860a6462680b51cd61e74908815a9a7701a4194832f016605f40bb8e251a6e39ac8ed8143093a4ce4a4d82251ca6096c9eb478980fe318c0708331065a0cbc02180a3034e541c06b80d31ad60b3402c82870f1209da631cc631cba43e40bb951c98c70cc419780a318ab069c45c8ed32a0e4f3c6b84c51850e3c6413b4c4d80860a64ab192308d0303bc0c68680989703bc340c0550696047a1fec53127e504c6098829d050e3ab2098cecd05223a9a03fc013026201fc6318d5307fa156c700804303021a0470e88291bda15bc70684af090220cc3f880c51be520a602182a32ac645c2340c4d729a24864389849d1d2a12021fec4d71c020cac31a87eb0c6e48f470e86030a8e1cbc6f98e210e821afc148873917b101fe63180130262354c198832f0086028c3408e0d095e0ff42ad8481105620c43c1885700fe48f42a38e210f1b1b7c29643fd88ce0c9c26b8e0d065a18d43f58729256a387471083fd0cca1b7c63b468198c6004c0988d530146135c198832f09de))) (q (ReplayFast.packedGroup 6 0x3816239804303a205b405a87a1105e490c25f4de7ad3e12d42a384730086095c9a08325055a0b343c18de70aba120441588350f521e9c05a816d030207440e681430336553c8784de7a0d6472c8c984e10bee5aac9c347b3801a11cc3d98281054e0a549a090728f675a7c00685472d0e01fc239860b008638142bc958100be1204419883510021f6c3f887a7016a05b4b5981d10286052404680950122249c19282cd0f06274c3d9904f1bce189c32f82790c824232702c00d2d3e12d403e807f08e6010c12b9341064a0ab4835909f210a42742ae85f71c7a4d5441a865f0f4e428c05a82dd05b205f4702506b80865a5a7c4c78320b1003603f800d20d65a8406d96a70a8e182c2bc847300863e242ae8481106220d492387a7016a05b40e8961b0a693e26305857908e6010c7c48563248620d43d380b502da0744b0d95c90bee3e5a835d6a100fe0034835855d08e6010c2408833105e20043c5854725820a0414a832701b608dcb458f9b05020c9c124825506460aa414a80a305ba35bc6b68f930706139442296b302da064c30a8f5ead675acc0e852c18a8e010c24088350f4e11cc06d80b5270605b40bb818103a2274cae485f7258217cc7cd52c18a8e5a7c97a88d7098e55046b68f931ebe3dc407790371b3212ea4e9c7132c36274c3c0506ba0d60a54956c0db1f2d41aeb5085472d3e036c46b87831ece36146c38043097611fc41a87a7016a05b40bb81811ef23eb407792c11b3119069ad92ac801b41ac320807f2d4241ac021860b2b02120441a879b10661f6c3f887a70f6602d4239816d0a8e074409b96b5008641cc0068f4aad6b11cc0b681d10c1656042bc85f72b92586e38987812c3633a23d9d07b054e1ecc844400d847a0032b59c12903995a2e2f9865f0ba2187c36d87130f0141aeb5080432d1615742408831248e41acb57c0b30a6d5a2e03f906b052a42229bac5f30cbe4dd2835d6a100fe11cc021906b0aba1204418883510ae1e9c05a816d2d1657242fb8df71bea151c46b969f03a207340948783030205dc828908520c601540a280ef206e5abc25d568b8e2605b42a384732d155ac61568d78a0d711cc2a388d72d3e1e0c82c80551c263d4c707804329fa12ec41a87a7016a05b40c0817703a2427c835813d028a03bc81b96af946e0e0a320c2a70c8101feb4e807ead5b17cc27396aaad3b12e4b4f568d8a2a150a072c7370ef901feb4e968d01ca01fab55c0a327495aa6969882a81cb0394b53c2a7052a3e02072d6a12d3e0394b52d3872b7f20ac4dfc83728f5039602180e50ac6490c41987db0fe21ecc2598f948f6717dc9d494a1059a08dc9c240e589663e1a03fd69d2d1a3d24b4f849d0966490c7a8807f2d0a3d5a03fd68d0a8e11cc021969d1e920a9cb4f849d248620d43d380b502da07340cd82f101ca1ecc44f882b109e20cc40085630b421d2c31f92f50cee131cadf807f137d5a76b50969cad47156c24256a1893a5a7e2a384f2ad3b096423988c32d3a0964b4684730a8e13cc1938325096612e415682cd0a8e010c23f882b106a1ea43d380b502da06040e68fab0336553a25bc4b72bfd5a7612c968d08e6151c2798327096612e414082ad1ea23d3cb4dc043270e55a60c09568ad33484c9cd56978302318ab4ac2ad064d52be0c094ae9c0b05b40c081771e9e41547028e0320ce013c0a194d701de06949b756938bde17b42a7857cad23158c312400d801a518ab47c3b102ea58dca895627846e589ab46c54709e6127423994fd1062215c92385370a6a05b4389968b83a21e0409b86db0a5955c6a7e9571105526fe4df877ead1308bca785687898613c22b4c5710ad21a8ab42c82b0146556a9d6c04302fa4e649c187a38f46491c3d0882f27595a0e25591e0ad0312ac7df418d86960632b3fd4e322d1507e05a855b283d57360c995ccabaf05bcb2b95129cbb01a46a3804f08ee34ec72e95d6acfb0ec4b1b567b8be6197c92554038aba500a71ec0430aba38f2a01c0430cbe1284a01567982fa1c5c3cf567788f60764019567586660472b39c5bf16653b9e773873aace30a648ba566fa20605bc8a4566d87320e0ab35ce5f115238d2b34c82f26c9599e4169242accb0a64143915a8573014c15c566380ea125cb30d4df046239aab2fd6571055597674a94fcacb720aca7e56598be6595e2718e8aaca35944a7e5655827205cc07e565381e21412b28d55b1055593e1d894e4ac9b198c2f9946b24de3c62b25d64114e24eda497c92f0c4d59262f99602ac8f51ac42f9640ac8b034c010811707320722b20c1730a6d58fe1a4811aabbb0b34a4e54ada95a210a15cc2b92bb958f6745882aac734ec47ce429f853e1c7c313562985a217f40ea9396866315841418330ac2f4d2c909809c911b210c446548581525212b01d3a5248557d62fb8f34abcf145450055db858a1082aebc0ad08ee537c45c81ad110e53c411895d18e8a126a6a3c04f0292351aae5c43908e957262409591a4de1892ab8c8372ad7017451955678be6514aab1c82f08fd00360068088aac300b4a9e555b8be6137c4014eeb853e1c7c775415782f2055aaacc2cd04f23e42aa1d591041d54b638683bea9f3165424d54e982da046aa62c5f70512188a0adc0a902b54d7e029935ea96717cc31154ad905a216c23e86110a69) (q (ReplayFast.packedGroup 6 0x10c2ae848110662004233828101b64d042ae82951f3a3d7c3359626a9eb0a544dc8ea31bee119c14094f4ad9f4e94a3556c99b0e36141c14df7852a003484780431bee1574240883310020a54625866b20a2589e38b817d2d9d545609b81049bef0a544dc908898973a8c4dc800d008637dcb138c4b0aba120406d88350f4e02d40b696d72da6119c156834b2d92105c9968713075e54547ce56d78086312c9cac55d27295b26156834b1ad55b1e38f95c8ad2b1a4c282516584ae4cbca6d4c4b98964592ab1c0432d424ab6ab188829897182c23382ad03260d2c6b584170e0a312c02182ad03260d2c6b5871308ce105c1d79515255a156cae480db0be64cb47df52ad8f66095c95656279bee003402196272d2a15742408833106a20043d380b52da619ac31086270bee1c648425695937237dcb13906b213d589e6fb8ea3137200340218467055a064c1a58d6b082e1c4c1d795152112157424088331002189c335908eaa2b01542fb95c90ab6085c0e9827d2ac61fb26fbcea305020a541548df72a2a3ac475780db1f264d040a19263266d553e305957caa2b37dc1408ea3001a182c2338193069635ac20b87052a2a553c625c32305ba1cb41e086bd1895553e2ae82810696064c6b58713008612044198801218e0a5406d8f9b265b01540a18257265a4cdaa8ac4671bee0a541408ea3137253d69a092aca54717cc330861e9bef0aa414a9085008626e4751829521121574240883310020a0402a800d0c16119c0c9834b1ad6105c3898705066a431c8468df700fe565c191824905ba1cb41c18a2b01da50a2863c5f30cbe187a764ca2b25460e0a751c9b9001a010c75190c72daa120441a87a7016a53d476484672da6010c9cac48110662004b6b4ec9a9ea010c86396d5090220d43d380b510661e2c400860b0af202c4a8a9395046e5b4c33586271d923272a8ad0c72daa53d40218481106a1e9c05a816d10661fc43ed88010c1615e4a8a96272d8e34963358627193a1c4c3ad87510a1e349495e86f108355456021848110662004b6b96c4a9eb010c86396d5090220d43d380b529ea119c3c192e8a9eb431cb6a84bf0086120441987f10fb6589c3c190dca21f119c9bf50c7a6fe5a5414a82a70c1615e425f915f01660a54153866b166606248639647221d447614a915e9d4700344dc8ea329e93b2e36a865c9d931d6c2e84ea583023eb2751c0432d923a8cb6a8481106a1e9c05a954f2da53a8eb64804308ce064cb6a8481106620d406d87db0fe21e9c05a96db1d46589c7658ec91f3a050c02681772a2a44a2751c1931d463a947c78143009a05dc88e951581de40dc51d9514adb75b54aa7c0432a9e1202b6cc4b51e455b5e33587170c4d5b562b196cb8aba12fab64c2a7052a0aa48aa8295054e182c2bc9695016612fc8af81930cd62ccab4ac55d054e12faa7ac9b90c1600340219581090220cc40087db0fe253d423396cb2d2a5b0cb6496d18f06417ab64c60b2b0219acb645695a9ea5b2c021860b137256042408833100215e400682a72d2a41ec840904f02da19ac38b96cf8c2a187aa7ac0430c1626e4ac08481106a1e9c4198801001a53d405a96cf2da25b4e0c080caada3010c24088350f4e02d43358181213d5b3e31396cd8e2e1c7c06556cb8086182c4dc9581090220cc3f887db100215e4006846703265a54b6196c90cd64204b13908ead9341ecb139088ad87188431385f70e2e423ab4ac2a720f6420433580b3166553d615382a920ed26e600689b92d2a0a0409194f5054e010c06d80b32d863e3aa7ac2a904b201fca7a804301665b0e38b933ead830ccc19a8416ad2b26e400696952d165b0cb6496c12486036cb568fc6ad93099425c84f3013a050c0e3938f059a570441987f12d8a09e4b63c78321c55b163c190d4ad875a2c30580430c825b042b1924301b620cc83587db0fe2205cb138f9cad83036c7c756bf898a13bab5ec41b0591190613284b909e6027427781410292071c263938f2a82190434689992d2517ae25985eaa5d7096425c9199009e360c90d84f3263a027403681c7064a0bbc1bd934527ee4bac4cc56b781de4dba4dcc00d13725adab5dcf492ad641e2b5cd0ad2ad63d62b5bd68b0086028c85b847f0be6388ea29882a937300344dc82650972027c27984ef028205240e384c7271e5504320968b1c4526e6006968b13723d62b5ac0432b755a9e2b1924310661f6c3f8962784f2589ca5049b9ad6a0034021847f106620ac3f888372ad642b425984ef2d4e0b344dc56b584b201fcb4a829505524212b59c143013d5a9e8408279211d5a8633094b2ad2b003412c807f22cb4594b45c0432c3711fcaa7c831248e4b02a88d56b21394b0638b8534a2cb010c86dd6970195381633091649bcf0c8423382c88f670ab4a88407f88ce5a52006d6a1001a01fc23980430a8e5a7c25a87b31bce0a04153829526820c9c1918095059a4e4c0cd84bf0aba120441587a92a9e455a6f3c4730a8e5a7c25a80431bce38142ae8481106620ac41a87f10f521e9c05a816d2d6607440e681430292023404a809103360c9496082cd2a9e1e0c86690ff271a436a702cde72d3e12d42a38e050282050c0a4808d012a024496084bf0f06490c87d968522094b0623983250a8e43c497a892b0c8143c636986d50efd) (ReplayFast.packedGroup 6 0x392a062c58b052a0314330866b2349031614a858b0086449c06291a50aba12044158837233e55ac7cd40c5a8f259e41548295001a162c05880c521ab496c06b8073035a3aec75e949f27ae095418e40c585520a54140800d0b1602c416b82db1d763af4a4f93d7018a156c86a512785520a541409479001a162c69d88b929be01d40cd81a7035a06ac16b968122ba3b148d29197224e493469f882b018a48449ed93b3093643843a2819326dd5a0600694df059a028c2f99626acf3157486ac71721a9589e271888d911a392aa3cc58b008651e4b1386610cd6398438b95c90bee4692b13d4790b16182c2bc80431c0a39842409355106620d42fb88010f4e189c05a816d1a4b1c648d2874b232e119c6924e0580865b547025479ac4e51e4330879eac4f0a5415380432c4e1574240882b0f3e20dc7c0813122ad589e153858b097d51e614a82a70b160034a6f879f1f02456416685f31c9651e492655b980d23144a7b8d3b29be287424b82d7139e484aab1c25506494eb68ab940322b14c360ba95c6a2bb537c16f8f9a8f3f0a9c14a915c8b171d2c006860b008602c438b968b093a3c8c30384f3261a34ec45c94df0b16563cae981a7035a06ac0df82d704b21d1428d832700fe1a84140936f1afe1e7c2568f7ca61b3e24975c4ad093e3ee2758c281052a0aa472987c906423ac475782d727ad443e140910f064d487e259858aa2fb1c5cab150d58086120493792a28f47158cae4458b89e613bc2618f23015a34ec45c94df00ea563c24b95d3035a06ac0de82d70e8a146c9ea858b0d161a840ed857d23ea00cc2f7805727ee046a18ec4670639181e16f89110f46131c27784f1037e181c2ee83248f470b7c17195410f46196a791c4b913de548404f49b988ce11b40dd94168f474fc434d86ec8c4314a43a68540801b00344dc96270f46188473e8ed3a70605f4a994e7d895634ac24e9107093e476c03791e29a5712ac2568fc08c83158c2ae917c8c431e8cb1389b9093a003430584f32d7e188427784c72a825b845e181230c82095c90f809f055a013c9ad8021037a070ca468fb302ca1c7c6bf8e7e978712b424f8fba8c4326e43d1800d014612b4310825925d601fc7e38f59291a17cc2738ed28c4300344dc96270f46127427984ad1786027cb5982650292070c28386211a56389c86a905f290e5ab48864e27a7064c348e84d2b893a156c2b186170bde4354531817d1651188669593ad221a17cc31090e302b62202695c56321aa05f45924bc381463f1c7c785f31c46521a3d1d627137212743d18e7d09de13ccb5f84c72a82389c38b8d7f178619ac7918257243e02749ad802100da06f40e1921302ca39b25e1c9b9093a13cc006860b1e46095cb0c807f013a1cc40a181c31a562d0c5e1817d0b924ba2791c0a3095612b47cb8f530bee5b9a713c7a32c4e5b5438b8e270cd656e425f4e7d8f4626e479184ad1cfa1984335849f2d02360c8f04e7d9372589c3d18f23095a127473e82571b0602740a180430956127c8f090fb0be659e27dac4ab095a127c7da4f238f46589c4dc849d001a182c2bc96df0e2e35fc73e96192d961984335849f1cc23c6c8f08f1d229601bc24a8f2304e6141cb72ccf70ea633cab65c7a32c4e1c5cb6585f31cc2389e7138626ad971c5c71386229cfb3e24b404e618ac615748bd4e278086220c41794872d9612123d1d62713721274006860b09e65afc73e825900fe1cc43d184ef26b6131caa096e1095a1c5c6bf96e5009e027cb598fb30386141c01f8e27165205ec73056e581465b942fb94b709ca13747a847a39372003473e825900fe589c97584ad0f4539f64dc849d2c4e003430580a32dbe39f42778641098e5b8438b96eb0ac65bb42fb96e4addb1894440880325a613947a856eb893e3e1ab72c49f1f295b862c684932a7e195c771851b0d321bb273ed6df2c4e182c05896e52dd61e8a3cfc5f30f3d39ee73d8e7d07051e7e38b8661295e59e4965879e8f471c5c02180a32dc23e247d884e5030252dc3d180b4add70b2409156e5adca17cc2fb915d2dd31c5cadcd5b9290d5b9623396e52dd21c5c05196e6add35b7cb70938f059a1c5c9dd8f8920fd5b9605196e50e2e5b9e27294b6adcb3e2484656e3883a4bb420b56e19f123d5ab6fc4ad13715b7627288029f13138c7c456db8e2e5a82b6bc58d2a7e124c2f686b527f215f2b68c8310e6a0412b13c9b90956589a00dc0230035589e1548295054e0a044dc860b2c4e12b425f957d1f2e5b0e12b807e8037006c04c5627ac4e12b40918f92ac4f119c2568123064e09647c0554f81b6427a260ca670981126603784989f131c5c2f980a3296d3a8e34c872c9bef05bc5984c4b81b63e024dcc00d008637dc75189b90aba120441a87a7016a5b4c021939493733a8c6fb8c4b13721e0c02192e918c53a8e6fb8c4b1d4600340218467055a3e242ae8481106620043c5954f01b64d0403f82372c4e19ac3c18f6cac4f15749aa862717d617442fb875b1f39553e0218f890aba120441988011bee312c00696c30cd65b427c4cea3055a119c9a08f88a93352642404f899bee3e2406d8c4b137253d27c4cdf7189626e47c454f58f063d9a6fbcc4b137200340218295055237dc065954f0aba19ac24088331002589c86c4df7801a3a8c6258df729ea))))) (q (q (q (ReplayFast.packedGroup 6 0x3416f82cd025a0314021807f17863ac406588b9034e1e7cb47910522a11e7e2568f9c863b158c13c946f294109ee096849d2d3e003409680c50c1602c46928bc2825b003413d9325063a003413d806918a253dc0628043059a0b5c09682572892351c4f79425037606f437788c300fe4f8440b91a521b504b600682d7059a0c7413d806918a253dc09688511cf504b618e800d04f653dc1538295221e1e7c11b812d27591c8e153911c8c0f379c9c743638312072218ec00d1e4609ee006827b05be035417194df063a449c26386590cb6166c34b887b0dd90c76006827b05be181cb4f92f5270a1774263936284f703140068043063a09eca6f925b01ae01cc0d683630e4612042ae8e611e363c74711956327ad1c8e41588370e4621ee25d969e8e473f1cab591e886c7035c0d6925b00e201cc4dc8f291e5621ec9eb427b801a0c741b1860b059a0b5c16d87231cf609ec239854721e23adc12a831527ae1a3434f85750f0635247264eb7ad3e01fc25d80431172069c69a8c629d0b47743d0427b86c60c74166800d05ae0b6c3918e7b018a010c7948f2b23de3f1c8d593d70aba49342fb8255106620d4ae487f10f4e09ec05a807f07ae032a73dc00d018a010c7308481106620d43f887a7016a05b473d84730a8e43c40e893e10756497434693d69cf7460c13c91aa8e47003416d82d7063a0d8c062860b0e46096403f919f1f8e032c8ac969b23d11c8e006831d06c603143058043016239ec39182c91d6d1c8e0068043018a0d8c18e8e7b0a8e11cc16d82d71d0a5a9c75087229d0b11cc16d82d71d8a1c8a73dc2db05ae3ca4795918323564f5c23696a6902f069c0d58e7b102e5a3c77d8ef7110d205e7638ec5110d0c761b180c5001a182c02191a51d0a0c7492d80d700e606b47118f1f1e42095440b858b0a8e0ab487893d70d36533498c4f21801a031406b925b00e6388c1924f1f801a03140218363234a0c7474280d724b601cc71181ad29be0c9413783a91e3e151c9f04f1f808646942f9864123c6120426f96aa9c4711cc23688179e3e3c84443431d801a3a14a6f8363018a010c06b81ad1372205c12c831d291a44148af49b988e65a7c2a383250bca4f8240bce85001a496c00a802101ae537c1b180c5102e0c9411b8e232486518c0ea914a902f03140218817036e26e40c092452d893a160218363234a031400682cd05ae0b6c742885121b65a7c25d854708e600342f980431172066c0d3921f00fe3e5c882913909c658ea7cbcf9723aa596a90fd3e129c249843438748a1b7010c78f8f2127ae095403f90da90a3003402191a50be612fc921885110564754b42919aa3ab22e40d39657224546962f9855d0cbe4d528bec53309a93a1600682db05ae182c742825900fe45f48cfc4730a8e43c49f086e727ae1a6c3a49318a2fb3a1412c807f06c60314835948ca2f70eec0b1515fad3646828acc4b3117213cc0de95d3030229b6561808314d944160ad81812a253a1600682db05ae0b342f98363018a182c02180b11a4a44142b1924310a2572441a87130f4e02d40b6914b08e6151c878877d0f0207343738e85110d452eb4291a0a20b02c416d82d70146388c23985471d6e0b243918d6721ab514cb2d4723a1e24f5c1b686e7263e1dfc39187489d6f11cc2a390f12d3e0b6c16b83270f9217949eb877f1d0b1a6c3a44e239f1e457c702c15b2cb53496259969f243d2146921848b8fd20ca21b1c0c505020a541b1848b0b1646aa245c2a9052a0a0400682d705b61e7c7638ec51a4a465a1b1c2a9052a0a04062800d008602c42f9836329be122c92d80d700e6069c722858b01960c7411b90d50aba500c240965f228d162e23983228917205c19143638be60aa414a82a70502003402180b1059a0b5c16d858b10a20d8c702855d0cbe120441988951c46137c2454e239d6e464475a8d249c0b0a04a4f8ebb1d7a3496acb93d686c717cc8ac8f8122ae197c1b14851801a162c2f982a9052a0a9c02180b1014621442ae8e230901214669d8281293e456475d95971a7d162e00682db05ae0aa414a82a70502031440b83270f9209647418e8527ad0316006858b018a214416f94f71a49214600680c5093a162c7028069264a51148ed95b9059a452c4288e61220a128471390fea20b45ec8d285f70e2e4eea428c00d1c0a031424e9445264a0b348a5871710a1381600680c50b16349400680c5093a162c7da82d7117201d4ac7849703564fea692d4df1f6903160068043018a01a4a7b89ef2a0e4c94628819b03560b5c6928d4729b638148be91051cf6157433593550bee22a48704e05818a0034692944913de06ec12b88c29a4b00340629325059a53dc2c5860b008615e48a58e051cc21204419883510021fc43d380b502da467c33593550c4e17dc692519fa2f609e48d2514b81461e7c2f986612c4d0316006858b0e96031416f80d505c6537c89384c70cb2196c2cd86970dd9449e25d84ee818b010ca3c80c5224e4e54882c00d0b163c6c78e910524b6537c06b807323c2069c44384dd2296095418e91d5261a4692882c58b1e3a3c6c0068043059a0b5c16d91a527ae0db48cf82ad23aa5a3c3c1914b220a4ece0c296b6a33f00342c58f1d1e360b5c16d93d722bb09542368326a24f03148be48518cc217ccb50888110a2) (q (ReplayFast.packedGroup 6 0x491cb574d6b801a416c7aa8c4ba9fa2f964189247147705f429b467f830243d20efc1df18962f9433f8d6b008611fc4158835106e1e9c05a818102ee51ec6c28143009a45048e58f051e0628eca6b81a9056a22ec71f4d8580de12d48ed4d6b8cfe2f9462581df008646ac2ad8481106a1e9c06d80b51b0e36140b68ea502ee0ad42338f791c7e0c8c07782251ad640dc88751dd876212f28d5cbe51896135c02180a309ca11fc41588311006491c2f8940c8cff3e5c33f47b5a35650a43da51ab919a06149c8948302d1467e31a86370fd60c9c190860112da480c2f4467f98962f940ef91ab09ae010c3cf927f090220cc41588350fb61fc441b87a7016a467c2b7947b02da010c8ee8f87056a19fc7ca519f808649fc240882b106e135c3cf919f253351ec8ee527f89ae1e7c2ad919f2d4a4772922c839105a4e1a8eec0431f56475623f81812a1d296e52d896d03a146ae06d8be4a3271acc397507b81de06140b44be583be010c5f28f9720f65a5c84f507b9896077c5f28f97056a135c0a18e3f0326119c11b8257049e0724191907b088a422417781d50fd6156c96744bd897a436e0ac801104f931560ea8c5497cb312c5f28f5329fa20c492385370a6a05b40c08713213e0ad46bc8d6b1c7d37ce02181811be62fe269ec19308ce07425fcc71b0a712f9662581df09ae1e7c0218d3d0ab612044158835106e1e9c05a818121b60ad42338e3f0bc61784b4f8bf717ca2fe43af96b89a7b34f426b879f0086464c8cf969b21b5467e26b879f056a064c2338e3f2d8252f431a87eb0646094439582ef06f20dec21f84450a3e506c20b81c901e204442815193a10e53f4415883102b6491c8558535230717fc9f1516daad6421a69ec0431ab2355423f88350f4e02d40b6818102ee3d3c7a382b508ce03bc19390371a79457e18a85e89e2f0ad4acc4c4b83be312c8af800d1f2e3c5478b804308fe20ac41a88370f4e02d4a3d817723be5b648a4515f989600348578f9789725aca625c00d1f2e312c0ef800d008609648af80db00fe11fcab48faea2bf312c0ef8259001a010c03f8e1b88fe55a48504c4b801a3e5c0ef800d0086312c06d8f8b1b1e362c23f8833105620d43f888370f4e02d40b6818102ee3ebc7bd846701de40dc69e8f99281251ec7e1915f1f6d312e0ef804318c6003483e8f550162312c84582c902da003470d8e170086119c23f882b106e05dc83680ef206e34f40ad956b216a42a48afc4b32dae17aa625c00d211605b4006804308fe20cc3ed87f10cfe0604850467f83aa38fc2338237064607a4166833b04ee0ebc20b41df850219fc1488c4b22be01540ef82571a923af470941df989619fc1e1916d01b6077a8b6cc4b0cfe0a44844515f989619fc15184be98970a040918c4a9c2701340a1914a9897384c140915f1c260a0433f82910546312c839915f80aa09642b7821303ae15bc26b921504b252c4190845d05dd3bb626b879f2d75384e33f83c32afa0a04091867f05220034845800d01b63e6233fc67f1c260134140814302463bbc776914b04ae45b41469192a23b03bc0c281169c2719fc8af911d0086384c12c84d70f3e436c06d8f85051a3e4a86dd3cd21b5457e33f911d05021f24190832708ba11cc8af8e1309ae15bc8c1515f85020c9c239845d06421f240218e1309ae1e7c8bc91830ab61204415883722bd460e3f5863505de298c11885e8a2f341dc1469084a2bf51ec06d8faaa1b754447a74e13801a428406d8fae8cff19fca7d915f04ae093c0c982810286119c0e481d11c26135c191844505de13bc2ff87eb29a212d495d92170cad3b26282811a9c27003447ad179051a468a33fc1930cfe0a0447a8e1322be036c6c38d8508ce35ac191834b04aa092420b843f1d9135ae2338323044a135c941826f074e0d1c08d8d6b0d7a141434e82ef0af61faa709c2811c1e384c2338e3f0646089486d834b1af2105c392843f0782443e515818ca1b741ec146908891eb436c33fc19311ea0a04059915f04a2096426b867e91eb23d4006915f04b2036c760d2991f153a76760828d1d3934f612891f5145634f247ac19322be02cc006910f09ae0a0412c82510cff119c3cf867f2d820c8c177837906f6111421f807b0392107420b810d0e4a1cac08881070a3e4bfc8c185670bc6076c47a8032a30752f4a65515f850238fa887d10f1e4145668ce828d22e94546892828d2231452e04b9263064d4476aa78faca21f096403f50db801a3e5e7de80db215d3cae7a4828d1e953ca60bb8f7a9e4341f4146908a9e3f139c0ce93d29def4fdc4cc86b504293ade1c18d25064a3ac621e865a9d5b099425b4e7d897213ba692c2d91a4939ee19c96748f670ab4021802d0f6605b4a0f4e618d1a2662711c6d70da617b26f3c469064d35261998337041d22de23488b69a5712d4aff4d2585ba0e0a4dcd4e320f109ee038843b04f5230e3c18f4490f747d41904851847a528213dcd3904f5205e26284f08f3f12cc277427b842a054e199966c805b01541a587b3236a00b40ec927f023d04b60398eac818b0ec4a7f801102a50036006827b264a003413d94df025a1274062969f178509ee096849d018a003413d879f288a5a7c32087231c4e39f23cfc27b025a1274062969f1a5509ee0068f23025a1274b4f827b04b2) (ReplayFast.packedGroup 6 0x395ea0b8f2b01e23b22718d50711ea010c7188e5718c538c64f7923d037a51240dc81bf2a0e4c9416b88f5056a38fcb608e3104c23af272bc78320d938c64f7923d037206fc7919507264a0b5c47a8043056a38fcb60823704c238c41f88e6c973f02d45cf8f209cab4c9416d8e571caa51725d0c00d174246ac233836322a12e7e3ce87a12cd22e7a933c06918a251240278d492425477e3c19108a2db010c631467f82fa19fa792cf251e4e0e0a8accd7f1cdd0d8e0d38362a2af1a2c978506d83024b2a835cebf051a3a6a795c35d140e18d278ec7e926c9379e15a8de69d7b066c4438e2d24ce395a718c19b110e396c9338e309cdb06ac7364ea582d605940c483ba9cdb01a4a7b81a71cda4d9c75e8e6f1e3a3a947214e6d9d7639b47208ea51e353a5e75e828d1d2d3ca624593649d4b17f4aeb4e1b893e477a70bd159054e0a548ab4e138d1e4aca6bcc6890c112e869bf8ba0973f47ac0ad91a291eb127403491db001a51144f792192a0e3c8c0cd95b911ea2e7c250917521fa450c2b093aa973f440c454914891eb456425088f49187064c1a584168f6b2e746688ccb0b662e7a2c5c6c10a0a1a742bd402d9af2162c01688c303be00340218e171c26095c027800d0086536c0108c63028605b43d987b526ad384e00680431c26385e23f88350f4e02d43c1867e9c2736140a1800d0086384c9b28561106620ac41a87db106e1e9c05a816d22da3caa709cd8522de5a6c8ba4d798b1600b4461800d01b641ac7d74b098f0643423d9c18102ee44ea2c5c02d118600340218e1a805b2c24b6188c30f06077c2d088c31612384c016800d24fd00b623382ad001a010c0c9834b1af201543d996c101b6105c124802d0e0a162c0778f289c272c24b61800d1eaa385c58482ad1186077c2d084670f06416c0c9834b1af235ac02a87b3082e1c140bb824920da03bc2c54b099c262c240ef85a10af2230c0068ea524d6010c9b2882b106e20cc3ed8561001a141c65884b5253252843c190fd1e2616bc67852998f06437a935c0430ac24d9441987db106a1e9c05a816d028645b46c2882b106e0034795516d809a0754a50923b046e0cec04b8021022d3caea3d919c9d4b1e0c8688d852d4a45d2709cb0903be230c006804320fa4d944158835109e1e9c05a816d118600342338e130f06416a709cd85028642a40e48d8783362c8e26e968c96132c2400681df1186036c7c5804326ca20d43d380b502da20c492388330fe21f6c2b0800d08ce3e640ea94a10a6a48ec11b871306760c9420d82cd075e09da584c8c303be16840068f5520fa560411e92cf03aa422a461c1df118602cc752916d1b0e3cac6c182570502013c6a485a10a0e4d04190847324d6384c58482d925762c8c0e281c1154a1b648a54e13801a010c584855b090220ac41b8e1305224674afe91a89c274764afe91cc96130a0400680431c262c24418873522c92e865d09195051a45ba795c00d1e5600345d0916e961300349b2946b161149fe7b480db20b53a9605988c30502077c233916d26823a92591cac5164616cc5934ea5a4fe0034752818922a3591c8a84ea58a0e16842bc8ea51622158425a8f20a4ff119c1409341001a46ae868828d21bd45e603193c6a2db361c06d80b3118600343e28f68a2cb095c9978211266e0ceca8a4ea58a0e2c826c3c8c3001a361c82d4e13a1ea0a4486f4b09a1a2095c86f829100fe43d212ac25504920e0a461cb0900aa230c14081df0b42036c0598ea504ae45949968d4906a215d43488e129d4b0a042d0800d008600b47524ec18d0e5892016cd8b00aa064c2338d79069600b420b8249075e1c142c580e901de11fc7bd882b24220562752cfaf05223e622c5c117023e1af4282872d0d26151c2c58a2b088a0732584c8c3001a036c0598b091d4a3b04795c28d05464652760c00d1b0a3c82752cea51f152c2605988c303be16842bc8281001a064c2338ec1028634f46c28e3f0a8e49a479093650ac220ac5848b35106e2ccc3af85ab1e26479a790d1752a1e4e1a760c8c301b600347604ea581b60a8c7d748c38502003479088c3265a0d2c7524f21816600347aa8d6baa1e53f2461c00d1e41077e0ef88c31ad63cac8b6878301b653d4021951925d2141c15a847f17e220ac25a883728f643ea8b6c0b32a353cae46181df20b22f965f2946a9ddb4f2ca354e3780de12d424a4d6b9186077c006910302fa1f1488148c39ad654946b581df09ae1e7c46180db1c6e3bb2782d4f1045e0e0a71bce371ad6077c46180db0502010c2ad8481105620dc26b879f1e0a38fc94c4f058bc6486271bc1df1ad6230c06d84d70f3e38dc776c7832d4a3d9271bcd6b00860a0405986350e264cfa461ceed11860a0471b8f2a9ddb46ac3c18f050086156c240882b106e15bc26b879f1dda0a348b6510f82722a72782d1ab0f06135c14086350fd638dc3e4910f25da094493f8f0508ce06241919179082d49fe93f828d2c8e418293fd64720c546ae26b879f0086415c9e6956aa2f30edc177510f89ae1e7c8cf4f05a2f20a4415190729c6f09642b78e372b5935ae0ef80431ad612e42798265013a04dcb4e8149028206f40e38507271e4abca2b8b5b0a7e32e2752d0a10522422a6b5c1df001a35ac75280db0f063da2752c00d01b63da46c3d46b1062))) (q (ReplayFast.packedGroup 6 0x119c15a8416866308ec1984337866e0ccc02a8214a6ff08f411d8d72a6fb136c93a5367832a57129afc2d51d514d5e0568337067211dcb07533f828639ea5e6c3b117994cb619a833308ce0ab420b530f866a0ccc159930ea647061ca1a530f88ce105a986c3350672069c0c48162a5e31ca416052eda5da3a241468ea8a5db0a641438e82a59737441438ebe9d8b3b1416882d31be94ace3a487769d8b387c1678ec4989f0f741e58c4ea5471f5c0f4526b815649aa74ec2af1d3949ae025926aa5330ac474ec2571d3949fe93f8e8305223a3293fc28d05463aba491c2df124549ae19b833908ee4e8a933c68d0d421412586cb0d07a22be28efc119073a047a882c29122093c1e03a8477015a563c9bb8f06a3bb484414991dd2bf546ae28d86992951467e2a98598a2e352fc19f5159a49214f28a8d1a52cf600048b88880a0d70a2c9d4500d877605a2795cd4904b2372a793c2590ade467a0c7c18f2b893c8e30183c09e435b4423f48b7855a22da548c28b1e692a3e5488617151d3c7626f85152ad61ce4435c83d10d6150277dd4812ad53b2692693cb02613b1e38b92a29d2f0acc0c78f009d1f0e541204c5182fe297a599c6bf06b5173e3c585ce95eb1fc43d29382943b17f480c4963808257da449c7b1104921be05485fd03aa3a3a33fc7cd10dd122e252942088c717f4af8832886572ccc56681e515e9093e4b181e512dd04ae095851e828f05c41d881d50bfa0a2caf2937a82530ad423140d180d253dc33f824f025201340688257028e0cac24586850d1e1a4c6ee8f2726be0abc39985051df63b1c38f8293180d0cae6ec892b1125051e09480d12892051c09f8257009a0cac127867f29ee3c8c99295c305ae3a5c2ce930b09161a143488dd51b9215d462840d1825228740684e49851e528250ec04d0f1206449928315016d122e09480692672545c0a3936681a304a403480d1093a476a068d4f70cfe03440349011049e411c245925a81a304a4026832b0cfe01a491680d11b622872068c9ef02520134127867f1ba237549f480d0943b04a419594f700d20134916932505ae16741278579059a19fc50e900b201a31462c1855d0cbe347a50ec5f32486527441990192036225426f85830cbe1932094ce492b863924a248129143a314433f94f71bba376499282d705b6484a724c129143a314433f94f71c92404250ec67f093a511450e8f23201a56e4250900a943b127450e932298a339246284e5b82b620aa628c06918a2093c33f8e5b2892351c0a08e5d264a541c79182cd05ae36b474b8ebd09c6029c2fe8ec90aba197cb2b937d1056160c24080471fd13b266e88dd52425396e094824f0cfe403c7f085f3008e541c7918ff3201a595c2ae930e825304a4724c04b00d257a4aca932513de0c540da80969c8f392472383829cab0acc1904a1dabd20c549924129849e19fc03494f70252411c6ee8dd918a24c9479182cd05ae122c9098a1c91eb17dc80f448babba407a094c48b264a3c8c1668129143a23d2245c24f0cfe4c94a838f23059a122c27180a72c92138c820901d26ca17f4b1e4a1d893a19fc50e809d046e0c7480d84a120310c76024828f063904a624e932505ae27bca7b81291caa57bc9fd958e9cab19fc6d8c49f095640e247ac24f0cfe12ac820448b9ffe52747fa424f8cfe01a4a828c51091623d4a6d87891b6236bc130824f27ad23d624595050cfe27bc91e9219033606f424e94491fc21f0ca838ff28917541433f81dd264a27bca9284d705ae06ac24587891caa396c1308315015217f4a128e5709c61c4ca5b448ba43212744f7819b2a0e541433f94f709163fbc3e190008917486424e89ef247a06fc2a381ab264a0b5c16695072a4a01a462895050cfe53dc5cf882b09160c9c1308ebd1d9236b2245cb9f1062491c14082b511ea122c80b8fe3204205c45fc4ec98bfa595a6d6cdad1b560e0a75ecdb91b6a0e0a685c7391a153ace23d84c3099a18e475986369d3b013c6a44e9780d2372c6e693669cb74c9416d94f71bba3764a2e4e55a64a0b6c6dc8db528b938c639a87d88917122c5cf4ba18e72404a5cfc04908fd23d67fe8f1d11e92c26b00809c91eb3fd419490008cff01a4006932513de0b6c0d58e310cfe23d4a6d878920d63a7445d48f58cfe0a04718950713de066c99282d711ea0034584825724ce39243e18e76961319fc718932505b60b5c47a800d174241ac74e92128cff38c44f781ab1e46541c99282db05ae23d4006804300d253dc33f832b0286536c3c4826106320c54709942507822e7c0b687b303a210742a3872c8cff38c47919507264a0b3447a800d29ee4a648ef8e551612095c8b6807f0cfd395619480430fda1fc441787a526ca59bc05a4e3193de06ac7919507264a0b6c16b88f50086135c91e8547037a06fc0dc94491c620a0419382611c2650941e08e570e5e105c1ac8e5b1caa39b60bb95189cb73c8c718932513de48f40de944900d206fc140832704c206ac0dc854705ae509416d8e1309ae395c39796c126ce3a5ca8388f5051a4d9472d81772a1d395e31c86350c0215ea718c9ef247a06f4a2481b9037e06ac7919507264a0b6c16b88f5008638c40268789046e098418a8e13284a0f0472b96c1082e1074068833b0e2645647368d7f1ca939b69b285612ac9) (q (ReplayFast.packedGroup 6 0xb9216cc2cd207240ec81280072031031624e82cd01a2031481c903b1faa157423e88331002225416c903d0cbe17cc2738ec7218e193c81f87130e6e11cc3be42d99b8e372416682d905ba484c80c949d0bee402c027825700fe452c8178281246d0316068849d059a4e446d28fd71fb236842ae847d106620ac44a87f110ca20dc3268fdb05b20b749098fcf293a3f340278761018a3f2a326c65f0b0617cc26f864c8ec3034413993132726073c7ee844b0e2e1b7c3358760a62703446d08da5034a4c4c9f340c5a42203446d08da5059a029c0a6955b1fb60b6416e92131f9e500ca4e819b1f9a013c12b807f22963f4c140817901894e4624e84c5272252b60ce8c10a9530e0434986d315f25512a01d403039e01349318319012d4e46a548fff28f6304441c819b105a4e44a358feca9531384052947b295a20e2a52c16d0395527e6d88fef1fd23fac8a88feca85701a4172541f854250aaa0bd4a504254f268df91031c360a643c150bd8a0e34c62bc94791b6232c2653c02d001a12ac70d4ad78032008404d48c1a792555a454c2a1115122f627f82e690532be493392a084e710e422281ce807f12d4279803f15ae57bc11886d7096a01bc24a8d8509ae13642628547105202640278273038a10e445e4273abde12d403784950a8e09cc26284d909ae361436b8231007e20a404c804f013a2b5c28388c1217a15e4b0c9417194e34c4a0f949f0b7a33c2a4fc5071965507e28385b70b8632c2698c5071a6233eaa0bc507282e507c67d948d8eae3232a0fc5071a05505ea0b87550ebe33faa0bcc910ea6322a72ec5071a6332d428385b919e5329e25f9045054e47b24eec3930502141c65c8cb72ade0f8435389dc961f149c5554a95a82e141c54a8c7c951734bc6519280918301bc25a8099009e00fc140837906d2111421f8e5d039120a63a282810292070c0e381bd105247dc0b28447087e1a2c34c89990e5a10741ab83e5019609845458ca311822c3a651cd2f1a612a2e1408b45118302cca0f426183ea4a046978ca283eb1d4c3ab874f194d00fe25a806f092a135c26184c9007e486c027931d0132026c4958141118210e4223843f09e6151c0e196190e8a47dc0f980330d161a640fa872d08420f9454580cb16a60982955c69d23ed00fe01f84d909ae12d4955948c917b06fc45e548d813a0c541624d318eba34c2697c75f0eaa34ba54ac5070a4e2a52a0bc5071919328e3a9874d194534be3ad8d2ea7f7441c7699044a7f3111477452ab807e57bc11886d7096a01bc24a8d8509ae13640a492ab09e6151c0e3882923ee10fc345869906b21cb4b5e52bfa05a44d4877942b21352d463a68c98807f12d401f8b5106f20da421c8445087e4aac72ec4b500de12546c284d709b2131404c81cf0032151c0b5851b03321a2c34c835927f52d4601f8ad71b0a141c25a95ef16a202742798547217a586472e42738caa09ca85ec23104ca16341764e5d980a2a142938bf095172a2c5fd4beb86ea1a8428d4b51896a4aaa01fcad72bde08c436b84b500de12546c2803f16a2066c5f58829117b01bc04e81c906320e8417688bd04d5309604e81c906322fb61d095ca97d7141c26b83690872111c21f8b5706a607340e483e50a8e47dc06587310d1626645acc26118122d4e3a9875717d909865f58c250ea2309a01fc4c5007e111421f8166807f131401f80f315ae57bc11886d7096a0e0c909809d04c20b925a8cad71b0a141c25a806f092a2d445a98b5786d2116c21f96e296a32b5c6c285072bde12d4037849516a2048c5ab82dd16a74afc5a94b5784620bbc2cc837927f12d46af78d85096a08c417482e512fa19541b48439087e2d5c5a8969f16b20d4c1f2875701952b5eaf782310dae12d403784951b0a135c26c950713de034427f81ab0a36066c72e868b0d321a841c19213013a4d2c1d083a907365a7c279872d2ba60b141e08be30836032caaa941715ae3b4c85e5417a83e505c56f4ad782ee22a456b8add06264392a41c0432b6951e6aa9855d0ac2403aa37c4db2645518e02694d6a8c3127cb23545dab2a012c03781c301315126515888708ca07429e1c6530462467a597c515270e2cbc2a1511787a24a4a78cc19724e53bf603990a501ad21262f986631e311bde0ca91168c23012c77e454b8a96184437b8848a4630ec4b1b881107d9403611685550b3530ae14196289823139428a93c32a452a2e5458c2b25be3022545c5210a4e3044604929115150d0e07d8342831b1714a3a413f8a0e03bc91880af15f2499c932804f26b20634088813f07064a840eb821500661b0497f418d8a0e03bc9329429031a141427c900c95f31a14b4a4ad382ee398a1f2cad307ca2be457683c715dd2be61ec83cd15f15116a228c970eae346aa22c75f0ea6326aa10c0550696085aa0fc3e517973f9c0b98ff896f32f2c5b582f316f12f2e17b8303179515663008558a8370df4a8554178dbe40c227fd25b088a034a0c8c191286904be27f812f01ed503635b899896fb12ecb5f4b7796fa0c4c17f8b7696fb2df417d8b92a1b71f343f990daa807073c0e5846703314fee3968418a7d301d424b53db9d5254146b653bb866a0ce40d3818502c54eb60c993949db307541d8804501d6518476c53a38d1a1a8419983390a0a047a9cac3350666) (ReplayFast.packedGroup 6 0xf94112808b082e0da41724417844a105c1bc82e4882f4c0420b4523996a2a742928cac882f089420b818902da08943c9851f0bda09ac64985228c4f189c3b08c910eba34123b0c74f0eae323a313ccfd19161d4467f4523844a05b43c9851f0a0e148c313951b093e385c6048b5318051c8e15096648c4f1d8424f8bf10e4659948e3452382da010c1408415016a148c742849f0ec117b6112825f2c3220a4021930525761a2434b872d0a461d8424f8e85016a2a544ee830719a239748e145238a462d6a20bc97d0391022e11281410292070c0e381bd01161e4c172843f02ce189c12f82e90cae105c98281f30d3a03da1f2c507098a027456b81c3038e06f40b283e50bda3ae49fb95da8bdb265411885ed0af254d425f93c9054e5b541628a9e932b0b94313c2c516ad0f9604e812b038605240a09229009e3bdc04d806d07ca189c3c9c4471c261bb21f2c0430ec2127c1f28e85050202d495f80dd0f251d868a39101237a42b4a0f91e68c4f071c0e18137132a127c29180430ec2104431396a304291d860e381c317c62d6460180b30ec12f8e60480b31655189e41a87a7106620043898281082202d410a855b17c6189c312866f19d52f8e87e817322852d663a9948c932b010c5ad83e5082208542ad84811062215c65c8cb30ea614b21f2cbf101662c421dfc5070e622d6404e92290292070c0e3812b07ca0efc0278ef71a1226521dfc2cb1182300c5f88c0917ce1d5c1df43e58292050422387470de21bb43438e13289e2664163913f1d9a0f942bc88c12a6a3b4c8794b59844a2f8c5f68731184a01ac0a08099009e32ec16588c116b226565ad899496b31cc45ac83be932b5b4c4ca4c258a3e2fb41128731197634246128b5b2da534263988523077d32eeb0c8c938bb620a632b82e88a47098464943bf893e440406583bf1da507d600d80c509d2151c01f84d70286476c026809d004201a4036806b1976147c291882902da07140c981850e62309424f8d0917c607d406591e7228e1c7c1df8d7e83eb07d46494d09ad66329a649ca8b195214846494c258e6200b44ca8b5b17c7111c1724995805a010c74280b5077e032a414c021009a050c08b8119073620a21dfc2a9053a471a00dc0c509d2151c01f84d709b2006c1df8143132a02740c98315058d2d6e1308a8b19090efe28383bf19662d6c18a8be32c3242f465a8203196216dc82290270cde41025f1c31504be0b125adc07d013a2e640a08149038e06f4095831118fa2d6c65680e7071e10a4ab987b1255e209465c875708ad0efe24f8db1207e40ec7f487170a6a2174417948723a2402c2ad804f263a097c9148ef70bdd006e06284e90a8e00fc26b84d90036141c5f183bf093e36c4812903b184a300c14d83032016097c5d543bf996627cc5f8830b077d2f8e09190bd04ae4d04307c1c701390efe7f28c25205251ac30796a8803703142748547007e135c26c84c70286476c026801b013a0084034806d00d632ec29183bf073620a408c81930e622f8c6988123184a127caaa8bf0984b409481f866f20752f8e12b825f17c64104824867120512f8e6d8956e90530ccc0a18af9022a30921dfc04d02860b3408e811724ca07140c981852b0a0efc5f1825704be085c17492bb1dc620a25f1cbe3205e40cc80b9009093e527265dd3f70752503408e4c25a6b210e422281c8961f0ccc1cd8886932b0314274814323b601349d18995013a008408c8445022e2be41cd9358932b031427485470286476c02681c9184a00844ca4ab98e2e35fa558c9ef00d24ae254fc5071801105e21f8b57083a105c12f86bf259a4c12326c14303260722291c1430c9a148c2908525153d1d865928cb319f6070c587464da3b601ac28f81430a462ac42938cba8a4733440a191db157201ac291851f1a110b660c08962818b031427984b9007e135c3268761194e0b646a34e67853a5a6a16cc49d05b1351e8dc80dd21511d8632680c5008613cc24e803f09ae541c16c8e6d2285193606284f3093a00fc326950713de0b6403484ff001a010cae088350f4e1d840b6818102ee05f47349137217e399ca248143044a4ce2326c0c509e612e401f864d001a028c24e82cd2b8220bc6a380dd214e001c8434d47a12613944228ceb8bee461a3b0d61f016a0a848c3464d89e6127406282d980864e1c415884f1062491c29b816d09ba1454a2b935d0a8509ceafe93610c99031627984b9093a00fc26b84d9018a0b64139857928f211f4415883719d651ec3b08d0e99d7136426b84f3093a12e401f80c504e615e4a3c847d19d2141c0a18831248e4ce4112826b074256ac0e847619fa23f5c3368fd884e7136426b803f09e612e4062827306d60da4a158d4684e7135c27984b90ec2131c26c803f093a031416c82cd04e6050c8a5883310622254923923719d655046e68dd50c9a377291bc439088a56ac0e64ceb89b2135c279849d09721324261803f018a1d841398143229620c439a8507012a02340a08137009e0b6490994f103ae03a46759507289603dc345869d0aea084c10a82810676527c023810099d7452c4158837246e33aca3d8fd8a46f20dca3d8fd699d733ac3368fd12ae6548a8a5d46b08fa3fb42ae8fea90cb20dc5194273a95209ca3b0c04f1256023c985427384e6013c9cd822527ae)))) (q (q (ReplayFast.packedGroup 6 0x4392913c14328c5485e90c8864a3db199436f8d2ca3a71c5c29c4e3d81b6408a458c0db1f3d1856051806f096a3614872817d1b32458490d804f235e22c42ae8e3d2122389c41584e50c2a200a597c4b5165d38f62ae8e3d23a246b46c290e4965f46b424e851509ba474c26c84e920462cbc02194572a32066c09b94a4a3a7474c8d651d9ab5656528e9c49d23b2408c92291d2a3b32c4c99190e52c8e44aa8e9ce0121221274519805901a613740cd8b2e924717fc06a82df124654e406b865b242e18ca8e6c6e924ae1acc31951c78a2a21aca3d51c383fe34128dec223006546c635485b70dc5204e0ea83b124620fb417b92a31025465603784951a560264930868b23ed1c1e3838740a31f17dcaf151858a2a14a26ccc5631b3145f611282eca2df02b491f5151a2a221948b5d46709b60adc05e8015247a454e0dc80d2a2a33e4c8a888330fb61fc426c8b132b863d8c7c280450ac609e472482cd046e035c9708324a2a3570ca438f848c43137428a86210a69452e45c80d300e2147a456c6ab28ea51a4456513ba4ca4d3289ad47b2796490a880c5fd28c943d623b84ba8aa315440ed50ef8d3a1a5c29948518076214285ed59d0a791e8e02487a28ab313742ac4ef38d0e3bca2abc03103b61a7434b855722f9428634e86890a09426e2d785a3171d40ce2d78bb89f5f4cac92d4fa988ee135277dcefb1f522edc2d28bbc9f5316fc2d98d1e9a5f34bc3714efb8b8a16ac2db8bb49de71a5c2be48c78bb64c1244cc6430cf91cee323867d8e7619dc44d88c68aab191433b889910fa4b642c3867d0dc5065e116855503b502fe0cb80be96b34a341dd80ef0a622d62778c4ab06610f962fe83e49d9b436c44443e58cce0f923eece490fba3bfa6a3c65b0cae08c42cd44b79a8e46f425b90ef1b0a3ea4589902d006e12b4a8c8177226a036cad2909a9d0b40dc5ad4d47896e43bc6a38b132059351e6a389dd1f5119fe28a93b70cfe150a72ecaab14f617145564e1781d605c407e416f81d6011c0b792972b81380624f947a896f380425b92212059380624e946b1056380470b817302fe44d406593732136463c05284e5100617dc9b391c69c2f12743e24e01a05a12745f244b7816212da6ccc2a7290512de816817d008e546425584ad23863ea407c8d9922d6097c027809d096e04ac8de85072b0d36666cc902c94e34dec53896409b333b4c1539219238d351e9c3882b106e127c26e8b2f28f6066c4f7909a817f136c15f80be9a7f06541614d3190fa2262697d5490ced342610e82f7010e0912682c39b140d190632091ec99d708949fc4cbb86660e6c1c14cb5888e4f7a22cc41108ab07fcb17435f88b20d7c22a4ca58eae3472649c3e707aa311a60bc6ab25f651d2605d2a522a52d566058b550a7e305a629c3c707c20f6462948c184c24a046978ca4907f2194aa688c12045173e2e7883e992308e411f84be8a4f4fac29342618e6e09825a8c75516a109362509150825b09340964c25855a565a604c2311c01300e69d8d3e876710941d948b1a6ae22c2464c4e71191222e141888a83b315ac0ec4bf1832a4c3a5f6c0ef28d92f9e026933e8d9b0e543664be389c64dc25adc1931b312d66057944296af02a49cb489189c622425a9c5fd290204c2558c70709a92a7eac180a101ad2a560c3952a9153129cab5486590ca46c454a90a11152037c7d748a9952a428443291b11152136455848a9953e474c2558a95214221948d88ab116264c8c45490f4953f12e4276886523622a5485084b9153e02740e19595156303748194a9f897221948d88a952142097c8b7804901ba40cca1a945d02da473424f9518952b3bcc7788a95153e3ebc99289ef0972006c0d681ab09da4d2c0de809c953f21948d8803d29fa20c439a80e120662c4c9b990f5227603acb2a4a95a3a612ac54a8faf29fa20c4923882b106e55ac29b91cd1172066c0d3913b0f661f0c8198b1321e92a56a83932513de44ec00d819b0f8643d46c28191239a40cc43dc4dd165d219654a8faf095a00f443294fd105620d43cd8ab12066570c8b78b1321ea04e454f90a100b621ec044823d23a52ac60168a9f80ea48d48ca815b23b12a5643280d1096a2a5426c9033005a12ac8e98265105202740e3801b06492a56ade8865a39a127c54a8faf01a2428401680632066570c8b7804908fe21944154a95a39a277624f9570932b20b4a7e473d8e7a195a454d647227521ee26c879f239a017458990f5094e14545198139107b20f442b852a905312cc279479381aa0b8c9eb45ed909e58122acc4a71df5149e8c29195050e46c2275c25f096d07660ec85930ab1123691a807105be394c43d44178be6522491343e58b060b4424643bf8cae3b8c99d41f5a4ca4efa0e5c69d2b5d031625984ea8117072c0e683a3029500fe0b695948037135c01f801b03ea022c0688ca7001a00b4091849f05021d82045c1f50a0e006c06284e90a8e00fc26b84d90116541c4f7806909fe06ac558819b037206f40df945b009e027411283bf07ca105cac985270bda46dc76a8ed7269517b62f6866f0ec1149e6598aab0a4e33ea3b0ced321f917b61509670882f451c88091bd1152479a1f2c3a9284a26621dfc09d093e31f45888cb30a4602cc18986d32c3259ac9a5408b898e131426184c9077e) (q (ReplayFast.packedGroup 6 0x2b66148968e95a710e41178152957b1b6436a8b3092a31b6459848f781a212ea40bc39d020e2f822c3c07929f1132621e86ec821726bc08582278382071c58f41758bd212ea090c87d0b0d042e5ac839d066605b440b810b024258041ab81bb0d0a1b0c22e825515790486085816d16b206ec51f410b902e05b447b8121102e13244a8810b08ba05ec0868107028643d41138eef1cde05d46e64227873a054c113968906412b2e7fe817920612af651f81631c5e580247bd3bd016e0434b00445f83ae084a1bdc37b03022b4a090c45f02da2d641ce81210d860d742b7835711ee06ec51f93bd06f600343d9437b86fe0dec6d681791b8923de1ce845f02421b0c1ab835d03fa205c26483210872054c11781c72d0e38f222fc39d066609641aa868508ba47d2090c817073a0ccc69c88f70bd21ae4b17812127ee075c22f48f791ee205e0b6881709b22af240bc39d28fe2d6408581c708ba06ec2398817063613240bd93f715962b7c0bc839d1ffa2b646d64adf82163714818815315b317a4b43919495972d640e3845d0376205c0bd8143030205dc7318f7502a60b5c06d906682f705ec0be906c82f705ec5e5481782da205c0b34abda77a49ccb004a4ba1e605f481843d595b22bf41ea8b28948f2af40638ae692a3071c27948f796e60c823dac6d30daa1dda085c5a100c2042a2dac5b5162e2b0c47b85af232a2c522dac7b5120a2b348ca85b516711ed62e385ad11d6465456545c1983a1ed45ce85b10b922ef22d9c5b30b822b2c2d58acc8b831714aa345b3959e2d042d78b3a869f18e46b0941c8493140c38886a2841b1b5421e8152821717041248adf1496042c1908209135e2ea42e28cf08217292c56f85c116b20e7418b843916e63bec36183570216041c9de820d045e054c4a885c50b6631cc60f834f167125464a885ab15962dbc1a78b8692a32b345c4834f16e1083652389510b5625544ab820c92a3254c4a88ed0948f17142d98a49148e3b42525cadf177e2dcc77d86c30216292a5b9c4390dae08c40a94a4b8b824ef45df8439062e2b7c2d08b59135e0e7419986c306ae041c6148a4b045e054c0e38c4318422dcc2d78c2298872e9c62185af16760d3c63a4c4396820d3c63b4a4b9496310c2d7895912b60832621ca5314aa0832525ca4b149a0832614c6d71a4a496260ec7b5173a34a42da8bc0977f2b7c0e0832115be09242e085a1073a0ccc0fc82090562017c51e8b352a6a3bec69186d7177e465471e84910b3616743028eb6977f09245ac8c7125c6349c1eb88650cd611cc0654adf849217045ac83190636081456f8c711886307413a81c1277a2cd41e980b3202d2b7e2e08205073a0ccc0e3845d240e34321a7c0b307a63712124c5c116b226bc1ce8333069e0c6c12481c708ba06ec0e08473240e32ec70986ed0db21a1456f85a50b6e33e256fd23d0e5e2cc46628adf07d60f4c63d487590ea30a466685b7199516f62ad91af20650d3e264855b0b822d6422e81bb03822efc26184c502ce330c2de834e82f705ec0bf81791fbd05ee0bd906c998b15744324cc38b820e740fc82071df61b5c0a98233232a2f84019434f873a0ccc1ab814b0d0a484c0eb834e8b7b4cbc2d0810d0286084c0eb81530db21b5c24d85bd097653525f0c3570d1603da2e0c5c1099313245dfc1c709e117061ce83550d0a2f8422e81528b7b330c2d385c10b7a2efa661ccc30b6216d45dc4cc3976a17246904cc19982330c68f85c31a41330e2d885ad1a4533066628cc10b56330a614c5b90b7a34a25f0c39d2c02041c086962f06ba46cc6fb91951df52b7e6148adf07ae2f828cac22d232946ce0e39686a35f16fc2db8956a067256c52a85bb14793bee77d92011a4640cc6905195846638f25acc1bb0382465421b8b59262a4a325acc4cb098a2d628d6c43707752cc655d8b2d0a7e2cc216bc07305ae03628cac39d086e0d5c34383baa2c3037482a512b80e60362872c48f0a39424606f8f408acb19142b250238e3e05fc5944f9f81be3cfa768c20d06b9089e1ce8333070622eca0d8227044638f608693089bef089c8de4bf3893e14dca038a32965f00e4b2a48b1a9e6126a41fc6151f3e12b430a8f9f007a54640b6883f22c222c484896091c7922c630a8f9f29fa20ac41b88a9235a00f4a8c8075117254340cd912b0f8605dc8728b13204520fe30a8f9f29fa20ac41b88a9235a00f4a8c883f21ca2c4c8118177225622c4ad290909163408c30a88b0907f18547cf94fd105620dc45491ad007a54640b6817d2c8e04e4811912b28ae54ac9b98511002a424424a805b096646bc11e87898ac202249b684828c2b20fc30a90910f1243945f980cb2452408c7688ecf165e02740a4942723661ce4a8389ef264a44ac0da81bd014237da30ac83f232a4394597809d026e485c24f86152359485ea35882b106e51ec8d6806f28fa4f628cac83f02862cbc04e483f965e20fc12f91af009e2fcc0659217235a01bc8ca8099092a4a44ac95217819646bc90c88650e621c5cb0c84a50dbe335a5f9cb2f2d3d20fe5f98b2f23b643949149023165e458490c8865107e158c7134615965e48a48118615242d2fce03791ad011e01ac914851f0a2a4864165883f093e2fca33fc4e1033a19fa914d22909564a9c8d7522980962a548958b132c8e) (ReplayFast.packedGroup 6 0x1e7c76a869f06e21a841ba8ee505ce167c28e8515181e2f243228c0c962f3b7c754828f03ba1a7c346857d0ac61a34350850518012c560df80d296030a3c7544adb81b637ea55ec2951d51280e55e829514052af66da82a91d5d2aee55d82a705523a3255dcdaf054a370a501c2931b852646257802c91ff570c74d47dd8abe1f720afcedf09b23b94056869f0d360dcc1b880532c160b9c3048ea91cd654ac76780d71f5e3b540b6815f09be571c72f45b58d1a0d9c4cc439dab2a34fcaf4434f9dca160c76a41119d8a3b949af8dfa821b26444c989268217013c9854107889204cc37686990a3902de32c8742812b02540858405080e0e7408382b9016e043495841078216119c2da81c7012a1b0c2028409073a0cccae7814b021a041c1a58a03069e09a41bf81111bed0d3e2da95cf021606ec0e38405080e2c045ff80b3157a042c202839d0b6a052c083810d07ea116c0a98467080e071cae781bb16022ffc5d3830301662aec50188fb069e44ac56d88ff15c92c060858409080a071c23385b52b9e0e740a5834b1406041c08680950d860fd41998bff174e0c0c6e08111069e4054636827518792b0e79b817d1ec116d60a18507073a042c2038143012a4ac42da81c708ce11ac202961308122c0456184b717fe2c7c0598ced19de1b7c32e856f204d2c060a18095038e58d45d34ac3821610140e3830317fd17262e48acf1632171c5a045c98b922b0c2e18acc8b9317242e28b1695ff12e42bd4aeb8d8615ea56dcadb15fe09d45724ad3897215e2088d58d02210d3e21c8ad329e1044623d84c3069e15f204ac0950222573a32ed02d0e2e40a2088c10b080a025474c865d02221b145758ad102a52bae22d810a95a31a4c284465d809e1972562c1731fed291e605829b148d254614390de812b071c04a84f28b6b1ae4085839d08d62662106c1e3097d059eb6a9166812b02540858405038e2ffa04ac16702161014203839d012a584c10680b6812b042c23385b512a202540488c0b08b6119c202845f02a63b846e082951d5525460858467073a052c1a58c0a82cf042c202839d05e2071c0b3814b021a041c1a58bff06160bcc1818ba704d2235c11289971bed059e085845b0376071c1788405012a0244046816708be2b7c5bc4167821610140a1809508b606ec0e38ac5080e0fd41ce83590d0a1a2c0b38303174d059e0a1808d012202544a880f702ce47dc99d8b54958b11ac0854a47851240124a8ca0316f225aca78494d89a2132c01948bf893e4092391c72318151976125845e8b6b042c20484050c6916ce0ce964a8acb097c997921a8aab0dfc6a143d59e6e409c11e9006849305dc0b98ff0845f130c266863a844f02ccab9420d821a052a085c39d16b2042c10681bb0382089c11796010496052a117c9af044a04340838a3f12a223e447d8df6844f0e74085820d16b2089c12492e3021a041c1bb81bb038228fc23a8767038e0ddc1bf8951045e134cb4394f08493089c1ce810b041a07040dd8b59135e0f5435c962f2c3a0d5c51f895103ae0ddc1bf822f09a609221dac42f076910b603e814a87ab089c1ce810b041a0ddc23a874b04362d644d7842d1a0231bc5d783950aaa0f4c603947f19ea16fc4c688b30fca226c67e8311048219e40ee860b07aa58022aac83f062233f2216c39d021608341bb81c7135e089c23a874b03762d645d38ced16c231b4217814f07ae1be445f883f101a0c0c96c8bff131a51fc67443d596260b2a113c39d021608341bb84750e9607045ac89af0b66089c2168713164e2b14353894d1166226c5928311107e19e41ea861728fe2c82216c1c1135e2c9411385b3073a042c1068377038211d41bf89af085a15542b28a0725c61d9c0eb8b3b11f638f45698ae28acb26bc5944555841a07044d78b730aaa2baa216c1c1135e10b4594855583824b8c47c88fb232910b61ce837703760b3423a874b0382071c10d837f066610b45038767252a50dc598442d968e2b4459e839505ee1552113c5b3073a042c106837708ea1d2c0e081bb04360dfc5ac89af0d7258bcb0e877106ae07740eb85b51676092456980732d3e089c571856516062d245688b430dfa10b458a45658cba2c9417f8565166e291c32390988acb185c35682ff0aca2c0459f86f9085a1cea59dc377003e134c94a45b580c21764b4f45b38b4201842d981c1135e2c9c59d8ac48b670e7410681c1135e1b0c1ab814311f2168403085b50b6643d48ca4b3b8b7e2c8259cc64705fe19f2598c12b16612b7617f8adc844f177c030420d841a26bc1134b158c8e0be433e4ae780a602e243ac86520520a1480e420d838e083230ac87519810d4626d863284930d44083810d066638f4b3b84cb099a5634124420d841a10ec573810b16b22c540b696012c1205b44d7839d02f6058c01093f502962ce40c0817d22c2185259ccb3916763f240bf8fd296772dbc59d8fe296df05fc80b8b3b859e30f259cc83f02fe3f9258ac20d02da10ec573810b16b228fc4a8c14316260dec4a88b1502ee03847ba4b159e72037c06b8fd292a306040bc8f3101be035c7e5437b907e06040bc8ff6841b0e740a9868506ae2d640dd81c1147e071c106837b12a12b9e1068b59073a10e40a981c70376070436c868506ae28fc598837b96260dea56fc0d305c9))) (q (ReplayFast.packedGroup 6 0x346a68dcb249a157441988010fb636d42fb88510c4a36bc38f82ad1b850bb603d82ed04b20ab419b831d8c16023c03d869b0d1a0d9c3508375066a0ccc0068d4d1b86369c0a5850b02722a3454983d10e662aba176c08f00f600346a68daf0ac612b4126c2ed09665a7c12642ed811e01ec0068d4d007a12b4240882b106e22a46e3424d8c161a6c346872d1bbe1c5c663415f84b20842086c29303aa158c2fb92430f4648ec41983d1231d042e16a949c811f057c31f82ed139e1a7c346810b0af601ec068834f046e023c2e386151c1e12fc0868ebb05aa0c742da410d81a218fc4e795ef1e06127c34a408f869e08dc1b8815f0c7e0dcc03d80d105de0bb44e795ef021612740478093049a0fc434a810d1d6a45e4741410d85aa04342c186071b8e0a34748469583be372a303c5831e523a421f8cda11bea37bc707828d07e10936350815f0c7e0bb44e795ef069e024c047837106e601ec06882ef0d3e1a34085857b01565414af48b13124e0a042858989049a0b54ac08a08849b3ad475f824d1d750d3e0af863f05da273c34f868d021615ec03d80d106ce0d3c24e86ef1df6383c25f8ebb03be0b546e5949d0b6b541478a434f80f60dc40af863f06e6034417783250c1e13ca176c10b09724864176410b80f6057c31f80d106e60dc434a8d8304ae042c25c934505de13cc19287750b690bb6346807b09720994b4984f30a8e16d20cec49f1b8d063e66f8ce50c2e33820c5d3cb1c01057e03d819d02be042c25c818a82bf063c5f58e370d360dc4176849d24425a7c376815e85db01ec350868d0a0a2f9c1768b9f28d638aa176c0d1105620c492382ed137e47646d042eda3b2371a0cec18f00f62fac71b80d106e60dc41b383751bb2387c7878e011d3a541424f88391d42599c792418f80f62fac71b80d10d3e1a341b9818f093a12e42cd810b0af6067470f8f0f1c023a8478d8839105a4bda0cec07b01a21a340ce923d0bfe135c31986370a8e22920cec02d00f5063e03d8beb1c6e034434686a10a0a2f9c0c7818b89de006c0c5418f9c3e3c3c726806302fa2fca0afc68d06ce01ecb4f89990d3e0dcc2779219098e006c2be815f0cb6166c30a8f1a821701ec94c82570215062e27784c709e61a7c34d83710cb2196c376876d064a2fac132952f2609057e1328606817f129c78e407b817e3a2403d8d73009e057c03784b5125613ba0afc69b0d1a0dc41b386a106ea3b540af8547096e1bb44cc851d0a0a14546708ce70ea6338a0afc07b1ae602fc744804f0d1a0d9c350837509e612e4377851d0a0a2a94046892b09e101ee4ee8ed5017e3a2403d8edf24e236f426b869b06e61a8406d8dfb015a39ac03a94392a1a14ca03dc0bf1d12057c02a8e3500f636f42568abd0f05057e305807d017e3a240af818b093a12ccab88ed48317062c76a84a30c161a6c34686a12d3e141425b872d0e2e32da0c5c07b1b7a4d5c56d407b8c1601f405f8e8900a601ec0af818b09662fac249418b93ba3b520afc37306ce09c498541118bba13ba03dc0bf1d12014c055860b00fa0dcc1b883751dca062c0af82ed022201ec49389970cc2532425b415f817e057c744418b9dca17cc26c80bf1d12014c9ab8dfb014a139c422882f249a1e7c76d40bf8316063c25a80bf24323b7a05fc18b031e49ac05f81dd0c160b120c7c18f06e61a7c2cf81dd0d1a0d9c0ce8edb04d60d3a0cec19d031601a405f82812a4a12e49538edf09de36f42b1892b009a389c71a419d831e3b9476a84df017e0a046fd80631d52075457f9101033a397a57fced500c6063c77284df031602fc1408335067207549c691010fda066c41d816b1c665afc25c8eda831f2c0426b84ef0bfe135c0c581dd0d3e1a341b9836709722bfc25a8edb04d6166c0c7863296032c0405f81dd05892c060c5926b03ba1a7c346837306ce4a9c76d826b0b360d3e2bd834e8dd709845458caa8317062c76d80bf03ba1bac76a879f09b2135c16246eb93ba35ca0c5c1dd0d3e1a342d0857b0315171e3469550831715840c5418f8b421a341b38efb0cae1d8c375418b9d52063c76f84d726fe0dcc0ee836704d22edc2d08d73017e0a0442887d524a2062c16085c70c6617c42ff919f27523b943228bb48b8f2edc34683670e52103437584b7171e1d7c5dc418b86662dfc19a8b85017e077415f8ecf076255d41e78e5f03162b220c7d37f1ae600ec7548e490fb620cc92640bf83ba1a7c346837306ce02fc76d826b031e3b7c2bb855f0b8e4dfc5808b6c8b8f02fc76d818f1dbe157c0ee868d0d3e15dc1b3837304d657a458c8dbd0b360a9c25a8c1b16da171c5fa4b198d1a0d9c05f81dd06e609ac34f818f0aee3b6c1a7c6ef1df5063e0ee80bf1db61a7c34684d7031e36f49768b19166257bc2bd86370ac217fc1a78c189663135c34f83732b7a166a58cc1dd031e36f497680bf1db64dfc1b381dd06e602fc1358edb0d3e1a342bd8b178ac22db20c7c4d71d5202fc76d95e926fe35cc0ea836703ba0dcc135869f0d1a0dc419a8561095e15ec5c292cf0c6e09d42ff82e716f502fe0ee8b171d5202a40ea84d716324bb41458dbd107e57a405f8d731c6a2cc40c78e5e966303ac9e7879f1da92c6658b84d70d360dcc1b8879f163217fc90c87eb09e25344a9c92090cad2c661b98b1709ae) (q (ReplayFast.packedGroup 6 0x13dc65e4bf1884e11425f5c75f19a92fa635c81ff06a92f9e1c9845725b646c25f0cc6b080230ea5eec645040234c433b4bd3804e005c08b4bcda87a03625e5c38b0ce92f261cc840508e92efe09e8094977b195c118865a976b31fc66983cb18cd2ebe15995e8973b40342cd847b00652e3e2ff8656970f029cb284b8580ba04e40444b7f81ba47125bcd325044a5882523c04915fd227614095e90e47291c391901d113a403a5a4cb490ac22dce06e91be969303748b34a478e46291a4e9c4ad03bd09be0b681811eea010c137800d08ce3dec26b82b5064618843898639083a180c3d7426f9ee6274c7bf826f1ef619bc38b853510c220045a4426f84de1c4c26b80430c4313bc24e95ba84df135c0b6817d1eb606047ba826f06960aec210841f0c72116c791426f93a63dfc7b98f6f16e6135c13787f10c42156c31985ff1ee2222c7be462180861214415883109de1e7c4278857248e12743108f7696e73dbc7b98f7904da19c42b0823b16df2edc2c58baa93a73dcc2a389d3247a3dea5acc72906960aecaec49d382da06047ba846b0a8e010c4e984f303a21274259813728b23dda4e9c16d03023dd45ac846b0a8e010c7bc855d0cda07444e98b6e8d2b089434a4b6f8aba12aca4c4b619a2634543ad8c9496b30a547b84b49a53a3dc25a3c6b72c192d0e24f946a967f1b7c8c24b3d8aea3bea59dcd1b1a3a1d6c64d46298c5218bc26a4b378986007405d465185765082250c4a10ca12cc61c68c168e7b1b0c08f4571899a11ec23c85710baa1cf43514b2f8d7a141258cc0eb28d620ac41892110e6a491c8b94b0186ee0da41384aff8ac25282328c5f70512525a24cc7390ca216042a0851109312b6e27194b695ab17fc26b91cc957b14dc42c885d100620bc2f893d123a12aee58990cb09b22aec7c280d1264641dc2d9911295772c4c8658abb10ca50c40c384ad2c8e444a55dc4d929fa20c492392f52d9a14d2556c0eb165d24be38b892f23a52a9eb668cf48f471e7c3d14aa3801a2192549c6f907691ff626b856d0ffa18e2546c4ab28d5152e356854a9517135c3f54a03859e001a4e7c8a9280e14da24bc0790b2a125a231c58305a2118a4dfc71f2cb913ae02784ea92574ec4491c717296a221247fc5f705264c9a452c6df280a20ca43bc4d7247a13bc16f94df124520b60218e6c8ffb1c9435147a385623c9a13dc2df025a096491a80d7064a0054011827a8f070294b6e47638ec60c441868b0a8ec72b341898ac08e671d8ca674695888a4a6a303c4132591171e3b3840908e916d622587791516032a1dcc6b92c6505760ae83b88a471ae41cf83588a3b21dc3fe434f8e0e286431c431d850a5392137c833123257020c7c18f00da01acb0b418f8132026c129921282bf066456a408f811e01ec0af826f069e362c6a6831d056e50c4ae193db17e2061c6b38d7b031e358a1a7c07b02be023c346837306e20d9c350837506660d3c58984d917e249dc285851d11fe391c4328139067a2a3228ec34f095a4cd403d8b1328620adc5f5868d0d42142c26c836706ea023c93b8bf12b861a6c2a381c513321cbc19385231cae178c31a434f84de057c047868d06ce1a841ba8dd109ae2fac1a78da70296142c09c8aa30a2a371c3cf923d0dde372c2a38aad0dbe377a1a7c26f00f6057c6e884ad007a4eb46e1834f095a135c01e8335067254640b681791b56058c0de84f0869f1a3435083330a0a046c0b69518863b09bc0478d5d16263532137c07b063a135c137804309de1274a8c816d02fa06049ca8e38863b09bc0af808f06e60dc41b383751b16312c723426f82be023c03d826f1b1612b40168043277639b4739426f84de0c7402a801500f61a3435083330a0a046c9d6834f247a06f4069434fa4fe135c1a7851d0302036c701451d80860fc605a87a1105e53f21a7d27f011e35ec6f992f51b3509be1379218866f018c5f9426f863a015491e801522a6127426b808f00f61a7c34d868d06e60d9c0ef85a10dde09bc2bd8efb139e17fc3f58633056a4bd4397431d89ae4e8c9338e7b038613c2176c0a90bfa137c426418f866a0ccc145833d1799057e03d815f1626023c176836706e60dd41b8818f2d92570c13796d50d3e1a34305857d09b21a8437792770a1654d477d90e51cba337c2928cf285db023c1b9807b02be570c1b3818f04de5b5434f868d0c1615f458984d90d420dd493b850b05da390409c8aa685db1a341b386ef049a38ac09c8e5c849b08f45d4418f80f6057c26c879f06ea023c34f868d0c16570c2be8b1306ce1a8493b850b09b22fc41ba86a10a3a182c34d868d0e6609340c792f50d1a0d9c4cc96cd0a4a3402126c60b0d361a343998aa71556185c557415f85da182c047807b0d3e1a341b9837106ce0dd40068d4d02be15d46e584af0aba093471280551b4e0c7499681892c8e36b218ecdc314060cd41998bdd18362f4c33583c51bbe11cc5f4424d9b961a34305869f0aea023c6a6807b06e60d9c1378daf1c7e08f455d8b6c82bf023c03d800d1a9a0bb419984ad063a057c6d7856304990c7603d800d0b420bb4305869f0d1a15f412c807f1e56015418e42ed811e01ec176800d095a3532176c07b0d3e1a3430582ed0afa0ab42ad8281011e00346a68db51b8600f42fb96c685db0a04047807b05da) (ReplayFast.packedGroup 6 0x85e5f089ad003a11e401785070a0a1b0435e86c5045e50a423b81151786009410b9687037a071c06984210aee12dc15a802c842f04540658181042d08be08a816d0326085e0658031003a11dc0218bc308fe20d43d38963016a0a041548291042e08bc8ad49ad822a11dc81f8f43178655c208ac47908ee2c74b43851917d62f842838505207e2ce408a86bd0a2a064c0e289ad144a032c1ee89da97d711e423b8519163a00745f5952b2bce40fa5f5c47908ee5a1c28c801d004a070c5008099012e23545f4c8e10a4a284a5f0cb130a0d2c660238b1897470074012961496bf1aec2ba4b1d963a130c0128b5f249e034a5afc4c309e22c745af8189003a00940e18099012e127425c8ba3096e03744169070974700b412b82b51d652d7e0218b1d02da00740129687038606e404c809701a6127425c8ba30e622d7c12b8eb30502318a5d1c01d004a026424e84cd09862d7c01686330c72156c140948296bf032c23b84b701ba399c8564b1d963a02c426584c3005e5a1c27784b9167209242838b5f037a05945b3c17d21892d7e23b847b003a009404b88e1260a02c45078a13141602cc2d593fa9673007423c802f16712c7600e8479005e2c7459cc1432be52c7628388fa961b037425b420783f2081c0194b03824a04ea562cb0d15430f141ee8b02938b135c1588638935f046cb29811691b7056c80d48ab9e82208e06f902a9037151c91e47f580c638ca317c62f093a00d43e8c7132b751eae5de92bb0cad18be31784ee8d2b3a548e845db9ece036c82c45b583be42522bbc0dd267914765ef8b67061e2f6a284c3770b363b8a27cc57b056215d227bc039095e54621d3c3a70d2911660be8ac488a710cc59c440fa87e091a1e4d59b10890f1e360835789f214121a0c395071a2e0a155c33f0a3a47e2102c75d061e11420aeccd9190a0e4c1a0835718be0aac0ae8cdb17d63354a3a88b50f220c4c4388bf117c10576155835718be08141a08cd9190a0e4c3ad9475116a1e441e38c6b07fe05741e443c78eb651d445a87910726109422942ab99b20aac2e28cd486af0814207834119b232142da8e8709ee2a82102c34119b232141c9835719b61a9c3ad83c718be33542da83fb18d6109410294d30dc508162d085c50b6e16ac5d18cc9199e0e6c10286c30452153c13582b50aed0f1e66c8341197e335464283c716be10a446d82aa878f0f1c65c43d98d16511a1e3d5b3197a14940de8aa086af2c741a08cbf19b232141c98cd50ebe0d5c65c83c718be305ca3a80fb116a2a843c881bd079353645af43c78ebe0e4c60c8411135e2e8c550830f06be208496c8525236232f466493d506da51fa1abc5b706ae1aec66443578b4217142db85ab1746332466782030c624e021a0ccbf190a33641ab8b1d0682336c1e48c6b080230ec1ed8c5f18322e8c17a84270e0a0f0c5f583c719aa2f9c664435799b2321465f834119b60f0c5f583571d0e317c1e28c6b08021c1461d8427078e332466a82fd17cd0f1e318935086af33646428cbf15420d0466d8cb90a4a1af46998cbc86830f0c3ad83e307ba0f2c58e8c5f18d6070c550834117461eac284434187860d0466486c304121eac1ad434187860e4c4c688ab116a1f443c8834106d60da41e38c3b06ae2d7c9468429024a053422b81a305e203041724341931a22d43c88393068230ec1e3c42705ea115a1a0c3c3087e0eec343834086af10046068cdb07c62c721a0c7ab06ad0aae5d18cbf0bb6336422c8bfb183632141a08cc90556070c0dc8aa116be1fd41e183d9078e0f8462f8c6b19b60e6c35f8357030a4c1a3fac4290726113c41087fb1a22317c27bc7ab19721b1427b47ab822a32e2155c7ab068232142ed8cd908b22fec60d8b1d07be02cc4e283df03ba332441187f50556186466a47ab8f56317c40d86c51971206e3d58c5f07360d541ac81930bb62fa466c47ab8682332464285db19b211645fd8c1b07b234443fc881f13890d0664287ab18be176c66c86ab0726306c22c8bfb1036271441087fb068232e407c85068f57176c66c8c8508b22fec40d8c1b138a20843fd87ab07360d74b1a819317d332e474c8aa103921494ad98cbc8f57077410287ab18bd27165f5835e90370f8440d8cda8bb7116460d8c85197e176c5fd89c519b60f841d4861d19725034943874b0b420d7c66a882314c7226c33c49c587521dbc531481b87860f6462f82051a09176e9478cc888b3306c6428cd51816336427983a908b21d2c3ae8a6319b5116622c8cdb10360d7c41085db180d206e1d483c307ba2fa462f45db8bc2332430b86ad0bb6333c2d0887d103608048fc8c3b03ba089418a89c506be0f0c1ee962f18bd271630b8823103e226c43986730c7e429463583cb1389116622c8eb90ede317c55084b7256a39941c583150bb633246078c3b199e208443e82009817335460d8c8507261d7c6058c19181e317c41086ab25b246c43718cc90b4216ac10186bb0c624e046674c0b990a33543af83930db6336c3bc86a7096e0c5461d842718162f9c4108cc925b2080c37185a10b56333c2a782290b32524c2bb86c11971303e6058c0f17c1306e642831319a9306620891c2981f109422983c3078a0f2c62f91c319b530361ff815c98170bec2138456980f4a1c65c450983fe577a27bc5250a12)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4b2385c4fd2b61041e38981068df302a45a946cb828a59120abd21102ad10be0548c2a883f011c79043f5a4a247721f5ce2326890e961488c54871712b488741eb853607aa0f6c04903d907c614b81f086cb4a648f94275820e32f44f684c309de5a1c63d8a25099a196413a85d914c20d8629282ab838e238a13ac107197a27b459c9686849f11ec23b88c683cf093c4a7893d03ce24e20d1ca5d12be294452289bd0c2e0e240f282aa824b087410f8992820f049465e81070d6e2762092c107074a5a1c35b81a304ea398409242758d6e285c50d412588b60f0c0e2802f0d6e071c26581bf02ca0e94369802518f604d41c1821b25ba09d49fb812484eb1adc4e1412593560cb447d852311aa2474500838b024a2f2c21786d12445068e0e2802f003a071c08c84c30172132c0df8165027705ec47d4107822a1fdc63b8107181e04543ac81c711b9041e08a810718ee0bc404787f70eb204ec13a81a3024a24a213ac02f004a04dc22e846d043631c436a838318f604d20d1c7f7072e041c63b8467022a1d64365813b181e31c449481c5196e0ef460589cd029e0cb437c83d7085e3a7a09dc1bf181d041e08a875b022a041c6078115038a302a083c1150fee285c265802f02da068c09d8a2f020e0594662413b886e05b4265802f037e059413a81c702da00740178365022e06fc1b084c301721bc44bf88e5137a02cc07d8fc9126a25fc47283eb01660e5c092813a86cb10dc1cc83f508e904ee47284c3003a05b405c802f022e26f407d8bcb1fca1ffc06f878f0275091e0b6802f0996059421b84c3003a02e41b283c10e1625fc49a89a1018e091a1b2c43704eb0fdc94641a3822a1fdc3ac81a31399091e05982f31fa1068e017816d099605a413a83d7065a1fdc3658a17022a00941b28a2f037e071c49a88e5085e053c5498397024a203c40587870fa6086c0d180c7048e26821b2c1150fee1d6421e8bc906ca303a083c4770376041c46c8525143d0d96261801d02da02e423c802f08ee06fc0e38361022e107c1b2880d119e149428c8920901b053c0638fcb02fa413220fc16d003a00bc08b80252602025c4da892911ba255c07d814f01063d6a1b2c16d003a00bc08b891711a626040a780fb1fbe413406e90ba84eb0f5c19687f70d96285c012827512d625fc0df81c7087a244c468842f029e2a4c1cb8125101a203c1b287d30436068c56f80c712c109d6017816d099605a4261801d017204543fb8759142e0094059827512ee10f459b8c0f132e107c0df8c2915bd25de261801d02da02e40598275004a28bc4d081bf038e0d84980893511ca257c04b8976966f0e6419984c3003a05b405c80b304ea303c6388997037e071c1b086d5260224a446e8957273625de0a7830301063dca3fbca17197a133426189e914ca10f43fb8399182e2f2423a8977166e101c48480b314aa18e430d830b205109d617982752029305e65e89e9022a331c65e89e908ce285c53281151212319c60781bf06c232dc49683bd13a2053c1eb90671ff2031c5518c07182d331e0e28c0e8fef26dc65e89e9142e299408a87f7181d331621e92dc8fef06fc0e281c7125a242446f83e9071603ec33a87f710122a4c37889d0942f045439b8a1718e2330e3a9874f14c1285e08a86b7142e1d3c5074cbd997a330c35b8a16998732f408a875d141e1ade23c86b699830ffc2214cbf88921bb25d1cba321e932f608a844b0eb5148e4d580fb11a90ee62919607077132de265802f0de205a2655c6bd08f21412642c47b25dd31ee23c84770a3131de3ad811483c311ec0f081e313762904361857c8d6f1adc2824c7588f61ad42be4c7388f615d42be85e104fd142e08b850a98e3295452e874d14b131be261923298db10e47584c6b93a21d644ea496f8c2e25ba633c4c3003a02e2631c6bd023d2ce6261801d004a11dc0e38097224d2c5651c861d14b116f62de8b38869b11ec018801d0af215d41a6820e945f28b4518874d145d0d860128b14848f10e456f4243848e0d84121424f849e07840f189b098bf2cbc50747058e0a464a621c9850626265a61dc5e309dd30a61b5926c984711ec23b8a35260a253a610ca4d0b6e28d260fc5a30b52255a60ec6d50dfe4bfa60dc6b50af5305e4cb899b0eb2267a603c4cd098618e418b875b980e296452a875b13c9303e5168a2f0eb228a2605c90d120a1d6448449f193e21d5c3af8a6493e327c43a989e8980f301c4f6875913d1301e3af875d14c12fee5fd87590eba24240e289e897f7243453081c50ebe27b25f8c415099a130c018801d0bba1754a0b891e97d74bf43194be9898613ba5f0c2290b3d2f0e16180ba8d8b1b141ad49c1934e0f444e04b399472253c2e28a3c963b130c00e80bb081602e24fac3150cb1103e1ca840e93b707542fe8b5690270ec40ea8813061a0bec0f496370fa9085e4f689bb078a275208ad687042e045423c84770a32276caf38fba93b711dc08a89db178611e428c8217163a06f450089f511aa020c5f4894a963b009423b80d3163a40fc06d90ac963b11e423b85192bcd276e10b8115003a2c4ca958a95135a070c0dc81c5019611dc5e189f513b6235448e89d90976020c2148a0f12960c4c47085e314262f9c5044b198be65b549aa49db9eda08bc7bf49ad832a54aa117c1711631) (q (ReplayFast.packedGroup 6 0x24a22e1c5ad05fe170c32285b92132031c0df892c8b870bfc52886472132031c0df89248b730bfc26186450b5616c661d91c0843b178410e4247848e10f412745ad88f611dc5f045a78bba166a2d2cc4305f60bfc4f242478426091c127c1e302e9091e106802524b602dc266824714c2093c32c8746848f04544cf8a5905fe1cdc36d8c0f038a06fc5fd8cb71262091c06389d5029e41922cfc3dd0ce911be35786a7136d115603e84ba8727130c00e81c101710c6e32594ec84a322f492d4175997a041c4f64111820e285c53440b782ea11ec23b80b70b424c141c9811104a2095c22a831b184111562d0847b0b56168c51e857b0d82284a128c5a1084e09442d590f513f9109e261891882230e4c23b847b02ea02dc2d093050986087408882571232168412885a321ea27da128d0f513f104460ba80b70b4208741c985a108ee11ec982823704a2044431e8a090b46282a1c9c47708f605d405b85a1260a1334261801d14920e4c52a821d0c6628e42d3855d0ac227ec87a825701a245d40168583201e27ac4fa80ba843b1334261847b03c21ad4101821c872711dc23d8175016e16849828a490b6216944fd8a3921ea095c2bd86c1141d0c6e2bd86c1141509462d085ad0b8616e452681e1184504462d089f90b56168c4fe81e113ed02de0ba80b70222186418a831b0e86094412c84cd098618cc1788455020e1d2c27785e50bba1de4356865927ba109c30b89df131e28f451a83930c8a34ba213c1070e9627944cb8a55139a109c1c983cb297504460ba874304c6094426684c3016e18cc012811108de0c6492d82f1011e130c23c8025005e11dcb4384ef093a077c6ea845d037e071c28c87c088df130c27781750e8617943ad9317022904460ba874304a2133426180b705e2007405d831b062a044422aca59148227b44cf8cbd0e9611545ee8a4e88ab32f43a5847b08ee093c2cf8a610c7e1aa41c98d2e82231154088865888ab05d400e84c301760acc18d8315099a02dc319886508aa041c3a5874304a20bc423d84770b3e11bc4f289e117ba277a237c47708f605d43a182510b3e007426180bb05660c6c18a84cd016e18cc4328455020e1d2c05c82f1079611bc3bc8cc1139a271c5ee89c888df130c4574455820e26141ee83cb1302260c22a846e8e8705d405b81e30e85186630c897b12de25ca30ccb150c361864520474388ee11ec98284cd098618cc65e810714b227b45208a4f06360c644bd899f0cb2186432291ea816f05d426684c308f611dc3ef874b197a041c50b89ed14d20c6c18c843d0c7202dc98285750cb21a1c3a140b7899a09642eb8ef3016d1f7e08a8175251e1f7c3ff831b262d1ffe94784cd098611dc31c8579190a077412b8fb521ea27fc4fe896713520f9c94947df82ea130c61d476b8c7e19ca356c47b0d4a1ab4353857d14791ae63ba9686872b0e5435c473b87ba0f2c4d246b9848a4b443664677871e10941e5820488df110c3bc4469927a0f744a243d3898611dc893417582ea084e08381e38a8e5a1a0f0c47b183505d64ae81e11482084c0f18175097e16ec52c417583c60784520817514c225740f280611375078e10981e11482257426684c3003a00941e9897b017618ec0f18be9093a29641938619201e00b406981bf2d0d0f4e10981e1148205d453086d312ba1334265847b08f20f4c0f289bb06661ae4b1793f70d460fec38887692d0d0f4e2d0821303c229040ba8a6112ba0bc45f485d9149e087c1e989bb2c5e4fdc23483fb0e9627b433b89d487a70bc41c482750fbe1f843f1887910da208435882f108f611e42ec8a59149e08048fc8827133e19843218317022a29a44f686e5255221c44ea42758b420904121821f010e293c2ec89fe842705d4530803103c2007410a86b9073e25740ee821327e60ab413a89990e961684369847b08f21a8c37982f114b20f4c4f683250e7611bc534473b8e9611ec23b92050886293c4ea821f0cef109495b446f88f611dc215867d113218fc9018a4e87a71d2c17883170ed6267c53483b588661cea13ac17514c200c40f0801d00c208520f0c17514c21334261847b0d6a078427c821d8c7215d20f0c4c302ea29840c6c5df09dd05d64ae82f1072a05d40f0874b04ea267c10e8a59064a0c842e2846908de51fc4dd818d11661f9444d82451a1201f44ff90f50baa293c322867684eb078436d8275062e1e042a381e084eb528c0f0420d8eda5a1a0f0c17512ba1b6c178847b08f211dc08a8cbd142e023c4f68a690daa09d418b9205181e2964603897b149e171410f81e11d1e1f7c404820d04fe1b0c0e286a32552243437989d507a60ed40df8930841b3bcc93e41e183ba07820bac175041a09d665e8275142e27b4534843d0e8d08369c2817592ba29042df86db05e211ec23b820d0e962634459889b02ea086c10f8a4f0b3e481431f8a590ef219cc18b861912f505d6520895d0db616fc106874b131a22cc3f2839505e211ec23b8e8f048a078c03e808712f627fc18b8779240a05d2106ca4112ba11ec018801d08ee32f450b89ed14d20c5c90285e912f6084c10643f582f20fd23fbc6b518e50f6e1ed8aa08fa703445bc45c7850a593a254c43d0b8d0f9625483e48f1f03448a843e187c2324a3c3c75719450b860218480824f049c40b412d85c2) (ReplayFast.packedGroup 6 0x87c74741258056048408a810702ea303c4ae8083055500c6090802b034616840188167042625744dd8a610682090c35591708063109c0f3855b016e068c090801d004a049441f80310972026a018c121016e130c018801d1f06083cb0582810439059e0b3820108de0fa449e840f136d08064ae89bb14c21aac207416782da0f0c3a58719022232dc52c8245137504960158125022a059c60541258c16068c2d0802b02420074012874b040208140928097042e090c3f388b5069a26eca3a8a60869b11bc20789b712120f740e089e8842f085c0e088ea824b182c092421d9e6e0786021944c824b0484018801d041e0f0c01580b709860b1c05c812503c108164a389ff13fa11bc2074125816e35dc7c881e700f6068c01285710baa3e9c09282e9036e034a092c1a30b4200ac09080b7004a496c7a682d51276265c4cf899b024a0e52100c1e7024202dc00e80251f062b4c04d41e7824202dc26684c300620074319821504020b0c0f380b70242080401581a30bd217bc0ca8bf083cf02dc09082010986007405c81e6840300c400e8215099a130c319820483cf00c400e8215099a130c48f41a38056048405b84cd098600c400e82010c6616f410a84bf03ce08741008121016e00ac2de82cb0062007410a84bf099a130c31991bf0ac6253c51e8a4114721b3445a879103ce0d340d189df107e19dc1ff89c6869b02dc0158121040216f4018801d042a12fc26684c30c66079c20582c284030804165c21304ff04844ae831114b109d618882ff1275088647583111209080601580b70986007413a80b9071e09fc0218201026e088213fc2cb04fe00ac1a6438f816e409c165827f069b084c53042cb8426296213fc1210b8a084c4ae4275805609d4090827f081605d43c081c3040109fe26684c30c720d3213ac02b016e20fc0f18115020e04440b38a591376243465b8245879e0ef4635422188ee46dc26184ef093a516210bc46912b90806090801d004a025c1e941e18ef23304100821682cf045466381748057048401581670d6a0074012809b012e177c92e4167898600ac27785df21e900ae01583c3024202dc26684c300620074319821502ce078416582058c32079c8b341e1816e0484018801d042a1334261863300560f0c5e1418d831a07944da86171375068e52089b107ba277a0c6c95d0c2e255a0b3c12100560f0c05b831b2c3a10ca015c121016e1334261802b0c7209fc3fb86192d0e13bc0f3916706361dd40838275174500ae09080b7099a130c0c684ef03c218cc015895d14b226ec5208275062207940b3402b899a130c0c684ef03c218ccb4386d3024202dc23d847908ee041c3b48775063601ec41f83b504421a8c35286e521ea01f40158597034608144a78953183e185c8df4205840a27844d3909b0489081637a81070e960e3c2158205103a207c47e887329ba1c843218617146900ae266801d005600940178477177a2e7432b4221816e133426584c3003a088438841e18bbe07821dac1070e96255c4da8a5d13ca0e2435786f508561144410881f0ff621cc19f872103ca182c63a8a3886370c6c4ab830d13c90c6e18883131289091618d86af0712041c51a8a27043e1da43ba82450346277c3f1842b1042081218dc1e50c2e459a13ac12112ba29644dd8a4106220e2435881e522e209d20c6c1210062007410a86b5098600940c684ef21ea497404b418d824200c400e821509860632123c97307ce26d2110c3ff043b02e416242018e762702090c2130242133452c82012a82091c18989ed08720884b438c7b0eda087434d927c844304842668201044a130c32b822109dd091e05b807b099a0804aa08121044a130cb4384ef04423b8c63d81e30439088623d84770b4d08761128025005e05d41d081c7037e1f02100c025016e048423d84772406293c52c82010c8629a4223917d01a65a1c2a395828403048423d84772406293c52c80b70986080410e8a610b5616c41008a590242089405b84c306160c4c4bd89ed04060e8461d826a840329640908225016e080418995b713d90806090847b08ee480c5278a591482168c26684c30c66089405b91bb238a470430c8563214a45a44ea825f03fe3e9c4dd84a313fe1794530820125ae29a2100ccc308621bf4773947482431334123865b0b5a04443a58201043a14fc26684c30402087431982470cb616b405b84330b4a048452e8a51134214645224121848e133432d85ad0402087421985a5098618cc088874b016e1bd422983b5149228e4110864b063615248e288c50aba04821dac0b7099a091c32d85ad0402087426186330866169422986f502221d2c32391c50c2e0ed42d092871411114e4cb8993131e190c22944338d720442100c2470222133432d85ad016e130c3bc8777086618cc2dc820114ba29444d08a4505fe1466322845284031d2c28c86f50402292451a82ff0c8e114e30b91c484030884325831b118a21f41008a5529d628e2100c31b118a21f41008a3d0b56114a2dcc1110e9614fe52c899f149e290417f85a317b910ce26682470cb616b405b843314b2267c52785b914c110ce1238777016e1d2c21989a10a3311e423b81bf0a32245c29f898a8867133432d85ad004a496c2e18a4914aa297411086f50c9610cc18d8e1d118a071c0df88dd2af2))) (q (ReplayFast.packedGroup 6 0x14660bf87c48a1b05fc29b450b851a0a648c343ef87620fba26ac0550696064c09e953a899b0b7422e832287df0a140bc83ef2cfa20421ffc3ff1e79132e0c0953312c5130e0c0817720cd11eea8183f90dda1eaa23cc1772b4111de1898bda88df02a476c44698eaa2d1209fc04f028623340c294d7035204fa10bc265245e027c9ad8e23028205249098d25042d09160bf844d0e3614e440c824488a72fe440c83ee83e348e40f84451834e063221dc195286110e6a8190ef0a661a2c2bd43ff87fe08ec799443781e203bc29944338dfe1d943974431815e03bc019442b8cb23b8c17241a383461cba213c0492a31103e11e9166881750b49db4409959a2b242db8ace880f1af410f872e87ff32441ea427186ce0dcc1388d4887f30ddc95d8ee287cf3f3c7e882851fa50f760c08f6287a70aec3f543cf83023e4a137c17704dd0ef60e681d1074e0c8a1dac22d17990e561a581932a790e4e0c0883e871f05f4974438d832619441a581432ac10cbe2ae847c848f0cbc12343898032562a1c3c6e10dba22821a0c3411f150d86075817102050d360c2900083cf0b7c0f393f0868706045fc434181a241f219fc78f1e9d0cb67ae80d1209d0c6e415946a86070a6c14b8864859758fca48420182f20802155d089212a222c858427f8f2a1edc07f427d87320d4a13acabb107d093e36786d10911091e196827c848b0a5c19e871b07e5090615a872529a1081e10f8532803b00741034235803a18a2119c01d276908b600e8f04844f00748b7410f803a043a110c01d124d087e00e94ee843b0074a78421b803a13520f9c01d03e500ce00e8032842f4d6411a4213abbe2c22106c3b101d6433a102c7d524a209f2100c5fd0762436c17641e78dae3b2a0f2c43d0ece533a0f1c18114bd068e3458532831b061451f41758822281a082c2290bae4aea07fc105000a03fa0b4c01d045a08cc01941678ba64aea0a7c01d26762ac4376413baa6a4aec2e041259e7a05f47b34115870e167a088c043008e3f82083d0c1016f05e4432402f9fda3f8c1448fe480570dac1cd83ea804b521c9378e78803b0074012816713b1009609281e3022a00ac3af8313011e009460e81670d66284a012c1e3022a1d5c00e89f10d6e286a00ec107004a31bc01784cb086e05a4261801d017200acb4381c7003a00bc65588fb023205ea012c107087610dc01284ff016e130c00e8c6f017200ac23c8409081a04ea083c02b022210341fc84090986007463780b9020e5a1a09dcb2f005e132c0b4801d11f6247408f89c312d220340a780b313123fdc98083031295041e01784cb02d200740e381bf020e045c47d891d138625a42919302822302dc261801d18de02e401584cb005e5a1c3b98475037e0e640888165020e04ea088c01d005e4d3a083c6bd003a11e401781c70a1502de01580b7022204540ba810714521d4c516417582220bc4047802b02ea1af460e8a3082eb2814088c4c3003a31bc05c802b005e05d40b38a1b11f632dc088811f08ce05ea0bac115024a1d4c23384c3003a31bc05c802b099600bc0b38a1311f63ae4382811902d205ea0b3ccab00550496015847918bd048607080db20a50446971801d005e07140e38118820f25b401540b78ee65a1a018c5610ac646fa015c24f059600ac05b847700622c7420384052d0e04443b68c7b020e24344bd8227144904460f18110806300ac1cc80b703c62674088402b824202dc266802500620c6c13f81e700560f0c1f483d10442059c18882f7048e2734092899682cf0484018827f03ce00ac1f4822107a20f9c1e1831b016e133401289571272250413a8125886e0492015c1210062079c13f81070e96068c2d0802b02ce0c6c05b847b16624a4c07c81dd02ea2c740f2831112960804432818d275e253a100c4cd098611e4319856d0a1907960908031063602dc0d185a104fe00ac0b38175163a041c3a581e72526077423d801d08f200944ab823903ca28e41c980971af635f450786c10afa1a8c30586f3115905d6083874b03ce4a4c0ee81750402255c18182c112e50806083874b252607741858311058224e20f3c93d062226d20bac46b020d059e4ad831114a904962218c0d01a62b7c5de82e8806300c40ee81e7034616840158121024a25744ab893d12b611bc3ac838d0dc622cc44d847b0cf2182c2be86c112950496015812514c2041c98b802b024a068c0f3842713fa17545268a61020e295409080b7099a0074012847702ce1ddc53286570c8646ec0ba8fa7012e563428a8a2282eb020c0e388de82cf00ac0928a61041a041a092c02b024a5a1c2a38114824b1d2c3ad8c0f020e31ec1b08a248063079c0d185a100560484018895d14b226ec530842713fe1754527821f1d1e1f843f387f9116a51d43ad8c0f038e2fec1a188e28063079c0d185a100560484083846f0e9600c449e89b702ce103a018c1070e9600c40d185a100560484092895712b651d453188b2824b041c3a5802b08de00c40f381a30b42048423b8427024a51d445987e511363a3c10d821f02ea27ec3b583ea82eb16842ea8679149104961c481070e96168452a89fd0baa293410f82410fc21f9c3fc889f067e19cc1e183d10c8627442218a64806300c40f1812482cf168449e89b5137626dc04386cd135222cc2ea87e51366) (q (ReplayFast.packedGroup 6 0x12e413286b709e50096331802483df12cc9104011854a0cf400881ee926712b424f8f3a923f0b4c48f49319e66129c805492d893e40ea494c49f2015249e7d28fa10ed63e0a451c13901d605c470b942d114524962568f3c8f7b402c3de8fe092431994a0c491f85aa405245ec4e7117924767cf9028921324248034917847615845bd4483847615842e88933090518a626c80ab009601bc25a93230c51244eae19431247a0adc0e2886d864e21b4191490d89b256f23dfc4b51b06486446c439181ce1eb43df83908b97158411d85ca84e70b4cafe8273107254c47f6490981be3cca482c739096d1ef63de946a920334ec6e448fd828e20fa47dc1db00650ef623994a321e20ef2475c15b200923a67ff813f1fd923964dc907e91c759fc8b148df907e1c6c25b48dd8e724082410c17f104122ee45d8324865f0cbc81c48d9a8f215e436e48d58d0a1a442be8d3891a73fdc1448ff491a30eb49cd48cfacfa20aa3b9c773064d231e2fb93a08f830dac3e048c59c6207a2249c58d092654fc28d44218e261082365c0d3002a1b2a446c58111211ca62fe8f34876f0edc0c6453f856a2234394853f1e2d230605380a91ee122f605285f327fa3c7a45ac193028a0d1cad9811a85470a8c54848b38bee521478648afa20a3e62456caa31e7122860bb81791e71227e0ef8f3c83430684a7e489b85b6539a44cd1490ac2446225ec3b1052612f2102c23d051608123e3c139083d1b762838cb08bd317dc36e410381d6011419e817111461f1c3dc810286b70d6c36185e8912f00ec01c90d0911b4f7451087290839116622c890090fb526c03a8d3b015a0b9c1b5823109361d1411648798e8a146c297816490e7069c9f7938b08a121c639c8890904f17f47af470d8e1a209a371c3bb0e1a1b8a436d28325e521060cd94d6876f0edc51548278e1e086a410c71f1d2a521a40fc49f08fd207614a8ed2903352143ce961e902f013c950809690275aaca434389824e0e2214fd26f053d2046a1483570231203e2c38745146d193e39c864e8fbb08ec3ee480da3b6141a405c06308dd202639286388fff092c17a47fda4be4fdc93492572b111fe60e28c8e8fef157434a47eb88ca116c1c147e7a9c64102314c49526ee18a23c3c0490f0d1f9624f822e8fc312acae04189831207320f0c4ab0aba078228ec3b10a39144e0759348870f010414c80b4834320ac0ad9014833f15040d0819f0a260e1a3efc28115791f0620d841d05760d6221ec43d25651ef69e595fc820300045f94011802204023dbc4ab065d1ed6a4290148f23538c81347878ac63bd4a4340258be600920c5c18b16851dde09f8ffe8eeb380424f93cc8edb2fb430b476b893e44d23b4d48710be1d3221ec781087a1dda3b3ce01280e14d23b2c0751cd65984ae88a368ebf1a14568475ba8b6452a1ffcc9107fd1d565c08b89078a2e4a205c40b15591d0e3a28743023d1d4686d88408e9b1c7c29a4743a522045a39dc4c708550f7e3de853a860f0c1c1ef883e8e4315549eb463d8c7a329464c46eb8e421bac7f7472182fa05cc80047078e0e1d04384821a8c9f0b443274705815219a427185fd05a2223237ec573135d193e2fe888b112e193a37cc2a31be51bce63f8cd10eaa3352375c177218511a65a0846916151b966688cd50e9a334a371c5b1251a02bc10d4647aa5a191a1eec17d07b904ee2d0813a80570e7c01544638506118a370c4df0df11b7605396ce8423495c108463d8eba18f21e9c56f07a50e461c88b028d8f129c363455586e61552254c3990951126627184988acf159c3fe46cd8f6a4c7a2abc285102500a6014855688c7199c23146c780722e1235cc75f17cd15561be85548d6f070c04e4233815e0ff410d41b3846606ca125c24b02ee05f485f46af8d5e06040bc8ffa8d631a2434b872e8d5f40bc0bb91368d5b06641e546ab87121b1cb3b94508a072534281439387264092354c3892a79092e7f481731ff50256027837d06d6092c89f8095273516b62d68fe88d4b1404351467983be40e233bc37d0a36161a2f0cc6d0bc1084695e9269042119ce01e804700863cba124c2490ce519d60d381648ce72d9c80146519a2e34543a88c948c970e240b143e187c2032a1c7ca4b071e05fc7f54629825e00ca17ec6292a6e31241eb8c5c85eb0bf45858acd05ea2ba217ec64b05fa0be4560464b957e0c3c57046478886590c946464596c2191468c875f193119163ae8759192d18f63a78c9a8c532c6c57d83d115e10f2e5628aed15ee0f2c57746198892053a30bc055015e03bc51b93b28bdf2cec5a88d190ea2325a2e1c0ef0b8517865de82e50cb5175e6278c61078a31e22e2cacb030205dc89c44458892111432d45b7819606042db45c387fa05922e0c8e9120516f6a2292851a261d5464a45b782f2400a204c4090b6e1714b3945b7968216ec59a43e1830205fc7f843cd8b6e2f5c1f08c5b079a31922dcc2610dd623043c3875919510c7e16e831e8b6f112c6298bd6863f524c21e831e83e315840f845b18e1e0eea2d6c17f0a4516ae41f817f1ec1169e22196430775169603c842a8b3f20fc19e90528ae31124a6742058092075457f83b1040915260be90e683e307c48e84431809a10c229fcde7251e1de2285c50b204a0a0c80c4523aa1e474214ec29d1be5) (ReplayFast.packedGroup 6 0x15162f988128a1701043ba88ea89ef067c0f684e72d3a12dc27b850b1c6e36146a085110e723e242a090eb10ce05f442d85368a17010427387750a16461c16a89da89ef5a7425b80430eea458c6a08f8922cd07b680380490eea40940f681a11e6d07b6b4e8d41096e40a4330865c833f24144a6890501ba13dc02480250eea067c82091ff2071067e02484e7014a08ec3338561095607b424283c90b96120c41585f90bf61b3c2c28649109e067c2a244f785a612fc33384f71c6e57bc25a85110b025a7c5d0889089ef12fc255900b127252b4608804d028613da482c905128e22ec48784e7014a036c2b084ab079217f47c8494784da0f5481390071e6e12ac2b094fd10661e2c4a38547281e12da4a3cbb30b162e9a482c90512be251c26b95bd0086258441987f128121dd48c3496180864e1c2428561236d15260218831248e1dd42a48536928f257c02180a50af2251c01884b51b0a1214283882b196212acab391be92bf010c25f87750956458ca8c8d8502fa4322482c4e7204e401c2b084ab009212043ba882b204a213c71b84b50a225a7c482854092b706d458f465da00e197481485f3290e158cad4494d81ba09b448480df1e7a08ec333856116dd24c625584ad1f45243e06d8fa291d7036c7d048bb81b63e0a446c5150cd2342a3fac29b125502fe288888c816702fc05985a1001a274c4a981df093a027c90c800d09ce3e2c4b08f98813f13cc7cb8123013e549414081c70ec24e3c085c01b2b7902ce059810b1176257c3fa88bb0082135c05285610956036c1708833105620c441a87f1248e1e9ca0482d911d6514c29b95bb0be21c4c31c82b5079d23ae26b8d8528a656ec2f887130c720ad48c848bb89ae029425f8043095611fc4158831248e514c0ad85370a6a17c40c087130c720ad48aa410b801a252c4e9894d1b0a3ef2059c043117602cc08587f59dba077a3efc7df1da5042e26b80a50ac212ac1708833105620c441a87f1248e1e9ca0482d91476514cadd85f10e2618e415a90d88167135c25f84ab2b8220ac4188835106e491c3d387f511d6433429b95bd0166042a475c4ab17c922ee475800d117523ae4a584be9177252c881895b23451efe24e802c8eff006c45d44b18efe32d43c04427aab62162085c0db27063d7205fc0a5096202fc08584d7084e1efc6a0923d2432151c24e88eb007653f4add882b0e26056ca2985f1203640848e686330cca1b7c2c58cfa91d72e7c45ec82b02b63cd23dfc4b1084e19e4a7e89dd0f7d19e62d68f3a884f139c0528f97028636146d88679084e22f439c88eb0ac228741e448eb89ce1fd428a886a917b45e481f44278a8e11cc0e8816d084d05062a38f42821712c40858141114b3cfc2afd4fd1056056c80e414189ce02942f98141093a5a7c25688bc871705e4a8c414189ce0294b24410b8962139c0528f971b0a36c433c9179207617cc2af83c8817f042c0a0838b017e350479e8789a9fa236c41540bf90360d7c3c480bf29fa1efe415815b20311e26797818b1e750e2e28384d7096212ac91e85470716016c01d823d0f1204e47f88561258a19944524789811226543ca438b8c7e3cbc7a187c50cca1ce4972838a84ff09fc04441418216135c25895bd0a0e0504a9286799b6219e42d6c0490ee90506ade863f02820d7c3328739141a0e2e3838cfe86bf40fc0c58ff0828301f4178874b0a8e11cc64380e70f6220941af80490ac21dd42d6410b8962042c0a085070f121efc25988292d3e23ac79f8fed209200ec1c584ad2b76071c659875d18f923ae27380a50be6435445ecf430e2e52da3dfc7bf1e7e21064ee903a8f7f12c42f9893309ce0294b01478989ce029482094791e7a17cc25683c8828312c403e85070f1212e4b4e826509e65afc04f8ad70d6e071c0de814102924e3c0b292af003656f445e849f19662c4463e8cb90eae09223c4c2f120823fac2bc9479008a208424290311066039c23388010f623224763882506bd042e258810b0a0e12ac3df8f3f1fda016c01d823d02721e223dfc5a10af2157c32f8cf0821716842589179021612d43dec4ab11b1042e2d08db1021512c63de84b10f7e12fc7cb8d411e66402c49888408f7f135c3df8f3329fa23ac4154841a95a02fc5f78ff32026066c0c28547121d1efeade804d0286402c25294ad182213de4208ff289631ef47f084b1097e35040c5900a89633f843de84d70c7e1efc79984b1247a141c2a384f70a32404c5d0816d2012199467f82b5144120f628a883c8f7f56f480587f5094a3bb23dec0a5201e17cc3de8f3312c612fcb28900b09665a7c3df901292c717cc27380a5096215741e447bf8e2e2b6a3ded00f0be6139c05287bd1f2e361425f900b00c612949b447bda01e1ef425f81232d3a0a0480989232db51ef62d087bd09561efa3ded00b094a1ef24b0c2d510dd257e03193c712a525769d2948692b70a3457a9408929f03747d24947928e46fc3b591b6928f251c4a74957a57a4b7c08d4953893e077a4a3c2a7128d253e8bc91b8929b003470d802c929712ac01642a9855202d2231c4df08c5251e32f804909562c62490cf3d0c7e0d3c10889211e852516a358f2e928316e41e680ca917b40ec81f88bd1ff524f679f876b1e7524ee95591fc82174064085903a92731ef425f4935ab2a)))) (q (q (ReplayFast.packedGroup 6 0xc7645f84ab0f210b56272948485a74b0481f4211925a12ac3f341a1a04e35048124141856a2022092c52f0a625754a5e410390b6505420c40b38206036c05940e581de02bc7d08d771d0a20fa059c0b30206010c3ba80e5024a03747c88fa102b6350441587e11f4502ce08180430eea18fc06080e5024a02c4059814100de549409f80dd124a20b489641418206010c3ba81250162139c05280dd03422b0c0a08f908343040c06e8125018202c405980e50c7e01bca9291b721ce152454641258206036c09280e50182040c05880b30c7e067c0218edd2b76172c02195c12a3220ac0ad83ce824b040c06d863f01ca040c06080b101660ac426b819f0dee06840be81251ebe12ac0ad882b2b81068607284e7014a52ac55e8826828317f4a55410381ca050493881030422037c0d041418206084407280c101662c4c9b380df107e12b4a7e85191056056c86b41038422039427380a5020649c40a082d31e6e3cd42fe870515b652ac4028f430fe22d6479c83d706390b4e08180e524e2050402a863f00de54940a1813f05a60d2c1c681930df90b4e6d882d30bfa139c0528845295620ec70086ae85a74064a568ff48283040c10880c10c7e141c16a8f3705a60ba479a8c3d0e0a050216ac0c10a0e039426b82110c7e01bc174891f130e30f42a3870706be1ce462041038422039427380c10c7e02cc589936705d21e8c2838103030e210c16a88af0e0a30f421785471f1d22be28385ab15c5210e283863f01820ba47c88f931ebe0b4c0bf8ae282071e8c10880c101ca02cc9b38b1309ce210c081842f114b3d742d98f6e82073e4c7b88f8102063d7a33fcf711ebe19fc7ca48439f063d847c888fd1ee51e8e31f82110182039405982e926ce2c4c27380a52b2a0cbca37816d0a0e210c1698537187a52ac42c8547038a17f441b87a31866380422691909087139c0528537295621642fe88371c02461a3d1d0e3225219fc8d0421181ca18fc3d184d71086570c15886f7103608441a794fd1056236c0ad902111ba47b244fc1390f19210e07287a3018202cca18816d1ad520761458bd08f470394060863f09ae1e8cae182b10dee067c40d89208f47039426b84e7014a030431f80b316265414a1882b728ce05b401a877703de1dd455e8f648eef541448946f789ae1e8a12cc0c1033f0ac412b8e3f26820c84236845d033e536c03682ee833f095c158804f113e5042072c4e7014a039412c819f0dee5824ae1816d295617f47cc80df23151bde0cf82590dee1ddc06f94fd1056056c8c5477789ce3e2c7d2842f1f311bde072819f04b22c4c28384d9015618fc37b81ef29921c1c3bb84ad007a53f4a8c882b02da056c05e82b310ca05fc86f47778af23e2c7de8fc50ac21ce467b46f78c5212b401e89dd2a3243f40b6817f017a0acc43246299ed2062c7db419f84b2039426c84e7014a17cca559453033e210c0b6882b107258243db94fd1c0212fc3cf8f868c2f13640f794c90dee13de2bc881c84b3039458984e7014a18fcaca816d04b214dca5588590bfa20dc700919d065f4a9c31442738a6e216441b8e0122ea43f4081914284b356540b684e7014a17cca5540e5865e03740728273065e25e41978043018202cc07282731296274c7de825900fe22bc432432f84e60394452427381ca0304059863f065e09cc021806f0eea03748dc406f809e13ac037427381ca03040598273097213ac714903b0286062c7f64273865e039481480c10166013c31f806f208236c481d827307d752b43bb432f81ca0304059863f1b060fac653892d2076062ca5688e881cb030405984e7014a17cc19784f701ca010ca5594530eea060441580dd29fa023c5618fa1107e35dc13784d501de40dc30b40e5865e13dc2f984e7014a514c40294b71056225438987170e3e53f47a18f391e6e151c23580e5119113de19785f3018202cc05284f704b201fca298adb10561c7ca7e88ac89ef0304006832f0be6139c052858507910cbe2f980c101660294027832f09ee5a7425c84eb1c52050c56d8717161a0d7a27bc5f309ce029431f806f28a62114415883b0f6e380427b9038924b12ac24f91b6865f17cc06080b309ce029431f8d83001a0fac6d89453108a20ac41d8e01065d23ae47591b8921f0654482c2b31e0123ae875867f226122ee25c8e2880df12d40378e372bde34ac49d809887d7095c6c1804f2d3a12e49169199263a01b477b83ea91473da41178f7a903b1cc440e489f84560bba448c8490e3e483a438c22f21bd2076b6a8aa68d574fcc3554813807a228a241c0490905200e26a95cc8f8f12b43e347fd809e1ff2367d25f12ad0efe26783be87a7135c1e9424189ae09022aac36b0aa919e626b957e8cbb135ca68464989ae48522fdc4d72871089e26b82268bf313749b445678ace549a2e7c5f311e9172e38996b087930f24401855d105653f444f458589562492285d1b921ce20748c344f781ba46da1dec21f0e5907b62a383bc833f139c05285f312b902fe2c185ce816702cc0f680dd033e02fc27b80df004a3cfc6a0867889ef0b4c273969d009200943ba842f203238dcaf78d410a221604824866910e102fe16984e701be3cccb4e9013174219a427b8e37017e57ba27bc929238e402a0f6c0b3033e07b427b88bb0a1612cc90c84e712f2) (q (ReplayFast.packedGroup 6 0x6c799893d025601ac00d8f3f2bea039a00dc0e50086031c00d810501ba023c04a8216820b030465380dd0086085a00dc0c701ca3614a7184b51c6e141c2bc8511020a12ac881817d09de131c00d85370cb6139442c873718990416060802d169232c2063c0e505aa0e4cb4e84b91cfa5afc263801b0cb61bc4063849f01ba003405984b711c6060c153871720f635fc89640c781ca0b541c98e7d098e006c32c85810cb6550425c810501ba003402180b3018e158c3ba88e2818f023c0068c3705c2031c4158b5d106e1124789818f009a060a082c0e505aa0e4c73e84c7003619642c484b909e6156c2be810505c21b0435b882b273a08421c9c00d07265b54170882b106e380417080dd105600342729485230d0b560728d8529c612d42bc96d50dba12ac16a40e581ca107c81d85ad201d107e6c294e3096a1ef482040e588b6039420f89291b62158c14d969d12561bf220fc45b083e12e473e801b05e222741628bf705fe2f1220fc0e5083d116e072808f08b602546d8841e88b7401c3b59024883f51e423e810b905620dc2728e01290a4062072cd8529c612d446c84ab097e521c41892472d3e4b04822406b80d6042c07283eb81820fac18e8fb687d7030424f80dd005a3e9218ec94f129604ac7de40e58216039403540c5818a131c2d240e581ba003402180a509ca03943ba8fa081cb00347c885f7011e121ca55826f15860604072410b821601aa10bc7752371060e052825721cd042e0c1810b063a1274255849f1c36467478482171c5246e40a182870ec10c76060802d063a0e5409f85270f6645b218ec0c1005a010c06e87750a15042e02794e31b06042c2558b728307010c0068183093a12ac24f831d1b0a050c1ca813f1c52472c2e5892523360b3c56c431d893e12ac006831d01ba142a1c9c0dd12490c76a7182d581ba003405290e904af13943094211906e08420c1c00d030636141ca8527001a090eae0916d1056037441b8e010725060eae0882b106e060c108c0dd001a38042854183809e042e71b87e10a2204dc42995c0811b02943ba876717e617e4a568e010a2a001438f871d0e2a060c2fa883909ea1f3c425406b80d63cfc108808d1b0a0fac81d408da03a3fb41219029059e023425a8507021630d2121cd83011b062c81d406b80d61274121808d1b0a050c7148db0848724cc0958584811b127c027808d04865a74a7182d320320b5442c4243863a127424f84ab014a090c3fe901b1b9a372c71b87e1092e17dc909825709ca0e3ca5542578e8a16cc81b8790811b12741788d83011e085c6d8406b811a01ac20f8f371e6a139c79e8f350bee0294060807904ad107e6c28143027e0e5420f88bb0ffa52b42a4441fa02a40947fb883f09c243e21cac14300aa064c26a834b072a4e8c08d89af00422be435e881708b64894326406b811a02940358f350bee039c09582579e76557c2fc412b89661e7cb4f84c72dc1039e79e89470f6d01ae178808f1f2e095ca6d814326b6257c010926300d61e8c3bf92f4811b02344a6850701ce12e4a71825f19662e64714812b062255cc65640e7809e090ca35882b083e1f8c07347fda072139c80c47e39c6e1f84288813727b1107e16a901484873f8c7f284e71fd5039e07384e7031640e2073c18b2031023617880e712ae1eb43f1808d128a3cbc4568167906205fc38f8a66811b0bc4047808d012b12e410b408d84ae4d6c4ab82f1011e257c04a816d02ce011ca35808d106204dc923933724c601ac3bf92f52d9a14f20b3cfe31fce3fac2fb829312c502364ab8095033202bc0b6825712be360c283847f1062257439a808d1fc60a4c4b0408d84ae4d6c02782f1011e0774046841f266e2aac53d833b24c601b412185af11a250ec0b38aa8812b095c4af935b12ae141c178808f012a04dc99b801f24c601ac0e8877f0a8e053c3fe87312d9a16e41f08b2892bf1b5c34286910da62cf46e6409584ae4d6c02782f1011e257c140934108da0254b4c495f92ae257c0238fe31fce3fac2fb89638e3e1574ac887b692bf360c4ab850708fe20c439a895d12c2257c0bf88f892c33f8c7f585f70e3e1574ae4495f811a05fc537408d85e2023c12b935b009e3ecc909808d03ae00cc074817f01f9257641588371c0240ba4abc467055a4d044a6cf35128a17dc4a3c7831055250e0c995009277252c4e945a58b1a1694b18473b90c220049d040798b1a58c43cf80790e7524e605781250469187e38b866b0c3d24b611b8e548c2705f42918ed30c2652aa252c4a5167d0cde0598337237513e6361947f09f20db434e851b2ab9134e2699492860b250c4f1830512c92486160865c923f135c2ff8a8b082a18ca47ec5ff115e11ec15d865c91d31aec2a7857a91bb175490c48c98796032a103c207043522fe191832705ba0952457c7ab07f2533a428c4c9062e524a18fc5ff0bc6175418f962a908712ccb70482789ae17fc4e2847b0c65202626485e0900b02cc8dd818b21d91f9e0598fef031640f23f0c4b527711e8e026930b26b20d241d6925f25be04723c8c4ab1ff91bf624f903e8b9712ac24f91408a9336c47fa8a031ff9139e2558a0287ef0fdc8d6442f823e477c5034419895a12ac97581ef1f7d0f4624f9682879f02cc87f876b21a50e365398a7707a229d21afc28f10a1) (ReplayFast.packedGroup 6 0x2c0428d943b092a0fae24e831487bf006c07a85ff0182178400d85ff177a524c26b95bd01ea03041c743c982c2006ca498271151617fc5de84d72b7a03d4060891f081a0e3a138c161003617fc32b8bbd2926135cade80f52a82030431888e90c5e09c449c83c9033217841c743c982c2006c07a82d50bfe030439283df10120f221efc01b0bfe55040b0865711d218c407a84d72b7a18bc13887252baa156c3898bbd292603040b6841305ca2c04011c20f0046490427e8495093a42f21e4c5ff09ae56f45de9493071f25f4172832b86f20da40a581c8862b19cca8c41618036135c2ff86330cae164c06082d515aa03d40b0857b0d162ef4a4985e105ca16e41bc84b70a3638dc0c7c57701be3d0a0b0c4d70bfe18cc32e8bbd292655040ee85730412080c15d821711961784172821b0b720dc41fe83e10d5a032a07ac01b05aa2b548ff83c901ea1bfc37684cd0562042a07ac01b05aa2b541e4871323fe135c27785ff2926195c24880f51516192414082b5062e0c5402b819702c22ccc28380c1031e0e3c1f086df04833234681875719f5063e20484bf065609040c785da8483141c8228b050eae2caa07ac4d70b260bc404785070bfe550431886bb11d218bc49c80f525aa06640bd88f9043d03d62ff9541048203d21e4d1ff09ae13bc2ff865d0c6619e415a80572a06504c08585a710a21bb42dc8bbd0cae0f840658551092205841e543938dbe19c45e0431d8ac208ec5d44161833202bc10d8161006503262ff882708f62a2c15a80c885ab206c00d4273815e087c96485a70c9507de2ff86571dc63b0a07ac2f100fe023c61284cd03ee0954351943701ea145c2814217815e0664323817b1216240c478890711de17043ac911683c7086c03c85310e1e1c240cc817b0bc2062e2dc88c881931ac46a38509299d01e6aa0821b101e10ac248803304421a9200dc18b0036136497a8079019209cc10b88651626078c18e80df05a9085e13980c90036136448c801b032a56544d68b1300f2085c7bd96471ed10c767d28fc51ed209147c542738192062c00d84d91232006c54a8273042f037c01a847f1062215c00a801b09b24bd45898079096e43ac10b81392c621e348df427380362a5400a84d926462c4c03c8fa51f323e2c31483312c623ef2064c18b0036136497a8b1300f2488424e82730192243c43288a329fa20c492388650a6e143408340c99626141c54a8e97019200d4432910b02fe5462139cbaf10ca078eaca816d09b24c8c4868b1304e5032626c84f101562a540c38e970192006439886e3029e189c0df8162831701e400d8b1309b24bd4ae182b900a62a54432960902da49e414081e303160b567d290eb102644c20f1c07900362c4c26c92f52b860ae40298a9510ca58240b6927905022434475818b9232062c43882cf03c60fbc415946b2215062e3e290c080f301e400d84d925ea2c4c283818b0e620c7416a92a72d9a33f406f866f01961da47c7431d8036136497a818b00f20b5495384ef093a5b3418e8391809256ea18ed6cd162609d418e816d030e26fc452431daa560bae01a95ba85ab006c26c92f500f22c4c28384f70317006c589807909b24bd40ca89ad2b2a02f401a828105660b5417584ef0966127423f883310020c74add87870e2e438c0c591a0863b037c7c088c71f1d0bae283857904da5b542428ba91066037c18888011dfe58e216ac01b09b2065405e82b3135a00d497a84b70e2e1882064c4d92646061c1bc836908ba06a493b81c880f3006c16a80df0182006c16a8b1300a6136415c8a9525ea58240b692790502570c175871f063a03241c892a700f219fa1c8c53b10ba20bc3db85b321b90c7600d8b1309b24bd415c8053152a58240b682d505d60c7495384ef1eb6127428c431d8e3e0c7485c87f722450c762fb80a509ca52aa175c0cb23a61c5c33788611002531486c85b322410b5615c960902da570c41f89bf1626141c26c92f505721cc4b04816d2b8602c446f853d19de21740e181c5037220bc5578c8f16c60e4448c946a854f0f7c556421182f259720f1c2cf2cf9032606490f8811b062c046418f82fa45649c141838d163a8a085d28326b5041692481e2818f33f41758cfa80d7119c15684d5117d006e00d80db00d6006c0638840819b277416940c7821653f2035c01b00fa01ac48e80c700d6403c00d803d095a016c095904128f215e4a7e823d106620ac41888350f16213c923879b011204e47f690410a6e13940b695bb0e26025482486cf0cf61c6c2e888650eba119c64f40c7803601ac095807d123a4104a7e8831248e215c415884f095a14dc272853502da1c4c04a90490f1a1c6c09c88652d623fb204ac54708e61df43c281cc80d704ac00d80df003601ac813924d09ca1ed4415406b895a01f403580a50182406c27285f7079101ae926882b1062491c03584e525825214810406ba49a20c4923882b0f52016c2a3806b249a20ac2ae803d095a1e0cadd860d1a1d01ae23984e500d6502c3c0406b8d6a4a3c92e8325019a073a00dc06b003602541f58095001a031c035801b01ba249a063c09500d6006c060831d012a01ac00d800d018e12cc072849301cf1a2c9d340e58966125c2c685eb2456179a063c06b012a003400d80dd1f0624c492184e5105652147c8409580d6))) (q (ReplayFast.packedGroup 6 0x151c07a81850326070c0e28079151618cc140871322ae07d41038027002e047430380c9003e306437f925501da037406d8d7f1ee503b60b080cb1e86084480140c980f2006c2ff84d7004603d40c286330a8e064c8ab820700be07d45458281243212740e2816d0192192408594cf22da05848228561202501e607a81c50372070c0118193030a006c2a3807700f2540c96a892080f3006c07a855b243212740b680790e2642f203cc01b004603d40c2819309ae191c2b58573038606e40e280772432151c2ff80c10cba08240fd820300f20f1c10d801f14ae495425b80cb134615dc06f815080f30eb402a95410182522c73d811d0976009c076880f00f20e0c39f85b9031d01de90c854705e2032404784bb00ee540c2c5843925aa17ec32e8027003e005c27c811c80ef48642ff95410ae615ac158867908660c9c45f865723f603b403b813481eb006c2a3802309ae17fc0878c6d038e068407a8a8b0c662f2420681f5023503d62ff8c6d2a8206cca81858b09922ef432b854f01e9068626b85ff03422a2c319831703ca524a0d0d219019212ec0e3854703660904a8184c882eb1af41ab410f8036135c2ff80c1004605d4319813d0a8e043c0e484450ae206368e49492821f006c90c849d09ae17fc060802302ea18cc3898a8b050204f42a39541028606f425d848703fa09b413986f1299e1bfc223818d06e20ddc77181a10582164c24784910e56076c3518271021e017c16a8b7701be037417b92c3122e3cca16ac2dd05a909ce00d8023027a050c0fe826d243212ec24381bd09ae17fc06081750c661c4c545828129262ef432b84010b2612440c681a10582076c139810f00be0b7448482d50ac2037c96142dd81b609ba16ad0270ac2401a139c0230036135c2ff86332926486425d86570922123c2c98bbd093a1c4caa080c10e4a1cac17283710d4609c607882eb0a0506862048763225e35fc0d041fd803648640118143097606f426b85ff018205d43198a8b027a151c15d91570cee10ac93d849104e60e240fa8055023e007447c85b70b8a1b7c4ac89e7061a0dea0d9c4d700aa15cc4d7834b0412197496a92652802087a0bac13d0a8e17fcaa0921904e212ec0ba81c9088a06cca81858b197e2ef432b859301e906ce2ff84450a8e550402a8573274626bc10481fd0cba24e4a6784d3036505d690c8271097604f42a385ff037a05d4a81858b05aa1bc4376818d1dc610e42c985fb0af6009c00b873c85ab17fca498bbd0cae164c474857b0cba1b0c465841b058105d60de921904e212ec09e85470bfe550426b805503b215cc9d185c302ea1bc416a84330cba4d0c10481fb0e86161c515873f00f2295c25b85b70ec505d602a93a3037a07642ff95410ae6170c2a384d729262ef446582d505ba18c496a821f02ea16dc2e289750dbe0c1c4f342dd8cba16e410480cb0b6e0f2a16ac2bb118509c62a384d70bfe36140a1847b11fa1eac1fc88af039204fc65f814f14ae16dc0bad26511f104f62a384d70bfe13bc06484bb027a07241388a8b0c66192415a817517a6101c08d4175a59205d497c821e84e3135c27780c90976151c1208cbf0ae219e4a81413d85e2023c2ff9541027a0514692865906460c942ca82b112350906178808f0a8e17fcaa09493177a195c16e8a2b0b2603d493286c10b161a8c33c806b22ad03d61658aeb023503262a385ff2a8236141b280c88047006c01180f50223486426b85ff0bb2177c5c78ee30e6618ca07ac01b2432030400d82d5004603d4088816d093a135c73e831483c703042ea83bf1dc6086ca678a57031f063c25b41118bfe141c26b811103ca31b40a780af11f2092450a8a0d0eb22842088c6f109ae39f42ff8111042e1974319856f0ada17540f186591dc60b043e082e4842f533c2b8832a83c7135c2ff85d50bc60efc77183270436533c15a8a5707c104462ff88430a0e135c30581110b1e1954a9c85dd05ea18cca678b21160a2c9c59284230d71044637883bf1dc6086ca67890b11e2241c1d988f281eb006c2ff80c1292603d45458111062e1782088c01b2432006c26b8023022205b473e83ea8223044400d85ff0046135c0609493177a39f41c7415d82ba1bcc3ab87531901044600d84d709de12742ff8023241603d43198713022103d6011801b11ba2e3a011c01b09ae17fc16a8ad5004603d43198217299e0ddc5458ee30b361ac415d871303c5085e00d82d515aa008c26b85ff01ea18cc3898a8b1a8e1ac415d81e3a4321274088d5bb009204420b0c9d7048103d626b85ff08f623f43d583f9115e07740a7865d0412080c10b40238036135cade8359003617fc0b082d509ae008c31994cf06f256f41b4814b03ca15c40e4402382c2006c26b95bd01ea0b542ff95410ab6078c32e87130dfe533c2b881e50d760de41b883691dc62c040a5859311d21a8c31781c902da181c01141e382c2006c26b95bd01ea0b5456a80c1268609c40f1835982da0fac90c42718c62135c2ff84c918da540c0a78bc903ba0aec10b41e395aa09c416086310bfe135c0ee81d90ae608240fd820b042e078c90c42718c621bc415d841b2a061b0c1ac83690dd9058607a801b04e22a2c1e482c10792058416a801b09ae0f7c0cc80af043e4b242ff816d22ae09c45de94932b7a03d406082e506f2) (q (ReplayFast.packedGroup 6 0x491c51d806281db006c059813501da3fbc24f832f21fd03b60088135093a5a7c08e801b016612ac24f815101da20148bb91e90c2209148e74151921a35048214135823a004400d80b3026a3fbc86990ed28de1844aca95e90092430c87090f702da0a0423f82cf119d04d600891ff253e03b208ec011003602cc8ff95052a4a1f9c021810f07a22f92087c01b01661dd487f406f8022006c059927100de3dac7a0804702fa042e76e951880df0044938801b0182067c03780ed003603d606e880481db006c3f3408d939e4512031c0dd21d9007e00d80b328f640f2008c01f003602cc0088063238a023406f8fc2811b2c4c88484d90096243499189ad23ca453c3f2886480c7004400f84d91232018c589801b016602347b580df21d90236031946b1056023400d80b301da037c8c6878281db3e9c7cd87871f190236589801b0166014c15c8a95011a006c059809f045e44cc06f8f7c813f006c059883f01be3ec2031c01b0166012c54a8b13121a018c24f91450b6643fa031c04b121a2c4c54a89ad003602cc031808dab4e43dc86190f921c1018ea358831248e314400d80b3239e44f48cb84e10bd1004600f801b0166004426c8b132b86243c884917f10ca05fc19e87c71f86243499191e52352202c8a74011803e006c059808d08322c4c283808d003e006c05995c3121e025403194fd002220c438994b480c7570c00d8617079d004601e890f2b860bc4058801b016653f409c883310621f6c39a809f0ac6004477c861700c6473a04fc275045e408c0c3911a812b3dac7c688211f61023600f8b130a0e007c5d795c3126a5b542bc84f70a8e33a200fc01f0216007c00d80b30182025408e8b7f003e023404ac0b30036007c060809516fe12d4243809e812b007c06e800d1b0a043a02dc0dd2381007e00d80b3208e376c02d80b30036007c8159091096a5a7c03780ec803f006c05990471bb6007c02dc0632079007e059801b208e025438980c101ea3d0402d84ad007a53f44198831106a200442b879b003e20a4821855d026a04dc09c8fef1a7a1cc481a847304220d340e8413581121e3411b904b29460a0447a8624803f151c00f40f5896a5a7c07a408d81ba0232064c143117502360068043003602cc09a4063893e018c059801b1bae023204ac09501920304059801b023a0506021801b0166037409ac7752375032604a80c9003602cc823903d026a27747a04135893e006c05984f30972410cadf87b6812b032404a95a30217006c05980c102160462088c2191005025606495a3003602cc455801b0166411c064882909e6410c25a87b7105620c44279247003602cc00f84e50a6e05b404a40c98192151c08881350086006c05981410eea47920a0c01b016605049c380dd23750506418924701ba4b0425b4135803602cc060811d801a252c4a991e48223006c0599047209640f438b876681930324059801b0a8e044408c801e81e7364c7be8f8d030a03cc3b64119803602cc06e80db1f4d044600d80b31b0a01bc076801b01662dfc06e810f803602cc052825721d90326059801b0182151c06484e901ea007c085c00d12763f0a07ac4871b0603b404fc00d1296027c8f540eda08e412cb7490108193006c05980c12b7a13bc3df801f9e8212b47a09047209600f4b0d401b8036135c2ff80c1003e01e6055821b247a03b43198079019103b69b394c9162602ac26b85ff043e455c96a85a7040e2a2c54a818728de0adc00c802302c6085c222818c8193135c2ff80ab043653241df9367247a48649388b132a82197431982b72826153c2ea857b2a0611ec21c868b0d1a20242d3890d0cee2a540c393430032058c22281bd034a0eb41c1401f803e006c91e84d70bfe151c08891cc80f3135c2ff8547239a174c1df4027860a032449b830912a9007e00d801f2479008e0f285e0803f042c389801b0a8e01e407a801f2c6202bc00b802709ae39f40119219093a04640c981c3038a07d408e86070dfe2e3c2ea8a8b0502043c12180ec821f006c03c92190216151c08c80f5004e008c00b819303ea070c08e86070dfe07140b6849d003e58c426b8e7d0b4203040b0810e8233006c90c810b0a8e03d403c802302322a2c2b785d503ee04d208cc01b004601e407a8547021648640a0849d0e2602bc26b8e7d0502046493293bf07a6054416e916c82a30e4448441198e2602bc00b8027023e046435f8bbf082210cc47c82dd01d9050626b85ff241604d415a8141063e2a2a09ac017004e07d4217410b80f2006c26b85ff0c6615bc32e854701ea007cb188017004e39f42d080230182486424e85d5171e3b8c3769265021605b40c981c50582295c087c1df1e86273c81f410b89ae17fc31992190baa2e3c2b7865d1cfa047c8ef8119177e0d7415a81e281eb006c91e801b09ae03d410f85ff0436008c2a3810b030a064c0d1410b8036008c07a854709ae17fc10d817500f20efc2c792190bba1754545810b043e10dc08792c9023e0154160410f8036008c07a854709ae17fc10d817500f20efc90c85d51516127410f84370e261044175811e8217135c10f85ff2a820bc415a935b011e455c9648a2b040e061408d40f5803648f403c801b09ae17fc319821b0a8e23741df4079803601e491e40c9860a0c3c180897080f3008c00d84d70bfe) (ReplayFast.packedGroup 6 0x11fc415815b079100ee0d184b324320c1c03383d500760ecc13283d30e2e09d625695ba84cb068c259969e8347019c1ea830707be12bc11e8561258a20cc400878b04ca0f8413a83b3285e197c76381a307a217441e9871308e61b6c98b427584ca0f8403383d5060e0f7c96288330f16158411e84af1036503c1e9426580ce0f5418383df258a20c49238857047a09d426b832907a209b497a82648653135c1ef84af247a4bd41e985370dbe05b429680db0272161213ac06707aa0c1c1ef92c510661f6c2b083b306be0f22132c3df07a62b541c94067860e361403383df0ac212d48ff857909561b72033c4b52bda16341f080672a4a030c13283b3013a521c0e38833064e0c943f88281059a0ca41e4406787c20f4401292190765019613a85870a86002628a84dd093e20ac4188837109e215c9238a3309122c8c2a085290a5614d4004800b00ca019c21a86f50d4e0e5c9698847100e1534341454393ba0f5424f81010a2a137423f946b009216141838543072a134c0bc84908a87489c09f819b060e150c024949510cd04060809518853f1574926866d053d174e150829506f1172e145962c8b87075c12845c18bee3b3447f4011802223922cfc0110b3d0f9e00883e689870044261433f80220cfa1a0c01106810cb6008832c8557004415545b5802216d22d9c0112b0116b60088de88b2b00446f5458f802238622c4c0111c29161e0088da28b0b00447e44577802241c22b8c0111ea915b60088f568aa300446fe40e38022038a2a7c0112151152600890968a7f00447a6453b802237fa292c01120bd145e008905a8a230044826450b8022414a284c01120a9140e0088de289f300446f244f7802242aa273c01121451396008906689c3004483144d380223f2a266c01120dd13260089064897b00447a34497802241a224ac01120c1124e0089094892300447e944878022421222ec0111fa9116e008905688930044704444580223d42219c0111c1510be0089074883f00447a744198022355a209c0111ab110260089072880f004483b43ff80223d221fcc011209d0fae0088df087c300447ed43df80223f5a1eac0111e590f4e0088fdc87a300447e843cf802236921e4c0111f9d0ede0089058876b004482e43b380223f621ccc01121310e4600890b6871f00448464389802242721c3c011213d0de6008908286bb004484443598022421a1a9c01120a10d360089092866f0044853432f802242b2195c01121690c7e0088f4486370044847431780223d2a18ac01121610c3e0088f5286130044859430780223f32182c01120fd0c06008908085ef004483c42f58022422a175c011215d0b960088f5885bb00446fc42d78022384216ac0111aa90b3e0088e0c855300446f642758022367a139c0111b4109c60088e2084b300446a9425789c619a4327424397fa2a142928c04848319b43ee4219887e035a08bc021002a045a0cfc0d1033d085e28a886b146508264f780692b2a012c0da87d3012d07f62b19591290d07ee95694b283eb229cabb41e5894640e20f1c3bd043e35e20efd5df06a60e6419341a3834649bc92641b382b60c6a0b0c5f302c1068e2ae90c68343158c8e8418f854a5a420c6cfeb276e3ff20b0c6611c9505460c0810482831eec556413d834e0b5c439818508ce0edc0e441358ea222a2092c0a3274a53f208ec139094e20f44544105820a0aa208cc5151659043e445921d070d03d605683b481e70b449a4800515b103b603a94df117243bc38588b081cb0a3c45940df8bee5214a6140dda47a036e0d0813c818302bc2fd852f0a6203bc2ff954100aa0764aea83fd0c661afc63140b387fe0f5204fc4bd21f1023602d8a8a80f3136478c406f856a1972031c4d70bfe01e202dc8e90cb9007e24e96468037156c07296d48023016c06d805b003602cc00f806300b6037c00f805b29fa20c4923807d0022006c059902b21da4d9c286809e803f016ca7e8831248e20ac41b88330fb612b400884d7003602cc037808d1626007c80887830a6a1e7c2f88713208618e411e901f0502291a046c01100b653f44188735105620dc01e84ad003602cc06080dd003e043ca188aad02da061c04640dda9fa20c442b84ad00fa135c3cf881b1226410c825889f1fdd01be00887830a6a17c438989c480c72c4c411405b803602cc02d8b1300c601bc7c68f410232006c58980b31e82010c00884d709963ec415a8467032638fc29f92191dba0d3c4708fc7014b56ec38985b880df01bc052805b1b0a0502037c05b1b0a01ba052c05b1b0a018c0378f971b0a006c059804307a257044158831248e1dd400884d7003602cc8bb84cb0f0614d48e785f10e26588a037c06300b62c4c00d80b3202216b481e406380b62c4c00d80b300c63d0408c801b00b62c4c05980631e82010c6cb8d9303ba004415887751dba3ee44168f7d024a03ca031cb130022006c05995251b0a018c1ca813f00de34d400d80dd066d01be00d80b31b6240f4a56900080c7004400d825880b7006c059806f00b63dac7c680631e8205f400884d7014a13943ef4063808e004400d80b326ce3ec40318fa703e23efc6a087751f71018ea188419030e08bc7be405b81da047403184ab0022006c02d8d4101e9016e00d80b300b5018e0768043023a006c059847f1062))))) (q (q (q (ReplayFast.packedGroup 6 0x54141cc84e7060a56540f88315038a030a07fc3052b2a57a407c94130d8a4f9410984b9063a0c52063c0e5062a031c2b08c2f05f6315a063c631018e0c4c2eb40e58186031c22685470721036e013806300ef2c4c1da4051895a5462013c027286205b4a828b132b860adc31f805103be061c283877703de01dc07280db092a518417b40e589ca51841c440db81b60cf440e84e081b7051ca30835880ef0c7c1fc850906a6144422d828b0bfa0ec409a40518876009e9b380e5033e01dc02880db09b602f40b681870346009c0d9829705a203fa0d9c353067a1f1a07fc07701ca18fc17480fe834718fc1748407090e0a0c16880fe833f01dc93c4141815602b4011405180ee014406d80772bd2136418f804726ce107c93880bd07fe0c5c0b68187067a155c25e40ff8a0e2f1a072c07700a3014490640db81b649c421740db86f217f403b95e90a7e13649b380bd107e036c0c3834d099208146a0849280ef0afc15e8b1300ee10bc41f83790a16039429f946f028e1322072c2bd00ee10bc589850b008a0de40ea82bf0b3e20fc14080db069a3504249813902fe08f446280fe81b72c4c2858379094606ca03bc2bd00ee102438294c9060101dea64807716260afc910849d01b6350407284870a320d4a072c0a90bfa222c3f6882f28d60c7c2ac845a81b72c4c06d833103b2121a06dc1eb061101de589863f05d20af415f959528de050425c80c32d3a084c0e2802701ca01dc243844d063501de168819f00ee036a0cfc213062630c2013c027080d0506a37890d057a0afc0a0819f004f102401385130929067e15f82bd121a0504a378b1303465a7c0cf81eb03b20b4423183ef092d07ae12b835c834718fc24e81eb05561fa40d141eb866207660f8835283470cdc024881e833f067c18d41418282101a0cfc3010612118c1974141890e0e1c231838881cb031c03b848701b71c1406540c798b20bfc6164077867a0d4c382852480cb07bc22d403b8a7e570c1ff400f80ca2a54029800f121e00ec2f98077080e102438f817f09c602a426040779042068472d848680770194007890f152a014c58980270a120d4c2b184e30e3e0392007c4d900ca061c05e8281152a014c589803b00ee142c18f8027047207ac2b184e3001e105a03bca9500a6138c03b842f034220aca42837880ef2a54029803b004a0ffc702840880cb00ec03280c700ee1c7c06d82110a7d036e032803b018e01dc38f95c301b608441ff40db80ca00ec06380770e3e2c4c06d8211063d036e03280c7104201de01d8b1301b601dc20f40db9626243c29f806b0a15031e26480c72b86243c24a882109c9031e589851080cb019401d8b13018e00941fc40c7804a0ffc035849480cb0ae401d8065083e139458980778a1201ae0a094fc80cb00ec4248881110620bc03283f529fa12f2032d4fd062d00eeaf48281121a17cc589803b00ca01ac8e893991066198c32f88010c4a1c7c41f8935070d01ae22d8509093e1c7cac8847c80cb0654aca403b96261364af4860b0076127425c85b3055e582c2ae83b7092659341c3403b8a0e56540b6890d009617cc54a803b092e138c02fc0a7295500ee26f849f13e652aa013cb1307f1008e0d18027004613ac01d402387aa008c0cf83e08047008c1d9802700be0f4c38b806508ba538c1ea803d04e9017e013969d07aa151c01183b3079220a405485f70ab21172013c3df004e0f4401183b30cda15743db883310023bfc1e4402787be008c1d9805f004e0f4c36f866b0aba143c96f8cf0804f008c1d9802700cf217c3db405f80460ecc1e485f707be156c3db883310622004923861f07a6009e01183b3007609cc29b874d02da124415681ec804700ec13983cf09ae019c1f0802304ca19e415886490e2624e42ad84d30652161491e806b01b607140e181b900ed008e03383e10bfe008c2d281a28047019c1f085ff09ae00ec1ef80c70792009c54582bb0922008c26986470762076410d805f127e16ec4e541d980ce0f84013802309ae17fc31984d103b21a2c10341d980ce0f842ff84d70c661c0c01d8a8b0576475a011c03b00ce0f840138a8b057617fc26b8633079e09cc06383df07a202bc10d821f0046169c10183fd03b2068a101c03b00ce0f8454582bb092217fc26b86330e4e1afc35983d30ce211343aa8ca10b7e3272013c06707c217fc26b803b04e60f3c2b58573046600ec26b806707c20f241e884d3004e197414082bb092205e41d8845325ea0f4a013c03b09ae019c1f080c707a217fc31786310406490410d820f004e12a42f0420389a6156c38983290b0a18c401d862f079e09cc03383e1018e0f241e885ff0e065754011934d086e13f4101834b260e12441f3851c840700ec03383e1018e17fc107811f03ae05b421592bb1c6e59741ea40c78076135c03383e104060f44389830710360f7c1e986710dbe031a194c1730d29080e2ff865d040618ca183c3df07a2019c1f085ff09ae4a1c40d83d30ce21b7c529821b02ea0f1c319406780ce067c1ea4067860e0f7c255806707a2199c194845d0b060f2431f82d105d230fc62290a10b2d0ca603383d1060e0f7c333863f096a0ba461c83c8860f067ca9283d4833f38141e44067a432127431f803b033e0f5401e806684cb17fc905403b8076068e032845c80cf) (q (ReplayFast.packedGroup 6 0x43637181b1043102e676e803b1e6e0256137951a8077068404a80b91f4a3e4401d937d1ec100ee0d080b9007602547d292711f06018c19e813502cd02e601d916b0172570c58984d9012a3e2c7b48f990092396c546881f1f7a1e7c7db40b98342023c01d80b903ce136405c879f24421274ae18d951b223e347dc8049001211fa05cd2210076025425d95f922d63f0a04ac1a1012a068c05c81a1007651ac41988310fe2491c0868c510411043601d81a1012a1364b058f83135a0054aac925a8173068404a803b093a02e4b31849f1f41025601d81a1012a243c1044095ab862c4c05c83c3012a067ca64810c833f17cc38f82a503f9043601d8f81065a3e3c149817f0cc2067c9b98f6e817300ec0d0810d017248d492d80d3059a068c0d08f910bee00ec1048293033603e42d5820d02cf4dcc7b940b9834200ec00a80b909b2043410484ef093a059c0d1cb131ec1059e0b3946a8173136401d80b9249e2442086c03b034204340d18f9084131e3c41f410d89b200ec0d0960b021a3e0c0d1d235056657aa086c4d9007626b400a925b059a2464a4e403b8342009c2b8853f09b200ec2778317093a0a3c0ea8563021a5274967833f059a24b20d0c1a10162068c0f7806324e24df49b98f5d1ede05cc53883b11f01068e0d084d925ea068c1048f8b1f8a4dcc15c8ae724f23dec432816d1f320a040ab871b10b214f20d1c1a309b24bd4b05873115ce2c4cb66850719fa0c4c3fc84f08347068c58981a105e20ffc7ae93731ede05cc291946100363e1a0d1c1a103463e047c6870529923e3a0d1c20f26e6230458984d905722b9c10b816d045e068c7d88fab084e14da0d1c1a311223df20d1c8911f36068c7dc422f9ed221947cc8f7b0a263f0a0d0c22f056e06842b88787062d0686589822f26e606847b48f7b10ca0654521819b2c9506869b98b13053606847b18f7502e65324065866f0ac624ba0d0d373162626b40ca80151486496c2b1819b059a0684a648f7f27563db20d0c563053619bc9d88ea711063d7c41781a0856f2c4c11782b70ae2208418f42b789b20bc41e1822f03ba0b0c05e920d002a034c122c1b9266908be05881ef00c6136c14b822f10364dcc93a82b71eb609147bf42b782f2055ca84422f816207bc9b980631ee20adc76e822e856f4df47af42af808639b428842ad82ee366421782af0a1601ac29f96470956127c1568492855f366421782af0ba645b2157c4ab095a124c064853e855b13ac1a642ab92960baa145c00d0ae10a0e006827f93220baa13ecb8b17060f145ca42779922103a13ac3a119760f32139c30d0622322a132c6b30e5908ee17287390ad908ce013886502fe2c4c28b421780a6570c109c0ad0ec90846267950d034e008406b816b087e3a920c8c49d105a591c011852509b2064201fc1df020200fc011420f8412003c2b64209804e15c2103c57f26990816769831e83d71ce40f5411788ca064c51581170a8e0742101c0752c61045e232819314560d1c1b1811b022e499492d958511cd07c61be807104a107be01383d483d7138c28a886b0915077e004938681ff127c07f41d9aa96089a0d9c02701c2008a0d1c4dd21f1067e1d885c0807300e409c827e828f40c479c8865206a3b24817413581d6011caf0942d06c103fe26e82168157111c0a7406389b602ac0318603043e0d44013806301fe49c4a8192190bbe4cd430184db0156086c384821f1036032c2dc81c5037e290a07fc6030d361a6434784db057e1c9431d92710ace540a06cc7af0782110406c40db90aa21a2031c02700c64d9c2ff80e526fa036a072d4cd0e92111c06b40db804e141c99a80db0372071440d80d301960054906862d0c4d036e0138507266a136c05c80bd002a18b4069881b037e189c0654063a4e2018c345869d26ce036c072857b06a253248ab40e5804e035426d84ef0156086c6a094c922ae0efca9c863281b7136c01380ab0436018c9b380e509de4cd427e80db010212ec07f80152a5653248ab80cb0e82071431985df0b7103fe34584ff01a609443a4836b103606fc8ab80cb133216e2040c0750101039626d80ab004e086c0689431247a0394ae98b7c81cb4cd490c84db056e549c31c85e30ee64b5206dc209004d031e87487c3225d0206b30849a80c7136c055821b0a664dcc013c063004e020493883048103031c01380450ada036c9b38187071e139c266822f010211ba063c0c7004e01142b680db01f250cca188305073208e49b382e904fa577c5bb40c7804e031c9b384e6818f009c938830501b601142b68039067a031c1cc82b7286203941c7828b01fe08dc041832703822a0a07fc30505162d941cc8319179e2f5411282cd060a172c177886d0faa108c22385a124a22f6483587570df619f2072c027286205b415b9271060a036c19e80450ada00e41918321071e112c11b828b0b961f643ed881510660fcc38986350ab64742063c02724e20c1406d833d008a15b401c82f104720e3c2e587db0f32031c1368d410d8e13da063c02724e20c1406d833d05e201142b6823905d22dd417f8b80808b036c01395e92b2a541414082bd057e05b40318399071e0ba418284e7008a0cf40ea80ff026a031c07283af062a08ec0f487d50fb2494440a827705f60fb209ac02701b657a415e82bf00c6) (ReplayFast.packedGroup 6 0x15c428380f5000a0094271803b1e7e010c6c68d890ae214dc0ef951910b23edc24e85ec804b141c01285f300760424271802302a200ec059817500be3cc2084c167004b009428340f582ea09ba053c03b004605f418f402589c601ec33180250076029c20982d500460ffc0518043054252bc1378417083e03bc2ad855d09aa40dc088830e814f138c03d85f3004a00ec07a8f33007635346a58d511a9e02b40b68151016605d479880a711423a2c42c92c11e86151c23581cd03a206b4084800116b63cea0bac4512a1a069c77e40f582da09bc228950d034e4eec039807101ae1b2c21f8af9070501ee0a880b3000a00ec29f8d771e6e01ec7d28fa709c605d42a281671f0605b4561818100aa03bc41f81a7206e135436580f482eb02cc0028fa500763cdc137816789c617cc0518043109a559c26087a7105602d430e848482a305d4059800502ce14fc6bb807b1f4a035417187930086141c08b8151107d059e0b382e301aa05d40d0800500862be493392650a0e1e4c08b83bb08a209bcad041a3aa1a09ba0b3c175000a15c420c82590342025417292c110c22174400882f274217c40d1884302cd068e00285710f6e0c3a04ac1a11da60c7c16a84190826096400285710a8e4bd4b4f88d7098a1274021951903be02540a8816d088a03bc5f6841f02562d6c18783ff1de20c5a0d0c0b3000a06847cc82a11f2106860598005052a0a1c7d24175807602cc79b80051e7e05d479e87b710662004a2a8f3482eb00ec0028f3f1a96353c0118f35015217dc00082031e75000624f80090002207a07fc6871af10306259966281670014060803b1e7e15c407f8fbd014636346c481751f86138c0ef8fb7096602cca39960482eb0014060857101fe3ef46c581e6826b1f3417640ff800a03042b88d8d1b1200ec79f80ff1f8657e40ef8fb681ff001406080ff1f6e02cc9ff8839091503fe271803b000a030479f85711b16537c16680b30086441443788650682309460140c18076030407f81352bf202cc0068f3d1e82056c41587b6800300042fc413581fe00ec0068d4f1a963cf479d810b80121eda07fc00d01820bc4047803b01fe079c7a040ff807603fc085871f1e7222dc79988bd290d042e2f9803b15b602a479a40ff818200ec0068f4302163d042f987390cc22f8c02c807501fe3cea085c03b001a3d0c38b8d5101820bc404795f9091a3cec059828109ba22cc2ad856304f63cca060c03b0046001414540b98e1a0f02059c0051f3200ec0068f34811b095419340418eca3cea002c00509ae01040f7841f062e4bd41488df305c9010600280b3034e010445c80b907ba023205cc03b1e723cbc49985188167083c002803b01723d0479884e3014e228439494aa811b010c085404189ae00140d38185021a28fa002c041007600141ff8f33011a12fc6b48d6500763ccc1ff84ab03be0254ad28f86800b0aec05980050bfe083caa08a8b03de0b5449c80b99dba0252002c81b01661cac50c817501720bc406080050342135c10684f12a1a034c37481b9037e11a413781348173206c26b80b9011e01fc2338c25296223b40d1823b061e47b42b641a389de300c25d41758576206c1728d9b1b3a05d405c8c251ca61c820bac81b05ca02b47e38d9d1b3602cc15d800502ea08d449c80ed16f905d640d82bb1f3a138c01d8f4305a20a1c2fe815b16ae1e740e9938328423db2059c2bb016618d209ac03b1e821c1479a40c181720b940ba856c816715bc2ad82bb09ae18e432e8603018202cc0f740c1841a13c410880d301b206e40df841c81670c5c2b6815b10563b74170408d9a8204d2020c005103600ec0208f3d1e86008c1078f410cca02cc79c84d703ba1ce404682b509de155424e8f351c8a17f41668e4b17c6223c02c807510764de479d408d807601047a18023041e3d0410c80b88083023402082e50182085c05c40c180820b94046863f04760c3c33280b3083e135c15a834f045e309a020c4d709de1274020820d2a1a09bca8c408d8166077406080b9011a083c0d1408d883e15b415a865d011a07da117c28d062d030617880c10347068c7df421984ae3cd2059c4cb0165085e12b8316816700ec0598022841f21dc06040b38786077401d820f1e7a085c05c80c104da02cc14b8f410cce0b045b84217841e21dc90c803b1e82127479e8e5924b60b3479a82a31e51083e10b84ab1036083a10bc217106a1e9c16c421790364d94107c6f91f81083672c84ee84131be47ce41fd89c64f4a0d1cd911b2a00ec7a0856d0956077c04a95a51f7106860d08fc10cce3f1a0d0c6690ce23efa0bac705062d03062ff800509ae02e401d80c10282008c79e821b09de206c27882e31cb22b547a1814f01a619c436f8d2d037e33ec0ba82608183135c021921925ea127425d81a105aa0c3c17286710dbe2f94a8c8095090603020d0d219093a3964a86809481830c7c1ff816d018100166a08004833f02b410d4005800a07bc12c841902cf077c22240058b42135c01d84ef093a04d479d8d4f1a961454004881f08fa00040018005009228cc2fc883910b613d42a58534826b010c26b84ef093a56ecae095190e2620ac0b6826f106e069ca86802100b219d40b18a33099e14c429783351b022faa05cc0b90a7e35c46ba803b1e6e069c45c81df1f41))) (q (ReplayFast.packedGroup 6 0xdf425a809109d202cc0b4814f01ee16e434e81832926165a00bc077045201b400b80af0282029c04d849d11ae151c0e381c324be02cc973817d055d02ce0c88576814f005c1bb836b06e60dfc9cd40a5845201b492a850680ef029403b84b900da2032052c4b9045208c4061860f064901de036822909724c842c8823106fa476c28f809d15ae01da03dd5871da6116a03bc4f32d7e070c0e381bd02ca561c3ff834c801f0094020800f0046000c27185f302490106001800f00460094271804101c204942fe8378808301ec24e804100ee0ad426b802509c6000c0078023006e0494a6395ba80f74864020405f81c2017a03bc0770006003c011807b006e0e1c0c0805080f7003c0118025000601ec2fe84e302490256070883e80f7003c0118003006e121c25791d480ef000c0078023008227742d089d301c235041a6405f895a16d2020c0410a92003c011800304fe008c2d089d28083003c0028022801f009400194fd1056003c013815b05e900960018025004601dc020805f032a139a02fc16d004e0cac38f82a7030e1332020c025004601ec012802300be0e64013832b09b2581c020830480ef009403b802280f7139c013832b09b22b9c939830510420ed202fc02706562c4cae18905076a0c1441084e680831e1c1c7403b9626008a012c0050732000c49d8003004a139c0c0803700a10096002839909ae000c01b82b5095a274c2d0881b08ce38fc1a7839124d20292002c0e10007010418b803b0082008c0028571016614fc15085f7004a107c00182e50e760d0a001c0050082009420f803b004606042b880b30a7e151c00186630cda15b418780c5014e1112001c0050082009420f85710076008c059853f0542000c04a856c804b00140208571016614fc01282e50bee00ec01182a112464e82012c005008215c401d8023016614fc1508205000a0104012805f0ae202cc29f86810f0e0ffa02fc041000a151c2b885f70076008c059853f054209bc02180b510321e9427184dd100215b42229253018a0c3a020c0b300be01ec02080a281bf13fc10e925a814705d49dd81a7030a1b2c3c9404180f6010402f81a1014602cc00286d90d1e1b546c78d3b1aee35bc2fb8d8125a622049d08d9d0a8e069c2288185039a0fdc5aa407b80820014137807b1b1e34ec6b78d81014f1374021881880f70104137807b1ee2029c7c98d6d000a3e640598f9100be01040d080df15723e7206fc1930a8e11ac0e68b0703a206b418682fb14562b1c1128ae4814f01ec020826f000a3e641e180a71f3602cc01d82c71ada017c0d082e30f260354946836d01be03ac7ce8731041224bc13a8f810ab6381a075c005016600ec16380410342151c60a40df800a3e640598f9100820684012866f1f3a151c5ff407b808209bc0d080b3000a00ec07582c700f63e946c58f7b10ca0ec407984531f863f143238bdf0f2611c423b407b81d6010413780a700f617dc02f81a1004a02cc002803b008602d440c87a50f3a20043f89211020a1c7c04f8625031e358c2ae8f6f01be3de2082c0b3107e1374a2a8fab04063eb2053c0410342028c02180a7016903ae020826f00be0094059819301d601541a58743023e046c01080e90672051427f80d324b61e4c9948803033606f443e855b020a042408c8fb882130b34271804104de068405180b328ee105c7b94105800a3dec7e18fb7026a0552075c05f008202cc00280eb1f4a362c7c5810f01ea3f0a075c04101d617dc020805f0326001405187a50f3a1fc49699567020a09e47c68d6701e9041602081a1007602cc00282c5059a537c56e8fa081d7010cb0f40df825a015407a82e30f260b1c515825d0692550a02fc0410342001402f8ed31ed1017e02f804103423b4a02fc041008606840598f611ebe17dc06f805f1ece12849258f65111201d43d381a32c3d017e0758f5f0082010c02f8f6b09c62062075cd5b1abe01040ef82031ec9037e6ad8d5f01663d84020866f0cda3db47b3854709e612cc0ef8f64808300ec0028f3f01d63d0c06f80411e5e3cd42fb80a90a8e11ac0828f3102e654749db819b11723cec9699508820b069c0c440eb8076010479780051e7e3cd42fb80b31e6e0a2405487172742220444292d3248e3cec29c807502e6543479840df807601047978f3501d600ec79c80051e7e3d0c38c80b31e6e19bc144817f2662037a075c03b016600141638f3f1e6e3cd414480eb1e62041422181a70a8e22e43ad8b54820b00ec0758f31034e5434010816b098a4bd2075c03b1e7202cc00282c700823cbc79f8f371e6a0a240a680eb076205c40ac87cb0fe2171c7a0864702bd010601d80051e7e3cd42fb80a91a96353c02080011e750106020803b1e6a02cc79b80051e7e01d4b188f3d28aa49bc3db4041807602cc79b8f35000a3cfc08285f70152352c6a780ad0f0e00040208f32820b00ec0028f3f01663cdc00a803500aa3ccc2b18e81294e09047a088331e7a58c4499848080cf019c29b40f58f260b8c06a811680071c7c2f994af0c46000c44040a7aace1e7203dc03b1f623d040c080430209000e001956680bf09bc0b680b3014e0f74a8681a7004201ccb08402582a201ec002803b004a3f0c7a08043054256842b6803b1e8202cc0be826f02ea3daa012c1510166001401d80251e7e) (q (ReplayFast.packedGroup 6 0x22e402284c509d205ac0b28ea527de00440e286870dd218542dc806e80ef001402f80d3004201040228077098a3b047524077800a017c45c80d1224d01be00280d10006441c08e91e280cb001472c84f280bf069c0024041800a069c0028045008222e4028c8f72431011600282db0362035a020c0052a1a0bc4022808f00810116002868f004248640d38ea5008a0ad471f85e329790116002868f0422069c40d86d30d0a0054a338021247a135c08688730e5e058c31c81c5050201b47288ed31bc101060028071004248f426b8555070647d4094810d1036069c236816b02c6133c297853103864bf431992c90e5e1acc1d6403f8c825b542b09180806b4d8c002401f803e13ba013c00f0772106c10f82648047175c1ed8a8e802f005c54c830d1501005e189831114f1004e29381f510e9004620193ec801f02b4002c00f09ba001401380230026127c9c381df105620dc127400f802e00440228035001e0014013805f004500d600b8d410009005e002800f066e135c03b8035002e0d3201ac005001e0cdc013802313a60096a928002801f003c0088035004a361427b403bab7a000a01ac0350b4212ac01d84ab000a009c01180430fa201f425580050bfe1684013802309ae004431986390b160a04070916d25ea05b48e680dd04da10bc25b823d0dbe2eb201dc003000a009c01180430bfe135c0088d8525ea11ec9f195ba806b00142ff9541004e008c26b8011095600d40018d8506ca01ec97a803e806b00142ff84d7004e008c02180350e2619e431c82810576019201ac005004e5ad4011401783660012007c011001e36142248016801f18fc00740178c7e001401380230c1610cc02080430956005ca8c8181006a029c1c4402d896a000a002c01100760014006800500220aac016893b093e000c2a7804d1d5900160028051012a01bc0088193001e000ca7e80e11062154416e842f248e077c2b192c10a6a0d3425b87130256151c23587810af22d1c67440a78022064c0a1804d01de489c88e9037278a069465d939a812b02542e98017015e029c2a882dd03be0d32057c2f707d60aa40ef40a78022050c0268563290e3664419816d030200d440093a301de489c466911d276206a40d28af902a632ec9cd81d11286151c06540959b0a0042028c01100aa00140288193274601ec001801101c253f4156853b0aa20b742648009015e03bc81b8b5b069901ee1ca801080a300142e9805100df00142e98003008601961f88181012901460088d85027e032405984c303c101166c28002800b00442c4858f0a92077c2a78d85000900fe1a6832f053a0e22008c011004600fc02292a7000627740324045807e00440118507008e0114a8c84ad254e000a022c047004e01ec00194fd095a04e408e88312b76215c296804509b24bd43cf832e808b1c5c3ac959f0a9d00fe00880230a0e0114023806f007e0144001403f8022008c0138045008e141c037803f121a5464033849f066d00fe01f82ea814b011c028406f82da05fc03d800329fa12b409c883110ae491c03794c902da029448282332582032a052c0a5092501be001802705e258242bc85b304da32445d440458022008c01383b70a2e1edc418924725825324292401180860044001800f095a029c62595192b760114389812100de0a0a053c011000653f441892471476004400185a113a60482008c01109f2140c0ef845b014e538c1da969d1a8214947c48516814f004427c850303be116c25a8507076e12ac65785472c32030a008c011014e05f40218ed32a320a8424e84ab24320baa053c17d0086029c01f8492814f05f402185371da65464291885d050212ac2ad87b9016645948ff85b280232f9424f8011014e53ec76940a782fa0d34a71839902ce35042a44011893e12e40be85371da6148c430885905020a6418582f30ab62254427969d0aca12e400882f709320c02052c78d096d01ee0b6817d2b2a008a03bce7d000501b62dc8a57029d005e00b95ef00da01dc8ed9255093a088c2188043006a546203bc507002e57bc036837d0a3e01dc05984b9243612e4ac3807b05ee0a0414c8123069901de2838043002e57bc25580a500ee116a052c0172bde0df428f84ab2b8220c442b80432a3214542528cdd02fa151c292403582ee16b42ca81df092d005e00b806d0452495200bc017045201b404e849d096a025c01a804b0046570403b850309f2002422d407782fa546200bc0a7002e13ca01fc4ab2a31005e053813700ee12d400b816d2b2a008c059816d2b2a008c25a849d007e011423580ea808b05f40c08508807f05b4aca8023096a07340cd817d10f6116a00bc017012205a407484b5093a04dc022803f2992008a022c36b00ee4c4400b809102d203a41be84b50a3e127409b80a5045208c4036837f007e008c02284d9286a26b454a81c10e62049c07b868b0d32140496386ab064a0e7201fc0432b8220c439a80fd0a0613e401f845a814f04dc03b822906fa151c0de81c32b2a008c05388791c6e02cc062849d01d7010cae0945710621b4442b852d0dbe0cbc13881de818b2b5cb5f81648187564c29240b385ae0b3c0ef8336814f070caca80230a8e01dc92f81c7002e02941148231064a029c05985c92b260922059c493076e05f43b140a78a8e497c0e3823106ee) (ReplayFast.packedGroup 6 0x13c42a384ef003a0db4010802b121e1cc45898507006a11b454f862680cb10a422b4041871a020c09c8b4f169604545a64023800a182c27885470e62141c23684ef06da008401a8a9f01a2000c0de81b9075a177c03280cb008209f4041802280cb182c0534021800a00d400880d11cb212ec92d80ed019200840cf402b800a006400e846d09e2151c3058035153e00443cf808b00ca00ac345869d030618240cf83570c4d01960079265043e189a015c00f000a13c42a38533033e03fc0f185050c4d0076002860b006a0bc4047855500224f5c34786910d2614cc304819e8033001401a82f1011e155426c801927ae0e040744019806a11b400c801d0a8e4f843738064803b0014068800309b200ac00c807500f624cc236860b006a00443988747003a0c9c164928d00de022c2dc93f72876177c03b407b93ba40ba03bc71900f631a41e28c5c80df0014305873109b201d40688933006a00440018e59028e2ed4077866b00ed0076002807501a224cc01a800304c60ea472c809501b9006601584d900de0014008928d00fe034c92d846d0c1600d400c81b90332044c02a82c9064e0ea490f801c80330014008928d00fe496c236836f06da182c01a82f1011e034400c82c900ae0c9c0f686cf0736007639880a112810066007801900224a34178808f04aa0154193817b0a0e00741058b2115e62bf458283c526a501fe007801908da0e14305801105e21f24164801d00aa05ec0cc850715e62bf45828425078a113c44980e280df0014008802b251a034c1b7836d09b2131c262860b006a0bc4047855501a2000c0378547037a06e454f84e90e621c4404387c923ea0b2403f817b26de02140788568810f00141b784d90c1600d42aa801101a23c1c499814705fa03bc1cf8b0f027501be00280d324b600ac236836f06da136401a82f1011e155406884f3019e021cac1806f0975021e00284d90c1600d492d802b08da0db4178808f0aaa03640378731010e022a06cc00511ee13ca067c00f000a182c01a82f1011e15540088829019e126c944859900661a7434486972636428407b80e50efa28ac3748aa4819f003c002882909e6182c01a82f1011e15543a2848f0a3600cc34586990d3a03942ba81db2632095437485bd00e33bec822402b800a003c236836f06da1364305803505e2023c2aa801101a2000c612811700ae01c406980eb01ca03640798033032e076c34e8689039600acabd80ce8057001426c860b0a8e06e427495b10e5a00aa079c00500e200442aa836d184a182c1b782f1011e045c06884d900ae03ac06c803501ca034c2368003025e03dc27d80f30a8e06e427481830057563c20d862700560372079c00506da182c1b7855505e2023c08b801101ee1a74097807124b600d427980cf1812126a075c00f0d321a5c07b88fa819f001423684d9006a034400180cf064e1f241d493e101e5033e00284d900e2496c00284f30c160dbc2aa82f1011e045c236836d006a034428384bb00de028404585bd0c4e105452d408b806a03aa038c0050c160dbc2aa82f1011e045c236836d09b200d400880d100ea01c471f832501fa033c1d589330a0e041404593e1082a19140754105800a13642a381c3153e13a4588815d049103f6002807509b203440018325019e073c27489330a0e2a740418b9880e3001403a860b06de1554178808f022e309426c80d104c615e4a3c807100c903ce3a385bd01bb01dc822407189b213a449986dc806b001491a82f1011e0b8c0f395f90aaa0834263803501ba166c34b80710dd903be821901b1ffa40e4149820081d7001400880d10006400c81f8b87209503a600282f1011e155400880d100060e0c6d68901170e377206ec00505be196a011c023153503260028c090aa60316877819e818722e400240ada9be001204ac6e5012a336c3a98cd6812b1d3c3ac8cd8810f18f4328408584aa0d24354407f94da02140438a6a80f72e540438c8280ef40fc764904a80e3151c032404580e2011453f85bb156501c655b8a810b522ad2022c5a30b5e29f2020c3cb07c60fa41eb8c4680230014020801100e201142aa82f1011e54340d3854708e6035c032806f896243c4999404180820012008c0050022010616f81a701ad008600280752356126a008c005002201143a3804100de01dc03d800500e2034403f84c5000a54340d393ef004205940a581c103860eac2de407f800a003c0388041008a13bc27881c72a1a069c0e1802101ae05940b185b100fe47d44708685077a01b203fc0050aaa0c9c03f840111aa16e41d593d680ef001404a807706de0104022874700de11b409e83630a0e029e3988626812b0014008804100f703440018095014e12cc05980ad00f502ce9b98004815b00140688003115220e426e80ac815f001406889dd000502b69cf800d2041029e00280d100060104008809524425afc9f781a72b4a141c8a5807b094e14546564095800a47c4a7e89dd09c620ac8f3884f0966581203dc00d207d01de002804500de01c42aa80d100060e0c69d807713ba3c4203bc00500e2155402080450e8e01bc1c186d30d261a14709950d034e1cb428280210b72551423381c522f501c60028071035e034a037c2f1011d0046002807700be034c2aa88b90b3a01143a3820d000a034c03280d70042)))) (q (q (ReplayFast.packedGroup 6 0x4140df81312c12019407a86cf0e6216e2040c06d026101960a8806480170014028813f000a044c1b58119093a014409080ad028e008c0a680810186066c047851b02a61a2c1ec80550dde3bec005409580aa00a410a834b016d00160028b13012902862dc8130800b00144ee8058812b034404a400581a2001404ac9dd0141001601e84ad13ba0254002951902ee03ba069c4bf248603a2068c4ad28d620ac0a7950f01f205440b9817f01de018c26e80d3290a03420a7d46b01661f140be80f301e2002402c40e5827a0592063c127029e0d2407e40a388364fdc2f7400b8016031a009c00b00250016002800b014502e607280048103002c0408004801f003c05c40c1801603040024165801609440024163833e001208bc117000903d607a800482bf1d6c00240ed81da00120aec00b06f5006e005801a82b3240400241578016234a0aac00b11bd054e005887d000905460058458829f003c407414d80165984002414b800a002c1094031801600c2017c00b005d051e0059328828b002c3914141801e08b209fd50d000904f611380048277003c7d44135801620fa098c00b096d04be5878004825b1e4c0024129a7d20012093d35700090496986800482474eec002412189fe001208fc36300090476ac780048233002cb318004822b34ec0024113801639ac0024111a7ae0012087ca4300090436992800482135814002410782ae0012082d5d30009040e007822081ff0b8c00240d581aa001207ec887000903ce0058dbe81e3002c6dd40ef801644b2075c00b21d503a600591be81c7002c8e040df801644ba06ec00b1d5503660058dc081af002c17340d3801644c2068c00b223d033e0059110818b002c23a40bf801e07ca05bc00b058d02d600582c08163002c16140af80160b12055c00b2311029e00590d68143002c873409580163b5a046c00b04d5022e005826880d301a40024087801609b2042c00b22cd01fe00590c880f7002c8b4407781a6001203ad25b000901ce0d5800480e306b4002406f8016405202cc00b2049015e005902680a301d40024039a09640fc1f29020805300140058028806f02fc09840358016324413b91be8067001400780de8057001400582152876170a014c45f265e0942011c005001607c2010c00500e6089492d401d801e001430c80ab01ad0066002800b15164bc40ec4011800a1814062400d951617fc20686328017003c0028011001a135c00e80b9003200840be80f92432127491e80d1000600dc0588139001606640dc81c5056a034c71f8059046e022401c87950676040a005c005004203440018139003a0bc4047801902fa03e40069219093a155491e803700464e2400580290f2e022411b802b10c61e9c9c18281064e11b40e393d70ebe29ba015c02114760062014c021003205f4a8f4023804200640be95288043003490c802900420ad471f85e30c6a1c4c002800d243212740688003003200dcadd4021800a00a401180d10006006401b80b1002200ac3e48281004205ec05a87a1105e001406894fd00050086002846d0f920a041b782f1011e008400e8555145600d40e4819b000a0064058801101a2000c0198bef0d5d00d63e4828102da00ce0069219093a45b400c402b801e0014014800d09ae21dc97a87070022007405c802305e2023c2aa923d00324f5c36b86850d1e1a4c3698af90e5e0d54299821b005600d408d81b9038a00ca01ac00f000a004400684d7003a02e497a923d038e06f4019c94101ae18ac8af402b9ca238b437c8e3a80530014178808f00460084028800c804300140078555001a135c008802925ea007490c923d10ee006405880d100ea1e7c60195d329be22e4076836d08da00840de821b09361804301874527aa146c019868b00ae15ec37488b502361cbca11806d1df647bc06584bf234e0e948a64023800a0bc4047800d0562008c8ae8c028047001400686f700a10036011800d0031008e011800505e2023c0688003003200dc0088e751cee39c425681df003a54648a1855502fa1ecc60181172181008e00c8177000a008c0688003003200dca8c4023800a03442568002803300d4002802b2442127400880191626008c487804101a2000cae188972a310106432817f020d00ae01580050032034400180111ffe53f44188735155a3fb49238dd51ba2155400e93d7022e02dc29b402b800a0344001802b00820bc404784d70f3e486424e8555002200749eb87c9056a02bc3578065807a5462020c00513ba2402015c0052432034425d8005243248f42aa801105e201d469d88b929be13fc010808f093604cc3a293d51dd256c4236868b1036574c374802b05620232015c00f000a48f400881bd10361a74345855505e2023c27f8ee908da135c06880290af600cc02b88b50236455c587806d00e1008e8b580048043135c06440198032007644d80048033003c002860b006a0bc40478011003213c4277801d06da0dbc23680b9004247d401583251626570c48780c900ca008c02081c3148501961cf835a8083003c002801909e2151c30584ef003a0db4010802b121e01bc065801116261cc401a846d05e2023c1b791f5064a032405c8385153e03440018023075a038c2ef87ad0f621fec412804100ca2a5c041813917222e4c5cb8643221901be002860b0032) (q (ReplayFast.packedGroup 6 0x51c03e80e909de4bd423283a90bba007420d8d070cae1c4c2f893a90fda1fbc3eb924703d2245429e80fb000243f2024cba50272145487e403f809215e45d484d925ea007401f933517562ec40df87571719017603c8507000a0ae402e8065018601246488a7b037a4cd202ec079057200f400281950166043c0cd806f047212b4a7e88350f36022402e90fd0816450a037d0d108164462017c013050213649069279017a012c002802f032a55b2017c01305024834025800509b202f40178285032a2192017c01305024834025800509b202f493c915b032a0c0a009c02f0086051403782a1052a021406780ab0aba12ac2408831248e004c15082951476029a009c02f00de0a8414a814500260214140803301ba023c07a408585420012037c02f00260514140806f00b600ce03480e7019e013c0b281210046035c051837f044a08ac01983d9236a04fc07b406f805e00c404280430026051409680f500de05f4a8c849d095a013c071800280631b246a281df006101be4a880ea805f004c0a2828100de02146ea8087012a04b407a834508ca00bc02387c52b7605b42104095a03a02a46e98dcf208e17f40ad8001105640eca7e804f0295021e25684ab019e4102037c14500de02a414485f7011e001406c80f101e601a4067813f00ae019c000809502a101be037807b851201ec017808713ba01ac80c815700a204fa043c14500d2033c03b901b033612ac3e1813f02ad01ee1448db31b6e36e46da807b010e031c016901b0216406203dc013028a00f425680ef08fe20c4923834b00aa1d0c4ee85352032186c08e800b0966160403d901a81df064c00940e9873607fc03e4095810e00b402c402980aa025401481f90055035e1b5836901ad033e02780cf018e0112073c06900e9028e0a380288117505c208840507f6028a043c069009a01dc03a8045074e000a03ec07d0115012603e8086800701240014045808a000a01ac0350005027604e800281c7052400140df84b6000a069c267000503461298002819f097c00140938126000a048c0910005031e25c80028183050c001404b8096000a026c04d0005013e027800280d301a400140b586de045a051c74b014501b63a5806c807300e400240a1893e040204fc12702a500de0068036813705e404f4099adaa226204bc29f00090216965808e80ff523c002407b801a21fa032c12b01810186a2f800480b70384002404980d20262022c069013500d60348096806304547854027822a39a200dc1151d250066a4e828f0ac6075496780490bee510417c800500060b34086400d847e0012005c0510935001600280510242030c01e800b09ae350440d84f1095a03443e8803080170014028813f001a002c00c80c1095a038c06980e90036037a00cc00b0b42009c0328018804f16840028051027e00340058035047a1edc03d80cf003759644154019801616842bc807d010e12bc00280c300e6014409f800d015a00f45cd848110661e2c00c801b0db617342c0849b0a361a2c34c86e90dde53342a384710ef9006e5dd8bb70b423bec5dc80c929e61d642748697087a04c200cc4af0b42003403e800b010e15e45cd800500a204fc07680ad003204ec2748bb28033168426393c30e0213c477d876f04c9003600280ad059a002c0289631001a04a424e80c309361c2c09e801b00fa04cc28d80e7010e006477d401b897e03a4a4e80aa80330014028800d093601f4b1880c30266146c345925d00161c2c09e801901ce56cc0438045049a001402896310186003424d81330a361a2c92e80612b6604a424e800b007a04e4a8c94e900fd006600280512c6201f400d400d80fa002c00280512c62021c0618115011e016c01380af016a135c91e808529820064006841115aa04b40de83ac810b016c0058005004e02bc91e80510b2658c409080c30af618c435a803081031de4050403189ae206c0df8080804f0014056865309b204ec00580512c62009c09f8438804f136401394c10e26031c24e803d2b75009e00280512c62002c03e80270037006c018402780160014589805b01620144b188579015a194c26c813b0caa0484061933509b2014409f8547020a06fc00782070262009cb728cf080b70014056865300a258c400580c300b6021426c9335037202f202dc4d700b618da042c00500fa002c0289631010e030c2bc8145010a5b545b68083150e06f460940858af201f404380e9010a00d458b40c780fa002c00280512c62021c90c92210af202bc0a284ad17ea2da400d803480cb5b54018c0310109002e005923d0016135c00284ef093a030c0288121022a031c06a813d027e04140de806522760b2a063c0050296015406340d1a6222b541b58112818f002c26b84ef093a0192005c00500a2002cb1880c08017002c06a800500a2048405680c3011e031c263865309de13c424d849d1dd204cc3a293d500ca01540dc91de80cb0014028813f020a582403240c781a212b426c800500160354061805102420454047812d027e01cc032805501ea031c5158135251a02dc00980ef01f211841e6931b16be4d1c932928a81f304d400580d5000a014409081150e62055413a8b6b01062a22077c4e90a8e041439882fc81a3001400580c3015a0454028808f09de04ec278849d0e16126c32a92f5027e) (ReplayFast.packedGroup 6 0x572003c0330c16007c000802300d201dc03980e7059a0484067804f002e005400c80c1000600d424e802102223af40038dcc803300cc305801f0002008c034807700e604fc0908017002a006401081111b5a36a4a308158803300cc305801f0002008c07382cd00d204fc067804f008a12740168019000e1edc6db8db300124062019c60b003e0004011806900ee066c09f80cf009e005c07380430542009c2838029008a1274016847f22da20ac125884f164500a603b8073027e04843058015004233ac08886850d221a4c369857501ee02fc6008bfd048630142ae81370a42390c0b78e6e804f010c034813f024200540608003006a1274010847f22da04440bb86c9004e34dc004401f8052007c011801b803e182c0348077027e066c00d8039097e1edc4158831109e491c59192c1006500e603480770336039c166813f018e000cb4f82492582218442c8895109e058459186eb0256092a00dc06900ee005403380a1097e006c06380030a0e00dc04e81bd12b500de06980d101f900a63058001290e20c492385371056213c01485630fea182c011806900ee361c019c02b04960924016969e80570054034804d0182000c0908035018e00b4010808d016a1aba014c0b3027e01a4011c0e10015000e02680c10005003602d800b800a00ac019863f001600a480d800d10361c14822400da03617f431f803d005e4104331802326a9002e0058033007a12bc006802f234a40ec370901c801b00cc33384af0c7e002c40d8039001a1b7c01b400d8e0a4062005c00b0066157c0058051027e00cc015800d00f64dd2006c5f31ffa597ca7e400b89ae00ac2778051027e048405680c3006618fc06480ed0016058cad981470be253f441588db001a2524a294033805600cc02880c3027e066c01f9043200212bc3e18fef00a20484056901f0662027c02a9010807f014409f81210186045401e84ad007e135c40d85ff027a48f456a81bf2b76546438986330cba01b421c82bb0b6d00fea7e882b242212b40cd803d002a5464add8713008200fc7ff840b02f23fb407a8864807f53f44189247095a005409692c100c200fc81083a3075606f43c04041802a063407a85c4806700ac4ee8032807f0054096836d01aa182c80d8097202e03d43f5811f1fc6591c7fa4033a9fa11544189219248e40ecb4f82d2805700f400a89dd02b212b4a7e95bb10621c4c9238033007e40f407f80d5025a00ac1b6903b05a6151c366403f9a8204ac25990472d3e1c5c825403393ba53f4415884f09c6381480c84b3021100ae26b881b027a48641df95bb0baa460a00ac01502da35ac03480770206499c04781b9036e13cc139809317560c4c5c6401f8c16000200ad2670d3e1a6c34683730d420ccc00f8b1302464e8c08d8533002a015402680e500ee016c2be81bd1ba236bc2b18ce8803f0d9c1ba801f085a01a408180770122548200fd2670d1a0d9c00f86ef13325a7c2a3881b2992031c0e8805b08d61dc46e18da72046374200fd2670d420dd400f81250056551434d86a1024a14cc34683350666151c0df96c108361cb426b862d02c500ae061810f00ee01a402d8da71b560674b23401f86e20d9c0198547003e03140e4401f8d361a341b8805f0a8e06fc01586ed0e5e05ec2dc84d91cfe007c7274033a4ce1a841ba954480571a6c3468371066a0ccc2a381bf0dda1cbc0c54029893a04640f240238052001430580010aba016c821901b0152138c775802326a500a630580012daa156c03480e7009e0484051800f016d008e305800f2da900667f596471ff9003e0118001005e003c00c806901ce013c0198017020604fc03b812102ca051c1bf81d7006a050406081bb036a06f407b868b0d320f6437780b90056104404580810ef609243b14019800a03842e7807f0f12410a007c0cf000a038400085cf019e00f401784ad000a019401f866326aa156c011801903f6151cb4f846b0e261df43c080b90bca1b9c9328029085a003a01fc9dd20790066a7e8831248e033200bc04f01c60122007c005002e020c5d54001801e000401f80190096136493a80b30081006626c8018808353f441892472582010403592f521c5010697a9128807f136457382b900ba05b4a6496cd2cb9006605d89ad0161000600785f709b200bc000806509de00ec24e807f003212fc57381052669000600785f7015200bc01f84dd109a21143f9883b048e127c1278000807f003c0178041007d014e0a381b50069010615c84d915ce17dc93a850701664bd400e87310082033c277803d266a127423f81c5106620ac31387f12422451c04d80ca80831364573816d00a649d4020805d00fe1f1487d405d89b22b9c034824500ed010624e84ad09da070c001403f801e136493a80b309de127400c9115003e4332007c00f007e01e486f89ad032a02cc025810f224a066c205403f808200fc0b6800f09b249d405290de8083003c26c803b233a02cc93a912528c2437a01fc4d9017a5824058400f801e136493a80b3007e219401780412182041cb2d4041801e136493a80b30082029401f404981be00d201fc06900ee012c122952a801f003c02589ac801f01e415c803d000a02a426c802f0a0e01744d681950166043c00a80bd033601c403a806f001e0b3411c81d5007e01940af80490042))) (q (ReplayFast.packedGroup 4 0x1a409f84d7004a00ec03b801d000e003c255804d018200d401080e50012010ca8c816d102210dc3478687025e26ba004c0c1009a00d49348069027e01dc0cd80050dbe002402c903d0ce24daa004c06900ee066c59180db094900162558005209640fc59193c10915001643d882d228d000e0018b130019000e00684ad007a000440d80b300c60e2c256803d0006431438d95ba800753f441892470a1900060008005002a00440058dd31b9e3754034812100ee04fc0cd8fff2c963fb402680c1000600d4063802d0042410481d81110012005c97b900e8023001400a801100b601a403b80310026033c06380370006027428381bd005e02bc5ff401380d204fc002802f003202647698017009e004a00cc04308f1004602184851062491c008801900b600140348077027e066c43d8537147600ac8604019800a00440178e2700b601a400b804f027e004e01390c0802305dc0179482801f01a403b812101ce012c029952a800f135c2ff80111a8d00163058007000a01a409f800f00361da4a4381351062491c9608537026205b42a3846b03a203040008150801f182c0008013001e001c00280cf009e005c305800100d204fc07380270a0e0544014916d093a0112007c007000a033c00b860b000201a409f801501b2015c0968067001e) (q (ReplayFast.packedGroup 2 0x740018069004a01dc09f803b0336057c003800f000a0024005805720722234822400b90f645048f194b928e207f2004d1e110f6410a002c4ab0002000c034813f004a135c40d801d0076001c007807703360014004800d0016546402380a11fd1003625580432a32002e37581eb04950026000881b0006) (ReplayFast.packedGroup 0 0x84d71036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41817 : (runProg 6 (evenMask 217) (s41817,get4 s41817 0) p41817).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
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
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 49] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5882 := (m.poolC false [6] [24, 58] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [24, 58] 0 1 (by decide))
  have Z5902 := (m.poolC false [20] [24, 58] 0 1 (by decide))
  have Z5906 := (m.poolC false [23] [24, 58] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5938 := (m.poolC false [51] [24, 58] 0 1 (by decide))
  have Z5942 := (m.poolC false [53] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5950 := (m.poolC false [63] [24, 58] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [58] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [58] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 20] [24] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 20] [58] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6103 := (m.poolC false [6, 9] [58] 0 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6107 := (m.poolC false [6, 12] [58] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [58] 0 0 (by decide))
  have Z6117 := (m.poolC false [6, 20] [24] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [58] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [58] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 51] [58] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6165 := (m.poolC false [6, 63] [24] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6181 := (m.poolC false [9, 20] [24] 0 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [58] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6244 := (m.poolC false [12, 20] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 53] [24] 0 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6283 := (m.poolC false [12, 53] [58] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 20] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6408 := (m.poolC false [20, 29] [58] 0 1 (by decide))
  have Z6413 := (m.poolC false [20, 34] [24] 0 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6433 := (m.poolC false [20, 51] [24] 0 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 54] [58] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 54] [58] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h34 h44 h46 h47 h80 h85 h98 h103 h104 h108 h111 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u16 := (R u80 Z777 80)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u38 := (R u46 (R u37 (R u34 Z1910 34) 37) 46)
  have u40 := (R u104 Z2011 104)
  have u42 := (R u46 (R u44 (R u34 Z2128 34) 44) 46)
  have u45 := (R u47 (R u46 (R u37 Z2278 37) 46) 47)
  have u110 := (R u46 Z2329 46)
  have u48 := (R u47 (R u46 (R u44 Z2436 44) 46) 47)
  have u57 := Z2912
  have u121 := Z2913
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s41817 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3572,Z6930,(R u1 Z3 1)⟩,⟨Z921,(R Z4592 u42 42),Z921,Z921⟩,⟨Z1535,(R Z5475 u42 42),Z1535,Z1535⟩,⟨(R u101 Z2732 101),Z6125,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u8 Z148 8),Z3810,Z7094,(R u8 Z148 8)⟩,⟨Z1095,(R Z4948 u120 120),Z1095,Z1095⟩,⟨(R (R u34 (R Z1735 u33 33) 34) u38 38),Z5714,(R (R u34 (R Z1735 u33 33) 34) u38 38),(R (R u34 (R Z1735 u33 33) 34) u38 38)⟩,⟨(R u57 Z2925 57),(R Z6349 u85 85),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R Z483 u42 42),Z4166,Z7264,(R Z483 u42 42)⟩,⟨Z1212,Z5133,Z1212,Z1212⟩,⟨(R u121 Z2109 121),(R Z5814 u42 42),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z3136 121),Z6585,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u46 Z691 46),Z4372,Z7565,(R u46 Z691 46)⟩,⟨(R u91 Z1392 91),(R Z5348 u120 120),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2594,Z5996,Z2594,Z2594⟩,⟨(R Z3316 u120 120),(R Z6793 u85 85),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3616,(R Z6970 u85 85),(R u65 Z25 65)⟩,⟨(R u27 Z954 27),Z4626,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1552,Z5500,Z1552,Z1552⟩,⟨(R Z2776 u38 38),Z6165,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z194,Z3835,Z7125,Z194⟩,⟨Z1111,Z5020,Z1111,Z1111⟩,⟨(R u34 Z1821 34),(R Z5747 u120 120),(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R u121 Z2944 121),Z6394,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z511,Z4224,(R Z7321 u85 85),Z511⟩,⟨(R (R Z1250 u72 72) u120 120),(R Z5159 u42 42),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R u44 Z2231 44),Z5854,(R u44 Z2231 44),(R u44 Z2231 44)⟩,⟨Z3180,Z6700,Z3180,Z3180⟩⟩,⟨⟨(R u47 Z744 47),Z4420,(R Z7604 u85 85),(R u47 Z744 47)⟩,⟨(R u91 Z1425 91),Z5379,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2647,Z6030,Z2647,Z2647⟩,⟨Z3375,Z6820,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3651,Z7031,(R u1 Z41 1)⟩,⟨Z1011,Z4688,Z1011,Z1011⟩,⟨(R u91 Z1591 91),(R Z5558 u42 42),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2808,Z6218,Z2808,Z2808⟩⟩,⟨⟨Z300,Z3880,Z7185,Z300⟩,⟨(R Z1142 u85 85),Z5077,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R (R (R u37 (R Z1888 u33 33) 37) u38 38) u45 45),Z5774,(R (R (R u37 (R Z1888 u33 33) 37) u38 38) u45 45),(R (R (R u37 (R Z1888 u33 33) 37) u38 38) u45 45)⟩,⟨(R u121 Z2980 121),(R Z6440 u85 85),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u80 Z596 80),Z4268,Z7366,(R u80 Z596 80)⟩,⟨Z1330,(R Z5187 u120 120),Z1330,Z1330⟩,⟨(R (R u47 (R Z2403 u45 45) 47) u48 48),Z5918,(R (R u47 (R Z2403 u45 45) 47) u48 48),(R (R u47 (R Z2403 u45 45) 47) u48 48)⟩,⟨(R Z3258 u111 111),Z6729,(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R u80 Z815 80),Z4472,Z7683,(R u80 Z815 80)⟩,⟨(R Z1499 u85 85),(R Z5412 u120 120),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2663,Z6056,Z2663,Z2663⟩,⟨Z3437,Z6880,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3747,Z7054,(R u1 Z100 1)⟩,⟨Z1032,Z4724,Z1032,Z1032⟩,⟨(R u80 Z1642 80),(R Z5648 u120 120),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2861,Z6250,Z2861,Z2861⟩⟩,⟨⟨(R u8 Z365 8),Z4114,(R Z7225 u85 85),(R u8 Z365 8)⟩,⟨Z1193,Z5104,Z1193,Z1193⟩,⟨(R u37 Z1971 37),(R (R Z5792 u42 42) u120 120),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u44 Z3072 44),Z6484,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨Z651,Z4316,Z7501,Z651⟩,⟨(R u27 Z1364 27),(R (R Z5278 u42 42) u48 48),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u34 Z2557 34),Z5965,(R u34 Z2557 34),(R u34 Z2557 34)⟩,⟨(R Z3290 u48 48),Z6752,(R Z3290 u48 48),(R Z3290 u48 48)⟩⟩,⟨⟨Z894,Z4536,Z7792,Z894⟩,⟨Z1515,Z5451,Z1515,Z1515⟩,⟨Z2688,Z6100,Z2688,Z2688⟩,⟨Z3509,Z6903,Z3509,Z3509⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3589,Z6948,(R u1 Z8 1)⟩,⟨Z927,(R Z4600 u42 42),Z927,Z927⟩,⟨Z1539,(R Z5480 u42 42),Z1539,Z1539⟩,⟨(R Z2748 u85 85),Z6134,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z165,Z3817,(R Z7103 u85 85),Z165⟩,⟨Z1099,Z4964,Z1099,Z1099⟩,⟨(R Z1786 u33 33),(R Z5719 u42 42),(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨(R u121 Z2932 121),Z6354,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z489,Z4180,Z7290,Z489⟩,⟨Z1216,Z5142,Z1216,Z1216⟩,⟨(R (R Z2166 u108 108) u110 110),(R Z5832 u120 120),(R (R Z2166 u108 108) u110 110),(R (R Z2166 u108 108) u110 110)⟩,⟨(R u121 Z3143 121),Z6590,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u80 Z700 80),(R Z4388 u42 42),(R Z7574 u85 85),(R u80 Z700 80)⟩,⟨(R u27 Z1396 27),(R Z5359 u120 120),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2621,Z6017,Z2621,Z2621⟩,⟨Z3325,Z6802,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3620,Z6979,(R u65 Z29 65)⟩,⟨(R u91 Z971 91),(R (R Z4660 u48 48) u120 120),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u27 Z1559 27),Z5506,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2784,Z6177,Z2784,Z2784⟩⟩,⟨⟨(R u37 (R u1 Z213 1) 37),Z3854,Z7142,(R u37 (R u1 Z213 1) 37)⟩,⟨Z1115,(R Z5024 u42 42),Z1115,Z1115⟩,⟨Z1828,Z5751,Z1828,Z1828⟩,⟨(R u57 Z2948 57),(R Z6402 u85 85),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u91 Z544 91),(R Z4240 u120 120),(R Z7331 u85 85),(R u91 Z544 91)⟩,⟨Z1254,(R Z5163 u42 42),Z1254,Z1254⟩,⟨(R (R u44 (R Z2244 u42 42) 44) u48 48),(R Z5863 u120 120),(R (R u44 (R Z2244 u42 42) 44) u48 48),(R (R u44 (R Z2244 u42 42) 44) u48 48)⟩,⟨Z3199,Z6710,Z3199,Z3199⟩⟩,⟨⟨(R u80 Z753 80),Z4432,(R Z7630 u85 85),(R u80 Z753 80)⟩,⟨(R u91 Z1429 91),(R Z5384 u42 42),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2651,Z6036,Z2651,Z2651⟩,⟨Z3382,Z6828,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3666,Z7035,(R u34 (R u1 Z45 1) 34)⟩,⟨Z1016,(R Z4696 u120 120),Z1016,Z1016⟩,⟨(R u91 Z1598 91),Z5588,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2817,Z6224,Z2817,Z2817⟩⟩,⟨⟨(R u8 Z309 8),Z3891,Z7203,(R u8 Z309 8)⟩,⟨(R Z1146 u85 85),Z5082,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u101 Z1893 101),Z5778,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2999,(R Z6446 u85 85),Z2999,Z2999⟩⟩,⟨⟨(R u80 Z608 80),(R Z4277 u42 42),Z7392,(R u80 Z608 80)⟩,⟨Z1347,Z5192,Z1347,Z1347⟩,⟨(R u57 Z2490 57),Z5950,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨(R Z3263 u111 111),Z6734,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R u80 (R Z824 u72 72) 80),Z4496,Z7687,(R u80 (R Z824 u72 72) 80)⟩,⟨Z1503,Z5423,Z1503,Z1503⟩,⟨Z2667,Z6068,Z2667,Z2667⟩,⟨Z3446,Z6884,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3753,Z7059,(R u65 Z115 65)⟩,⟨Z1036,Z4732,Z1036,Z1036⟩,⟨Z1647,Z5670,Z1647,Z1647⟩,⟨Z2868,Z6260,Z2868,Z2868⟩⟩,⟨⟨Z406,Z4126,Z7234,Z406⟩,⟨(R Z1197 u85 85),(R Z5111 u120 120),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u104 Z2048 104),(R (R Z5796 u42 42) u48 48),(R u104 Z2048 104),(R u104 Z2048 104)⟩,⟨(R Z3099 u108 108),Z6497,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z669,(R Z4336 u42 42),Z7510,Z669⟩,⟨(R u91 Z1379 91),Z5317,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2571,Z5975,Z2571,Z2571⟩,⟨Z3296,Z6761,Z3296,Z3296⟩⟩,⟨⟨Z904,Z4544,Z7796,Z904⟩,⟨Z1519,Z5458,Z1519,Z1519⟩,⟨(R Z2695 u120 120),Z6105,(R Z2695 u120 120),(R Z2695 u120 120)⟩,⟨Z3517,Z6908,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3598,Z6957,(R u1 Z15 1)⟩,⟨Z931,(R Z4610 u42 42),Z931,Z931⟩,⟨Z1544,Z5487,Z1544,Z1544⟩,⟨Z2758,Z6155,Z2758,Z2758⟩⟩,⟨⟨Z182,Z3822,Z7107,Z182⟩,⟨Z1103,Z4989,Z1103,Z1103⟩,⟨Z1801,(R Z5724 u42 42),Z1801,Z1801⟩,⟨(R u121 Z2936 121),Z6366,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z501,Z4194,Z7308,Z501⟩,⟨(R u8 Z1220 8),(R Z5148 u42 42),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2170,(R (R Z5843 u48 48) u120 120),Z2170,Z2170⟩,⟨Z3155,Z6600,Z3155,Z3155⟩⟩,⟨⟨(R u80 Z708 80),Z4402,(R Z7579 u85 85),(R u80 Z708 80)⟩,⟨(R u27 Z1400 27),Z5368,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2630,Z6021,Z2630,Z2630⟩,⟨Z3339,(R Z6806 u85 85),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3637,Z6988,(R u65 Z33 65)⟩,⟨(R u91 Z980 91),(R Z4672 u48 48),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u27 Z1566 27),(R Z5517 u120 120),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2797,(R Z6184 u85 85),Z2797,Z2797⟩⟩,⟨⟨Z247,Z3861,Z7168,Z247⟩,⟨Z1134,(R Z5032 u120 120),Z1134,Z1134⟩,⟨(R u44 Z1838 44),(R Z5755 u42 42),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u57 Z2955 57),(R Z6408 u85 85),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u91 Z555 91),Z4248,Z7340,(R u91 Z555 91)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5177 u48 48),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u101 Z2322 101),Z5872,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R Z3208 u110 110),Z6715,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨Z764,Z4448,Z7640,Z764⟩,⟨Z1455,(R Z5389 u42 42),Z1455,Z1455⟩,⟨Z2655,Z6048,Z2655,Z2655⟩,⟨Z3397,Z6837,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3699,(R Z7040 u85 85),(R u65 Z66 65)⟩,⟨Z1022,Z4708,Z1022,Z1022⟩,⟨Z1628,Z5595,Z1628,Z1628⟩,⟨Z2831,Z6232,Z2831,Z2831⟩⟩,⟨⟨(R Z347 u72 72),Z4064,Z7212,(R Z347 u72 72)⟩,⟨Z1152,Z5086,Z1152,Z1152⟩,⟨(R u101 Z1902 101),(R Z5783 u120 120),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6452,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z630,Z4294,Z7397,Z630⟩,⟨Z1353,Z5211,Z1353,Z1353⟩,⟨(R u121 Z2523 121),Z5956,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3268,Z6739,Z3268,Z3268⟩⟩,⟨⟨(R u80 (R Z829 u72 72) 80),Z4504,Z7704,(R u80 (R Z829 u72 72) 80)⟩,⟨Z1507,(R Z5434 u42 42),Z1507,Z1507⟩,⟨Z2673,Z6090,Z2673,Z2673⟩,⟨Z3460,Z6889,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3763,Z7067,(R u65 Z125 65)⟩,⟨Z1040,Z4913,Z1040,Z1040⟩,⟨(R u80 Z1651 80),Z5695,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2877,Z6281,Z2877,Z2877⟩⟩,⟨⟨(R u65 Z441 65),Z4142,Z7239,(R u65 Z441 65)⟩,⟨Z1201,Z5117,Z1201,Z1201⟩,⟨(R (R u104 (R (R Z2061 u72 72) u103 103) 104) u120 120),(R (R Z5803 u42 42) u120 120),(R (R u104 (R (R Z2061 u72 72) u103 103) 104) u120 120),(R (R u104 (R (R Z2061 u72 72) u103 103) 104) u120 120)⟩,⟨(R Z3103 u108 108),Z6522,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z677,(R Z4354 u120 120),Z7521,Z677⟩,⟨(R u91 Z1383 91),(R Z5323 u120 120),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2582,Z5981,Z2582,Z2582⟩,⟨Z3303,(R Z6766 u85 85),Z3303,Z3303⟩⟩,⟨⟨Z909,Z4552,Z7852,Z909⟩,⟨Z1525,(R Z5464 u42 42),Z1525,Z1525⟩,⟨Z2700,Z6115,Z2700,Z2700⟩,⟨Z3524,Z6916,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3604,(R Z6962 u85 85),(R u65 Z21 65)⟩,⟨Z935,(R Z4618 u42 42),Z935,Z935⟩,⟨Z1548,Z5494,Z1548,Z1548⟩,⟨Z2766,Z6159,Z2766,Z2766⟩⟩,⟨⟨(R Z189 u72 72),Z3828,Z7116,(R Z189 u72 72)⟩,⟨Z1107,(R Z5008 u120 120),Z1107,Z1107⟩,⟨Z1815,(R Z5736 u48 48),Z1815,Z1815⟩,⟨(R u121 Z2940 121),Z6389,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z507,Z4206,Z7317,Z507⟩,⟨Z1232,Z5154,Z1232,Z1232⟩,⟨(R (R Z2217 u108 108) u111 111),(R Z5850 u48 48),(R (R Z2217 u108 108) u111 111),(R (R Z2217 u108 108) u111 111)⟩,⟨Z3173,Z6693,Z3173,Z3173⟩⟩,⟨⟨(R Z722 u110 110),Z4410,(R Z7587 u85 85),(R Z722 u110 110)⟩,⟨(R u91 Z1421 91),(R Z5373 u42 42),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2642,Z6025,Z2642,Z2642⟩,⟨Z3357,(R Z6815 u85 85),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3644,Z7005,(R u1 Z37 1)⟩,⟨Z1001,(R Z4680 u120 120),Z1001,Z1001⟩,⟨(R u91 Z1584 91),(R Z5547 u120 120),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2803 u120 120),Z6190,(R Z2803 u120 120),(R Z2803 u120 120)⟩⟩,⟨⟨(R Z295 u72 72),Z3868,(R Z7175 u85 85),(R Z295 u72 72)⟩,⟨Z1138,(R Z5051 u120 120),Z1138,Z1138⟩,⟨(R u104 Z1863 104),(R Z5760 u42 42),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u121 Z2976 121),(R Z6433 u85 85),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u44 Z580 44),Z4256,Z7349,(R u44 Z580 44)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5183 u120 120),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R (R u46 (R (R Z2353 u38 38) u45 45) 46) u48 48),Z5898,(R (R u46 (R (R Z2353 u38 38) u45 45) 46) u48 48),(R (R u46 (R (R Z2353 u38 38) u45 45) 46) u48 48)⟩,⟨(R u47 Z3219 47),Z6720,(R u47 Z3219 47),(R u47 Z3219 47)⟩⟩,⟨⟨(R u80 Z807 80),Z4462,Z7657,(R u80 Z807 80)⟩,⟨(R Z1494 u85 85),Z5405,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2659,(R Z6052 u85 85),Z2659,Z2659⟩,⟨Z3415,Z6854,Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z88,Z3742,Z7049,Z88⟩,⟨Z1028,(R Z4716 u120 120),Z1028,Z1028⟩,⟨(R Z1632 u16 16),(R Z5604 u120 120),(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R (R Z2855 u103 103) u120 120),(R Z6241 u85 85),(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨(R Z352 u103 103),(R Z4096 u48 48),(R Z7216 u85 85),(R Z352 u103 103)⟩,⟨Z1181,(R Z5093 u42 42),Z1181,Z1181⟩,⟨(R u104 (R u101 Z1935 101) 104),Z5787,(R u104 (R u101 Z1935 101) 104),(R u104 (R u101 Z1935 101) 104)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6477,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R Z643 u45 45),Z4302,(R Z7497 u85 85),(R Z643 u45 45)⟩,⟨Z1357,Z5221,Z1357,Z1357⟩,⟨Z2537,Z5960,Z2537,Z2537⟩,⟨Z3275,Z6747,Z3275,Z3275⟩⟩,⟨⟨(R u65 Z866 65),(R Z4520 u42 42),Z7730,(R u65 Z866 65)⟩,⟨Z1511,Z5442,Z1511,Z1511⟩,⟨Z2681,Z6094,Z2681,Z2681⟩,⟨Z3493,Z6898,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3784,Z7086,(R u65 Z130 65)⟩,⟨Z1065,Z4941,Z1065,Z1065⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5703 u120 120),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2885 u40 40),Z6285,(R Z2885 u40 40),(R Z2885 u40 40)⟩⟩,⟨⟨Z459,(R Z4154 u42 42),Z7247,Z459⟩,⟨Z1208,Z5127,Z1208,Z1208⟩,⟨(R u121 Z2096 121),(R (R Z5807 u42 42) u120 120),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z3112 57),Z6527,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u46 Z681 46),Z4362,Z7561,(R u46 Z681 46)⟩,⟨(R u91 Z1388 91),(R Z5333 u48 48),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2590 u98 98),Z5985,(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨(R Z3312 u120 120),Z6775,(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩,⟨⟨Z914,Z4572,Z914,Z914⟩,⟨Z1530,Z5470,Z1530,Z1530⟩,⟨(R u37 Z2712 37),Z6121,(R u37 Z2712 37),(R u37 Z2712 37)⟩,⟨Z3564,Z6921,Z3564,Z3564⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3574,Z6931,(R u1 Z4 1)⟩,⟨Z922,(R (R Z4594 u42 42) u48 48),Z922,Z922⟩,⟨Z1536,(R (R Z5477 u42 42) u120 120),Z1536,Z1536⟩,⟨(R u101 Z2734 101),Z6126,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u8 Z158 8),Z3813,(R Z7095 u85 85),(R u8 Z158 8)⟩,⟨Z1096,Z4953,Z1096,Z1096⟩,⟨(R (R u34 (R Z1736 u33 33) 34) u42 42),Z5715,(R (R u34 (R Z1736 u33 33) 34) u42 42),(R (R u34 (R Z1736 u33 33) 34) u42 42)⟩,⟨(R u57 Z2929 57),(R Z6350 u85 85),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z484 u42 42),(R Z4174 u120 120),Z7287,(R Z484 u42 42)⟩,⟨(R u8 Z1213 8),Z5136,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z2112,(R Z5815 u42 42),Z2112,Z2112⟩,⟨(R u121 Z3137 121),Z6586,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R Z692 u16 16),Z4376,Z7566,(R Z692 u16 16)⟩,⟨(R u91 Z1393 91),Z5350,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2600,Z6013,Z2600,Z2600⟩,⟨Z3317,Z6794,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3617,Z6971,(R u65 Z26 65)⟩,⟨(R u91 Z964 91),Z4640,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1553,(R Z5503 u120 120),Z1553,Z1553⟩,⟨(R Z2777 u38 38),Z6166,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3839,Z7126,(R u37 (R u1 Z201 1) 37)⟩,⟨Z1112,(R Z5021 u42 42),Z1112,Z1112⟩,⟨(R u34 Z1822 34),(R Z5748 u120 120),(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u121 Z2945 121),Z6398,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z512,Z4230,(R Z7328 u85 85),Z512⟩,⟨(R (R Z1251 u72 72) u120 120),(R Z5160 u42 42),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u44 Z2232 44),(R Z5857 u120 120),(R u44 Z2232 44),(R u44 Z2232 44)⟩,⟨Z3188,Z6701,Z3188,Z3188⟩⟩,⟨⟨(R Z745 u16 16),Z4422,(R Z7627 u85 85),(R Z745 u16 16)⟩,⟨(R u91 Z1426 91),Z5381,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2648,Z6031,Z2648,Z2648⟩,⟨Z3376,Z6825,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3661,Z7032,(R u34 (R u1 Z42 1) 34)⟩,⟨Z1012,Z4690,Z1012,Z1012⟩,⟨(R u91 Z1592 91),Z5574,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2811,Z6220,Z2811,Z2811⟩⟩,⟨⟨(R u8 Z305 8),Z3881,Z7186,(R u8 Z305 8)⟩,⟨(R Z1143 u85 85),Z5078,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u101 Z1890 101),(R Z5775 u120 120),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u121 Z2981 121),(R Z6441 u85 85),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u80 Z602 80),Z4270,Z7367,(R u80 Z602 80)⟩,⟨Z1331,(R Z5188 u120 120),Z1331,Z1331⟩,⟨(R (R u47 (R Z2404 u45 45) 47) u48 48),Z5938,(R (R u47 (R Z2404 u45 45) 47) u48 48),(R (R u47 (R Z2404 u45 45) 47) u48 48)⟩,⟨Z3259,Z6730,Z3259,Z3259⟩⟩,⟨⟨(R u80 Z816 80),(R Z4480 u42 42),Z7684,(R u80 Z816 80)⟩,⟨Z1500,(R Z5413 u120 120),Z1500,Z1500⟩,⟨Z2664,Z6058,Z2664,Z2664⟩,⟨Z3441,Z6881,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3749,(R Z7055 u85 85),(R u1 Z101 1)⟩,⟨Z1033,Z4726,Z1033,Z1033⟩,⟨Z1643,Z5657,Z1643,Z1643⟩,⟨Z2863,Z6252,Z2863,Z2863⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u40 40),Z4116,(R Z7226 u85 85),(R (R (R u8 Z377 8) u16 16) u40 40)⟩,⟨Z1194,(R Z5106 u42 42),Z1194,Z1194⟩,⟨(R u47 (R u37 Z1972 37) 47),(R Z5793 u42 42),(R u47 (R u37 Z1972 37) 47),(R u47 (R u37 Z1972 37) 47)⟩,⟨Z3074,Z6485,Z3074,Z3074⟩⟩,⟨⟨Z665,Z4320,Z7503,Z665⟩,⟨(R u27 Z1367 27),(R Z5283 u42 42),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u34 Z2560 34),Z5966,(R u34 Z2560 34),(R u34 Z2560 34)⟩,⟨Z3291,Z6753,Z3291,Z3291⟩⟩,⟨⟨Z896,(R Z4538 u120 120),Z7793,Z896⟩,⟨Z1516,Z5452,Z1516,Z1516⟩,⟨Z2689,Z6101,Z2689,Z2689⟩,⟨Z3510,(R Z6904 u85 85),Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3591,Z6950,(R u1 Z9 1)⟩,⟨Z928,(R Z4604 u42 42),Z928,Z928⟩,⟨Z1540,(R Z5481 u48 48),Z1540,Z1540⟩,⟨Z2753,Z6136,Z2753,Z2753⟩⟩,⟨⟨Z175,Z3818,(R Z7104 u85 85),Z175⟩,⟨Z1100,Z4965,Z1100,Z1100⟩,⟨(R Z1787 u33 33),(R (R Z5721 u42 42) u120 120),(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u121 Z2933 121),Z6357,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z497,Z4182,Z7291,Z497⟩,⟨(R u8 Z1217 8),(R Z5144 u120 120),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R (R Z2167 u98 98) u108 108),(R Z5834 u120 120),(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨(R u121 Z3144 121),Z6592,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z702,Z4392,(R Z7575 u85 85),Z702⟩,⟨(R u27 Z1397 27),Z5361,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2623,Z6018,Z2623,Z2623⟩,⟨Z3326,Z6803,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3632,Z6980,(R u65 Z30 65)⟩,⟨(R u91 Z973 91),(R Z4662 u48 48),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u27 Z1560 27),Z5507,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2786,Z6178,Z2786,Z2786⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3858,Z7143,(R u101 (R u65 Z227 65) 101)⟩,⟨Z1121,(R (R Z5025 u42 42) u120 120),Z1121,Z1121⟩,⟨(R u44 (R u34 Z1832 34) 44),Z5752,(R u44 (R u34 Z1832 34) 44),(R u44 (R u34 Z1832 34) 44)⟩,⟨(R u57 Z2950 57),(R Z6404 u85 85),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u91 Z548 91),Z4242,Z7332,(R u91 Z548 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5164 u42 42),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R (R u44 (R Z2245 u42 42) 44) u48 48),(R Z5869 u120 120),(R (R u44 (R Z2245 u42 42) 44) u48 48),(R (R u44 (R Z2245 u42 42) 44) u48 48)⟩,⟨Z3202,Z6712,Z3202,Z3202⟩⟩,⟨⟨(R u80 Z755 80),(R Z4436 u42 42),(R Z7632 u85 85),(R u80 Z755 80)⟩,⟨(R u91 Z1430 91),(R (R Z5386 u42 42) u120 120),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2652,Z6038,Z2652,Z2652⟩,⟨Z3384,Z6830,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3668,Z7036,(R u65 Z62 65)⟩,⟨Z1018,Z4698,Z1018,Z1018⟩,⟨Z1606,Z5592,Z1606,Z1606⟩,⟨Z2824,Z6225,Z2824,Z2824⟩⟩,⟨⟨(R u8 Z310 8),Z4050,Z7204,(R u8 Z310 8)⟩,⟨Z1147,Z5083,Z1147,Z1147⟩,⟨(R u101 Z1898 101),(R Z5779 u120 120),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z6448 u85 85),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z615 u108 108),(R Z4280 u42 42),Z7393,(R Z615 u108 108)⟩,⟨Z1350,Z5195,Z1350,Z1350⟩,⟨(R u57 Z2493 57),Z5953,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3264,(R Z6735 u85 85),Z3264,Z3264⟩⟩,⟨⟨(R u80 (R Z825 u72 72) 80),(R Z4498 u120 120),Z7701,(R u80 (R Z825 u72 72) 80)⟩,⟨Z1504,(R Z5424 u48 48),Z1504,Z1504⟩,⟨Z2670,Z6086,Z2670,Z2670⟩,⟨Z3447,Z6885,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3754,Z7064,(R u65 Z116 65)⟩,⟨Z1037,Z4905,Z1037,Z1037⟩,⟨(R u80 Z1648 80),Z5671,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨Z2870,Z6277,Z2870,Z2870⟩⟩,⟨⟨(R u1 Z411 1),Z4128,Z7235,(R u1 Z411 1)⟩,⟨(R Z1198 u85 85),Z5113,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R (R u104 (R Z2058 u103 103) 104) u120 120),(R (R (R Z5798 u42 42) u48 48) u120 120),(R (R u104 (R Z2058 u103 103) 104) u120 120),(R (R u104 (R Z2058 u103 103) 104) u120 120)⟩,⟨Z3100,Z6517,Z3100,Z3100⟩⟩,⟨⟨Z670,(R Z4344 u48 48),Z7511,Z670⟩,⟨(R u91 Z1380 91),(R Z5320 u48 48),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2574,(R Z5977 u85 85),Z2574,Z2574⟩,⟨Z3297,Z6762,Z3297,Z3297⟩⟩,⟨⟨Z906,Z4546,Z7849,Z906⟩,⟨Z1520,(R Z5460 u120 120),Z1520,Z1520⟩,⟨(R Z2696 u120 120),Z6107,(R Z2696 u120 120),(R Z2696 u120 120)⟩,⟨Z3519,Z6913,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3601,Z6958,(R (R u1 Z18 1) u33 33)⟩,⟨Z932,(R Z4612 u42 42),Z932,Z932⟩,⟨Z1545,(R Z5488 u48 48),Z1545,Z1545⟩,⟨Z2760,Z6156,Z2760,Z2760⟩⟩,⟨⟨Z183,Z3823,Z7109,Z183⟩,⟨Z1104,(R Z4993 u42 42),Z1104,Z1104⟩,⟨(R Z1812 u103 103),Z5731,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u121 Z2937 121),Z6368,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z502,Z4196,Z7309,Z502⟩,⟨(R u8 Z1221 8),Z5149,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u47 (R u44 Z2171 44) 47),(R (R Z5847 u48 48) u120 120),(R u47 (R u44 Z2171 44) 47),(R u47 (R u44 Z2171 44) 47)⟩,⟨Z3158,Z6689,Z3158,Z3158⟩⟩,⟨⟨(R u80 Z709 80),Z4404,(R Z7584 u85 85),(R u80 Z709 80)⟩,⟨(R u27 Z1401 27),(R Z5369 u120 120),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2632,Z6022,Z2632,Z2632⟩,⟨Z3341,(R Z6807 u85 85),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3639,Z6989,(R u65 Z34 65)⟩,⟨(R u91 Z982 91),Z4674,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u27 Z1571 27),(R Z5533 u42 42),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2800 u120 120),Z6185,(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨(R u8 Z261 8),Z3862,Z7169,(R u8 Z261 8)⟩,⟨Z1135,Z5042,Z1135,Z1135⟩,⟨(R u104 Z1850 104),(R (R Z5757 u42 42) u120 120),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u121 Z2973 121),(R Z6413 u85 85),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4250,Z7341,(R u91 Z557 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5179 u120 120),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R (R Z2325 u110 110) u111 111),Z5874,(R (R Z2325 u110 110) u111 111),(R (R Z2325 u110 110) u111 111)⟩,⟨(R Z3209 u110 110),Z6717,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R Z776 u111 111),Z4452,Z7641,(R Z776 u111 111)⟩,⟨Z1469,(R Z5397 u48 48),Z1469,Z1469⟩,⟨Z2656,(R Z6049 u85 85),Z2656,Z2656⟩,⟨Z3399,Z6838,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3726,Z7041,(R u65 Z67 65)⟩,⟨Z1025,(R Z4710 u120 120),Z1025,Z1025⟩,⟨(R Z1629 u16 16),Z5596,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2845,Z6237,Z2845,Z2845⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4068,Z7213,(R (R Z348 u72 72) u103 103)⟩,⟨Z1158,Z5089,Z1158,Z1158⟩,⟨(R u101 Z1903 101),(R Z5784 u120 120),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6457,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z639,Z4296,(R Z7489 u85 85),Z639⟩,⟨Z1354,(R Z5213 u42 42),Z1354,Z1354⟩,⟨(R u121 Z2525 121),Z5957,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3269,Z6744,Z3269,Z3269⟩⟩,⟨⟨Z830,Z4506,Z7727,Z830⟩,⟨Z1508,Z5437,Z1508,Z1508⟩,⟨Z2675,Z6091,Z2675,Z2675⟩,⟨Z3465,Z6890,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3776,(R Z7082 u85 85),(R u65 Z126 65)⟩,⟨Z1041,Z4924,Z1041,Z1041⟩,⟨(R u80 Z1652 80),(R Z5698 u120 120),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨Z2881,Z6282,Z2881,Z2881⟩⟩,⟨⟨(R u65 Z443 65),Z4146,Z7244,(R u65 Z443 65)⟩,⟨(R u8 Z1204 8),(R Z5118 u42 42),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R (R u104 (R (R Z2062 u72 72) u103 103) 104) u120 120),(R Z5804 u42 42),(R (R u104 (R (R Z2062 u72 72) u103 103) 104) u120 120),(R (R u104 (R (R Z2062 u72 72) u103 103) 104) u120 120)⟩,⟨Z3105,Z6524,Z3105,Z3105⟩⟩,⟨⟨(R u46 Z678 46),(R Z4356 u120 120),Z7535,(R u46 Z678 46)⟩,⟨(R u91 Z1384 91),Z5324,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2585,Z5982,Z2585,Z2585⟩,⟨Z3306,Z6767,Z3306,Z3306⟩⟩,⟨⟨Z910,(R Z4553 u42 42),Z910,Z910⟩,⟨Z1526,Z5465,Z1526,Z1526⟩,⟨(R u37 Z2703 37),(R Z6117 u85 85),(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3525,Z6918,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3613,(R Z6967 u85 85),(R u65 Z22 65)⟩,⟨Z936,(R Z4620 u42 42),Z936,Z936⟩,⟨Z1549,(R Z5495 u120 120),Z1549,Z1549⟩,⟨Z2768,Z6160,Z2768,Z2768⟩⟩,⟨⟨(R Z190 u72 72),Z3829,Z7117,(R Z190 u72 72)⟩,⟨Z1108,Z5010,Z1108,Z1108⟩,⟨(R Z1817 u103 103),(R Z5737 u48 48),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u121 Z2941 121),Z6390,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z508,Z4210,Z7318,Z508⟩,⟨Z1238,Z5155,Z1238,Z1238⟩,⟨(R (R Z2219 u108 108) u111 111),(R Z5851 u48 48),(R (R Z2219 u108 108) u111 111),(R (R Z2219 u108 108) u111 111)⟩,⟨(R u46 Z3174 46),Z6694,(R u46 Z3174 46),(R u46 Z3174 46)⟩⟩,⟨⟨Z724,Z4412,(R Z7601 u85 85),Z724⟩,⟨(R u91 Z1422 91),Z5376,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2644,Z6026,Z2644,Z2644⟩,⟨Z3359,(R Z6816 u85 85),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3645,Z7006,(R u1 Z38 1)⟩,⟨Z1002,Z4682,Z1002,Z1002⟩,⟨(R u91 Z1585 91),Z5550,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2804,Z6192,Z2804,Z2804⟩⟩,⟨⟨(R Z296 u72 72),Z3874,Z7176,(R Z296 u72 72)⟩,⟨Z1139,(R Z5066 u48 48),Z1139,Z1139⟩,⟨(R (R Z1868 u98 98) u108 108),(R Z5764 u120 120),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R u121 Z2977 121),(R Z6434 u85 85),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z586 u16 16),Z4260,Z7350,(R Z586 u16 16)⟩,⟨Z1307,Z5184,Z1307,Z1307⟩,⟨(R u46 (R (R (R Z2354 u38 38) u42 42) u45 45) 46),(R Z5902 u85 85),(R u46 (R (R (R Z2354 u38 38) u42 42) u45 45) 46),(R u46 (R (R (R Z2354 u38 38) u42 42) u45 45) 46)⟩,⟨Z3233,Z6722,Z3233,Z3233⟩⟩,⟨⟨(R u80 Z809 80),Z4464,Z7658,(R u80 Z809 80)⟩,⟨(R Z1495 u85 85),Z5406,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2660,Z6053,Z2660,Z2660⟩,⟨Z3417,Z6855,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3743,Z7050,(R u1 Z89 1)⟩,⟨Z1029,(R Z4718 u120 120),Z1029,Z1029⟩,⟨(R u80 Z1635 80),Z5606,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R (R Z2856 u103 103) u120 120),(R Z6244 u85 85),(R (R Z2856 u103 103) u120 120),(R (R Z2856 u103 103) u120 120)⟩⟩,⟨⟨(R u8 Z354 8),Z4098,(R Z7218 u85 85),(R u8 Z354 8)⟩,⟨Z1182,(R Z5095 u48 48),Z1182,Z1182⟩,⟨(R u101 Z1941 101),Z5788,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z3052,Z6478,Z3052,Z3052⟩⟩,⟨⟨(R Z644 u45 45),Z4304,(R Z7498 u85 85),(R Z644 u45 45)⟩,⟨Z1358,(R Z5268 u42 42),Z1358,Z1358⟩,⟨Z2541,Z5961,Z2541,Z2541⟩,⟨Z3277,Z6748,Z3277,Z3277⟩⟩,⟨⟨(R Z878 u85 85),Z4524,Z7731,(R Z878 u85 85)⟩,⟨Z1512,Z5443,Z1512,Z1512⟩,⟨Z2682,Z6095,Z2682,Z2682⟩,⟨Z3495,Z6899,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z139,Z3786,Z7091,Z139⟩,⟨Z1066,(R Z4943 u42 42),Z1066,Z1066⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5705,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u57 Z2915 57),Z6286,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z471,(R Z4156 u42 42),Z7261,Z471⟩,⟨(R u8 Z1209 8),Z5128,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u121 Z2100 121),(R (R Z5811 u42 42) u120 120),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z3116 57),Z6528,(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩,⟨⟨Z688,Z4364,Z7562,Z688⟩,⟨(R u91 Z1389 91),Z5334,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2591 u98 98),Z5986,(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3313,Z6776,Z3313,Z3313⟩⟩,⟨⟨Z916,(R Z4576 u120 120),Z916,Z916⟩,⟨Z1531,Z5472,Z1531,Z1531⟩,⟨(R u37 Z2714 37),Z6122,(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3566,Z6923,Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3575,(R Z6946 u85 85),(R u1 Z5 1)⟩,⟨Z924,(R (R Z4596 u42 42) u48 48),Z924,Z924⟩,⟨Z1537,(R Z5478 u42 42),Z1537,Z1537⟩,⟨(R u101 Z2738 101),Z6128,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u8 Z159 8),Z3814,(R Z7096 u85 85),(R u8 Z159 8)⟩,⟨Z1097,(R Z4957 u42 42),Z1097,Z1097⟩,⟨(R (R (R u34 (R Z1737 u33 33) 34) u38 38) u42 42),Z5716,(R (R (R u34 (R Z1737 u33 33) 34) u38 38) u42 42),(R (R (R u34 (R Z1737 u33 33) 34) u38 38) u42 42)⟩,⟨(R u121 Z2930 121),(R Z6352 u85 85),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z485 u42 42),(R Z4176 u120 120),Z7288,(R Z485 u42 42)⟩,⟨Z1214,(R Z5139 u42 42),Z1214,Z1214⟩,⟨(R (R (R Z2164 u98 98) u108 108) u110 110),(R Z5816 u42 42),(R (R (R Z2164 u98 98) u108 108) u110 110),(R (R (R Z2164 u98 98) u108 108) u110 110)⟩,⟨(R u121 Z3138 121),Z6588,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u80 Z698 80),Z4380,(R Z7567 u85 85),(R u80 Z698 80)⟩,⟨Z1394,Z5357,Z1394,Z1394⟩,⟨Z2601,Z6014,Z2601,Z2601⟩,⟨Z3321,Z6795,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3618,Z6973,(R u65 Z27 65)⟩,⟨(R u91 Z967 91),Z4644,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u27 Z1554 27),(R Z5504 u120 120),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2778 u38 38),Z6169,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3840,Z7127,(R u37 (R u1 Z207 1) 37)⟩,⟨Z1113,(R (R Z5022 u42 42) u48 48),Z1113,Z1113⟩,⟨(R u44 Z1826 44),(R Z5749 u120 120),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2946,Z6400,Z2946,Z2946⟩⟩,⟨⟨(R u27 Z518 27),Z4236,(R Z7329 u85 85),(R u27 Z518 27)⟩,⟨(R (R Z1252 u72 72) u120 120),(R (R Z5161 u42 42) u120 120),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R u44 Z2233 44),(R Z5859 u120 120),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨Z3193,Z6702,Z3193,Z3193⟩⟩,⟨⟨(R u80 Z751 80),Z4424,(R Z7628 u85 85),(R u80 Z751 80)⟩,⟨(R u91 Z1427 91),(R Z5382 u42 42),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2649,Z6032,Z2649,Z2649⟩,⟨Z3378,Z6826,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3663,Z7033,(R u1 Z43 1)⟩,⟨Z1014,Z4692,Z1014,Z1014⟩,⟨(R u91 Z1596 91),(R Z5577 u120 120),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2813,Z6221,Z2813,Z2813⟩⟩,⟨⟨(R u8 Z306 8),Z3883,Z7187,(R u8 Z306 8)⟩,⟨(R Z1144 u85 85),(R Z5079 u42 42),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u101 Z1891 101),Z5776,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u121 Z2982 121),(R Z6442 u85 85),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u80 Z603 80),Z4272,Z7368,(R u80 Z603 80)⟩,⟨Z1344,(R Z5189 u120 120),Z1344,Z1344⟩,⟨(R (R u47 (R Z2406 u45 45) 47) u48 48),Z5942,(R (R u47 (R Z2406 u45 45) 47) u48 48),(R (R u47 (R Z2406 u45 45) 47) u48 48)⟩,⟨(R Z3260 u111 111),Z6731,(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R u80 Z819 80),Z4490,Z7685,(R u80 Z819 80)⟩,⟨Z1501,Z5421,Z1501,Z1501⟩,⟨Z2665,Z6060,Z2665,Z2665⟩,⟨Z3443,Z6882,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3750,Z7056,(R u1 Z103 1)⟩,⟨Z1034,Z4728,Z1034,Z1034⟩,⟨(R u80 Z1644 80),Z5661,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2864,Z6257,Z2864,Z2864⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u40 40),Z4120,Z7227,(R (R (R u8 Z378 8) u16 16) u40 40)⟩,⟨(R Z1195 u85 85),(R Z5108 u48 48),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u47 (R u37 Z1973 37) 47),(R Z5794 u42 42),(R u47 (R u37 Z1973 37) 47),(R u47 (R u37 Z1973 37) 47)⟩,⟨Z3089,Z6486,Z3089,Z3089⟩⟩,⟨⟨Z666,Z4326,Z7508,Z666⟩,⟨(R u27 Z1377 27),Z5314,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2563,Z5973,Z2563,Z2563⟩,⟨Z3293,Z6755,Z3293,Z3293⟩⟩,⟨⟨Z898,(R Z4540 u120 120),Z7794,Z898⟩,⟨Z1517,Z5454,Z1517,Z1517⟩,⟨Z2693,Z6103,Z2693,Z2693⟩,⟨Z3512,Z6905,Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3593,Z6955,(R u1 Z10 1)⟩,⟨Z929,(R (R Z4606 u42 42) u120 120),Z929,Z929⟩,⟨Z1541,Z5483,Z1541,Z1541⟩,⟨Z2755,Z6153,Z2755,Z2755⟩⟩,⟨⟨Z176,Z3820,(R Z7105 u85 85),Z176⟩,⟨Z1101,(R Z4982 u42 42),Z1101,Z1101⟩,⟨(R Z1788 u33 33),(R Z5722 u42 42),(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨(R u121 Z2934 121),Z6358,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z499,Z4184,Z7292,Z499⟩,⟨(R u8 Z1218 8),Z5146,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R (R Z2168 u98 98) u110 110),(R Z5838 u48 48),(R (R Z2168 u98 98) u110 110),(R (R Z2168 u98 98) u110 110)⟩,⟨(R u121 Z3149 121),Z6593,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z703,Z4398,(R Z7576 u85 85),Z703⟩,⟨(R u27 Z1398 27),(R Z5364 u42 42),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2626,Z6019,Z2626,Z2626⟩,⟨Z3327,Z6804,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3633,Z6981,(R u65 Z31 65)⟩,⟨(R u91 Z977 91),(R Z4664 u48 48),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u27 Z1564 27),Z5510,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2788,Z6180,Z2788,Z2788⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3859,Z7144,(R u101 (R u65 Z233 65) 101)⟩,⟨Z1132,(R Z5026 u42 42),Z1132,Z1132⟩,⟨(R u44 (R u34 Z1833 34) 44),(R Z5753 u42 42),(R u44 (R u34 Z1833 34) 44),(R u44 (R u34 Z1833 34) 44)⟩,⟨(R u57 Z2951 57),(R Z6405 u85 85),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u91 Z550 91),Z4244,Z7334,(R u91 Z550 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5165 u48 48),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R (R u44 (R Z2249 u42 42) 44) u48 48),(R Z5870 u120 120),(R (R u44 (R Z2249 u42 42) 44) u48 48),(R (R u44 (R Z2249 u42 42) 44) u48 48)⟩,⟨(R Z3205 u110 110),Z6713,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u80 Z758 80),Z4440,Z7634,(R u80 Z758 80)⟩,⟨Z1446,(R Z5387 u42 42),Z1446,Z1446⟩,⟨Z2653,Z6040,Z2653,Z2653⟩,⟨Z3394,Z6835,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3670,Z7037,(R u65 Z63 65)⟩,⟨Z1019,Z4700,Z1019,Z1019⟩,⟨Z1621,Z5593,Z1621,Z1621⟩,⟨Z2829,Z6226,Z2829,Z2829⟩⟩,⟨⟨Z326,Z4054,Z7206,Z326⟩,⟨Z1148,(R Z5084 u120 120),Z1148,Z1148⟩,⟨(R u101 Z1899 101),Z5780,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6449,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z618,Z4290,Z7394,Z618⟩,⟨Z1351,Z5197,Z1351,Z1351⟩,⟨(R u57 Z2499 57),Z5954,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3265,Z6736,Z3265,Z3265⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),(R Z4500 u120 120),Z7702,(R u80 (R Z827 u72 72) 80)⟩,⟨Z1505,Z5431,Z1505,Z1505⟩,⟨Z2671,Z6088,Z2671,Z2671⟩,⟨Z3449,Z6887,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3756,Z7065,(R u65 Z117 65)⟩,⟨Z1038,Z4911,Z1038,Z1038⟩,⟨(R u80 Z1649 80),(R (R Z5673 u42 42) u48 48),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2872,Z6278,Z2872,Z2872⟩⟩,⟨⟨(R u65 Z434 65),Z4134,Z7236,(R u65 Z434 65)⟩,⟨Z1199,Z5115,Z1199,Z1199⟩,⟨(R u104 (R (R Z2059 u72 72) u103 103) 104),(R (R Z5799 u42 42) u48 48),(R u104 (R (R Z2059 u72 72) u103 103) 104),(R u104 (R (R Z2059 u72 72) u103 103) 104)⟩,⟨(R Z3101 u108 108),Z6518,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z671,Z4346,Z7518,Z671⟩,⟨(R u91 Z1381 91),Z5321,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2578,(R Z5978 u85 85),Z2578,Z2578⟩,⟨Z3300,Z6763,Z3300,Z3300⟩⟩,⟨⟨Z907,Z4548,Z7850,Z907⟩,⟨Z1521,Z5461,Z1521,Z1521⟩,⟨(R Z2698 u120 120),Z6113,(R Z2698 u120 120),(R Z2698 u120 120)⟩,⟨Z3521,Z6914,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3602,(R Z6959 u85 85),(R u65 Z19 65)⟩,⟨Z933,(R Z4614 u42 42),Z933,Z933⟩,⟨Z1546,(R (R Z5490 u48 48) u120 120),Z1546,Z1546⟩,⟨Z2762,Z6157,Z2762,Z2762⟩⟩,⟨⟨Z187,Z3824,Z7114,Z187⟩,⟨Z1105,(R Z5003 u42 42),Z1105,Z1105⟩,⟨(R Z1813 u103 103),(R (R Z5734 u48 48) u120 120),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u121 Z2938 121),Z6386,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z504,Z4198,Z7311,Z504⟩,⟨Z1228,Z5152,Z1228,Z1228⟩,⟨(R u47 (R u44 Z2175 44) 47),(R (R Z5848 u48 48) u120 120),(R u47 (R u44 Z2175 44) 47),(R u47 (R u44 Z2175 44) 47)⟩,⟨(R u46 Z3166 46),Z6690,(R u46 Z3166 46),(R u46 Z3166 46)⟩⟩,⟨⟨(R u80 Z711 80),(R Z4406 u120 120),(R Z7585 u85 85),(R u80 Z711 80)⟩,⟨(R u27 Z1403 27),Z5371,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2639,Z6023,Z2639,Z2639⟩,⟨Z3352,(R Z6809 u85 85),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z35,Z3641,Z6990,Z35⟩,⟨Z985,Z4676,Z985,Z985⟩,⟨(R u27 Z1572 27),(R Z5542 u42 42),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2801 u120 120),Z6186,(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨(R Z272 u38 38),Z3864,Z7170,(R Z272 u38 38)⟩,⟨Z1136,(R Z5043 u120 120),Z1136,Z1136⟩,⟨(R u104 Z1851 104),(R Z5758 u42 42),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u121 Z2974 121),(R Z6414 u85 85),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z560,Z4252,Z7342,Z560⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5180,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R (R u46 (R (R (R Z2350 u38 38) u42 42) u45 45) 46) u48 48),Z5882,(R (R u46 (R (R (R Z2350 u38 38) u42 42) u45 45) 46) u48 48),(R (R u46 (R (R (R Z2350 u38 38) u42 42) u45 45) 46) u48 48)⟩,⟨(R Z3210 u110 110),(R Z6718 u85 85),(R Z3210 u110 110),(R Z3210 u110 110)⟩⟩,⟨⟨(R u80 Z804 80),(R Z4456 u120 120),Z7642,(R u80 Z804 80)⟩,⟨Z1470,Z5403,Z1470,Z1470⟩,⟨Z2657,(R Z6050 u85 85),Z2657,Z2657⟩,⟨Z3412,Z6852,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3727,Z7042,(R u65 Z69 65)⟩,⟨Z1026,(R Z4712 u120 120),Z1026,Z1026⟩,⟨(R Z1630 u16 16),Z5597,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨Z2850,Z6238,Z2850,Z2850⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4088 u42 42),Z7214,(R (R Z349 u72 72) u103 103)⟩,⟨Z1164,Z5090,Z1164,Z1164⟩,⟨(R (R u101 Z1904 101) u103 103),(R Z5785 u120 120),(R (R u101 Z1904 101) u103 103),(R (R u101 Z1904 101) u103 103)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6458,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R Z640 u45 45),(R Z4298 u120 120),(R Z7490 u85 85),(R Z640 u45 45)⟩,⟨Z1355,(R Z5215 u48 48),Z1355,Z1355⟩,⟨(R u121 Z2529 121),Z5958,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3271,Z6745,Z3271,Z3271⟩⟩,⟨⟨(R u1 Z836 1),Z4508,Z7728,(R u1 Z836 1)⟩,⟨Z1509,(R Z5439 u120 120),Z1509,Z1509⟩,⟨Z2676,Z6092,Z2676,Z2676⟩,⟨Z3488,Z6892,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3778,Z7083,(R u65 Z127 65)⟩,⟨Z1044,Z4925,Z1044,Z1044⟩,⟨Z1654,Z5699,Z1654,Z1654⟩,⟨(R Z2883 u40 40),Z6283,(R Z2883 u40 40),(R Z2883 u40 40)⟩⟩,⟨⟨(R u65 Z447 65),Z4150,Z7245,(R u65 Z447 65)⟩,⟨Z1206,(R Z5123 u120 120),Z1206,Z1206⟩,⟨(R (R (R Z2086 u33 33) u42 42) u45 45),(R Z5805 u42 42),(R (R (R Z2086 u33 33) u42 42) u45 45),(R (R (R Z2086 u33 33) u42 42) u45 45)⟩,⟨(R u57 Z3106 57),Z6525,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z679,Z4358,Z7536,Z679⟩,⟨(R u91 Z1385 91),Z5327,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2588 u98 98),Z5983,(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3309,Z6768,Z3309,Z3309⟩⟩,⟨⟨Z911,(R Z4556 u42 42),Z911,Z911⟩,⟨Z1527,Z5467,Z1527,Z1527⟩,⟨(R u37 Z2706 37),(R Z6118 u85 85),(R u37 Z2706 37),(R u37 Z2706 37)⟩,⟨Z3531,(R Z6919 u85 85),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3614,(R Z6968 u85 85),(R u65 Z23 65)⟩,⟨(R u27 Z941 27),(R Z4622 u48 48),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1550,Z5496,Z1550,Z1550⟩,⟨Z2771,Z6161,Z2771,Z2771⟩⟩,⟨⟨(R Z192 u72 72),Z3830,Z7119,(R Z192 u72 72)⟩,⟨Z1109,(R Z5012 u42 42),Z1109,Z1109⟩,⟨Z1818,(R Z5739 u120 120),Z1818,Z1818⟩,⟨(R u121 Z2942 121),Z6392,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z509,(R Z4220 u42 42),Z7319,Z509⟩,⟨(R Z1248 u72 72),Z5156,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R Z2220 u108 108),(R Z5852 u48 48),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u46 Z3175 46),Z6696,(R u46 Z3175 46),(R u46 Z3175 46)⟩⟩,⟨⟨(R u47 Z739 47),Z4414,(R Z7602 u85 85),(R u47 Z739 47)⟩,⟨(R u91 Z1423 91),Z5377,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2645,Z6028,Z2645,Z2645⟩,⟨Z3372,(R Z6817 u85 85),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3647,Z7007,(R u34 (R u1 Z39 1) 34)⟩,⟨Z1005,Z4684,Z1005,Z1005⟩,⟨(R u91 Z1586 91),(R (R Z5552 u42 42) u48 48),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2805 u120 120),Z6197,(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R Z297 u72 72),Z3875,Z7177,(R Z297 u72 72)⟩,⟨Z1140,Z5067,Z1140,Z1140⟩,⟨(R u37 Z1880 37),Z5767,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u121 Z2978 121),(R Z6436 u85 85),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u80 Z592 80),Z4264,Z7351,(R u80 Z592 80)⟩,⟨Z1324,Z5185,Z1324,Z1324⟩,⟨(R (R u46 (R (R Z2355 u38 38) u42 42) 46) u48 48),Z5906,(R (R u46 (R (R Z2355 u38 38) u42 42) 46) u48 48),(R (R u46 (R (R Z2355 u38 38) u42 42) 46) u48 48)⟩,⟨Z3239,Z6727,Z3239,Z3239⟩⟩,⟨⟨(R u80 Z810 80),Z4468,Z7659,(R u80 Z810 80)⟩,⟨Z1496,(R Z5408 u120 120),Z1496,Z1496⟩,⟨Z2661,Z6054,Z2661,Z2661⟩,⟨Z3420,Z6878,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3745,Z7051,(R u1 Z92 1)⟩,⟨Z1030,(R Z4720 u120 120),Z1030,Z1030⟩,⟨(R u80 Z1640 80),Z5615,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R (R Z2857 u103 103) u120 120),Z6245,(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩⟩,⟨⟨(R u8 Z356 8),(R Z4108 u120 120),(R Z7223 u85 85),(R u8 Z356 8)⟩,⟨Z1183,(R Z5098 u120 120),Z1183,Z1183⟩,⟨(R u47 (R u37 Z1969 37) 47),(R (R Z5789 u42 42) u48 48),(R u47 (R u37 Z1969 37) 47),(R u47 (R u37 Z1969 37) 47)⟩,⟨(R u44 Z3066 44),Z6481,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨Z647,Z4308,(R Z7499 u85 85),Z647⟩,⟨(R u27 Z1362 27),Z5271,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u34 Z2553 34),Z5962,(R u34 Z2553 34),(R u34 Z2553 34)⟩,⟨Z3279,Z6750,Z3279,Z3279⟩⟩,⟨⟨Z883,Z4530,Z7732,Z883⟩,⟨Z1513,Z5448,Z1513,Z1513⟩,⟨Z2683,Z6096,Z2683,Z2683⟩,⟨Z3496,Z6900,Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z141,Z3787,Z7092,Z141⟩,⟨Z1067,Z4946,Z1067,Z1067⟩,⟨(R (R (R u34 (R Z1733 u33 33) 34) u38 38) u42 42),(R Z5708 u42 42),(R (R (R u34 (R Z1733 u33 33) 34) u38 38) u42 42),(R (R (R u34 (R Z1733 u33 33) 34) u38 38) u42 42)⟩,⟨(R u57 Z2916 57),Z6288,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z481 u42 42),Z4158,Z7262,(R Z481 u42 42)⟩,⟨Z1210,(R Z5129 u42 42),Z1210,Z1210⟩,⟨(R u121 Z2102 121),(R (R Z5812 u42 42) u120 120),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z3118 57),Z6530,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u46 Z689 46),Z4366,Z7563,(R u46 Z689 46)⟩,⟨(R u91 Z1390 91),(R Z5336 u120 120),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2592 u98 98),Z5988,(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨(R Z3314 u120 120),Z6777,(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨Z918,Z4580,Z918,Z918⟩,⟨Z1533,(R Z5473 u42 42),Z1533,Z1533⟩,⟨(R u37 Z2716 37),Z6123,(R u37 Z2716 37),(R u37 Z2716 37)⟩,⟨Z3568,Z6928,Z3568,Z3568⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3579,Z6947,(R u1 Z6 1)⟩,⟨Z926,(R Z4598 u42 42),Z926,Z926⟩,⟨Z1538,(R Z5479 u42 42),Z1538,Z1538⟩,⟨(R u101 Z2740 101),Z6133,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u8 Z160 8),Z3816,(R Z7098 u85 85),(R u8 Z160 8)⟩,⟨Z1098,Z4960,Z1098,Z1098⟩,⟨Z1765,(R (R Z5718 u42 42) u48 48),Z1765,Z1765⟩,⟨(R u121 Z2931 121),Z6353,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z488,Z4178,Z7289,Z488⟩,⟨(R u8 Z1215 8),(R Z5141 u48 48),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R (R (R Z2165 u98 98) u108 108) u110 110),Z5829,(R (R (R Z2165 u98 98) u108 108) u110 110),(R (R (R Z2165 u98 98) u108 108) u110 110)⟩,⟨(R u121 Z3142 121),Z6589,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u80 Z699 80),(R Z4386 u42 42),(R Z7569 u85 85),(R u80 Z699 80)⟩,⟨(R u27 Z1395 27),Z5358,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2616,Z6016,Z2616,Z2616⟩,⟨Z3323,Z6797,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3619,Z6978,(R u65 Z28 65)⟩,⟨(R u91 Z970 91),(R Z4652 u48 48),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u27 Z1558 27),(R Z5505 u120 120),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2779 u38 38),Z6170,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3841,Z7141,(R u37 (R u1 Z212 1) 37)⟩,⟨Z1114,(R Z5023 u42 42),Z1114,Z1114⟩,⟨(R u44 Z1827 44),Z5750,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u57 Z2947 57),(R Z6401 u85 85),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u91 Z541 91),(R Z4238 u120 120),(R Z7330 u85 85),(R u91 Z541 91)⟩,⟨(R (R Z1253 u72 72) u120 120),(R Z5162 u42 42),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R u44 Z2243 44),Z5860,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3195,Z6704,Z3195,Z3195⟩⟩,⟨⟨(R u80 Z752 80),Z4428,(R Z7629 u85 85),(R u80 Z752 80)⟩,⟨(R u91 Z1428 91),(R (R Z5383 u42 42) u48 48),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2650,Z6034,Z2650,Z2650⟩,⟨Z3380,Z6827,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3665,Z7034,(R u34 (R u1 Z44 1) 34)⟩,⟨Z1015,(R Z4694 u120 120),Z1015,Z1015⟩,⟨(R u91 Z1597 91),Z5587,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2815,Z6222,Z2815,Z2815⟩⟩,⟨⟨(R u8 Z308 8),Z3884,(R Z7202 u85 85),(R u8 Z308 8)⟩,⟨(R Z1145 u85 85),(R Z5081 u48 48),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u101 Z1892 101),Z5777,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2998,(R Z6444 u85 85),Z2998,Z2998⟩⟩,⟨⟨Z605,Z4276,Z7369,Z605⟩,⟨Z1345,Z5190,Z1345,Z1345⟩,⟨(R u104 (R u80 Z2481 80) 104),Z5946,(R u104 (R u80 Z2481 80) 104),(R u104 (R u80 Z2481 80) 104)⟩,⟨(R Z3262 u111 111),Z6732,(R Z3262 u111 111),(R Z3262 u111 111)⟩⟩,⟨⟨(R u80 Z822 80),Z4492,Z7686,(R u80 Z822 80)⟩,⟨Z1502,(R Z5422 u42 42),Z1502,Z1502⟩,⟨Z2666,Z6066,Z2666,Z2666⟩,⟨Z3445,Z6883,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3752,Z7057,(R u1 Z104 1)⟩,⟨Z1035,Z4730,Z1035,Z1035⟩,⟨(R u80 Z1646 80),(R Z5668 u120 120),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2866,Z6258,Z2866,Z2866⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u40 40),Z4122,Z7229,(R (R (R u8 Z379 8) u16 16) u40 40)⟩,⟨(R Z1196 u85 85),Z5109,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u37 Z1974 37),(R Z5795 u42 42),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z3096,Z6492,Z3096,Z3096⟩⟩,⟨⟨Z668,Z4332,Z7509,Z668⟩,⟨(R u91 Z1378 91),Z5315,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2568,Z5974,Z2568,Z2568⟩,⟨Z3294,Z6760,Z3294,Z3294⟩⟩,⟨⟨Z901,Z4542,Z7795,Z901⟩,⟨Z1518,(R Z5455 u42 42),Z1518,Z1518⟩,⟨(R Z2694 u120 120),Z6104,(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3515,Z6906,Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3595,Z6956,(R u1 Z13 1)⟩,⟨Z930,(R (R Z4608 u42 42) u120 120),Z930,Z930⟩,⟨Z1543,(R Z5484 u120 120),Z1543,Z1543⟩,⟨Z2757,Z6154,Z2757,Z2757⟩⟩,⟨⟨Z177,Z3821,(R Z7106 u85 85),Z177⟩,⟨Z1102,Z4985,Z1102,Z1102⟩,⟨Z1799,(R Z5723 u42 42),Z1799,Z1799⟩,⟨(R u121 Z2935 121),Z6365,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z500,Z4190,(R Z7307 u85 85),Z500⟩,⟨Z1219,Z5147,Z1219,Z1219⟩,⟨(R (R (R Z2169 u98 98) u108 108) u110 110),(R (R Z5839 u48 48) u120 120),(R (R (R Z2169 u98 98) u108 108) u110 110),(R (R (R Z2169 u98 98) u108 108) u110 110)⟩,⟨(R u121 Z3150 121),Z6594,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z705,Z4400,(R Z7577 u85 85),Z705⟩,⟨(R u27 Z1399 27),Z5367,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2627,Z6020,Z2627,Z2627⟩,⟨Z3337,Z6805,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3635,Z6983,(R u65 Z32 65)⟩,⟨(R u91 Z979 91),(R Z4668 u48 48),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u27 Z1565 27),Z5515,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2796,(R Z6181 u85 85),Z2796,Z2796⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3860,Z7167,(R u101 (R u65 Z238 65) 101)⟩,⟨Z1133,(R Z5027 u42 42),Z1133,Z1133⟩,⟨(R u34 Z1834 34),(R (R Z5754 u42 42) u48 48),(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨(R u57 Z2953 57),(R Z6406 u85 85),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u91 Z554 91),Z4246,Z7339,(R u91 Z554 91)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5169,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u101 Z2320 101),(R Z5871 u120 120),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R Z3207 u110 110),Z6714,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨Z761,Z4446,Z7639,Z761⟩,⟨Z1447,(R Z5388 u42 42),Z1447,Z1447⟩,⟨Z2654,Z6046,Z2654,Z2654⟩,⟨Z3395,Z6836,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3697,Z7039,(R u65 Z64 65)⟩,⟨Z1021,Z4704,Z1021,Z1021⟩,⟨(R Z1627 u16 16),(R Z5594 u120 120),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨Z2830,Z6230,Z2830,Z2830⟩⟩,⟨⟨Z343,Z4056,Z7211,Z343⟩,⟨Z1151,Z5085,Z1151,Z1151⟩,⟨(R u101 Z1901 101),Z5782,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6450,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z621,Z4292,Z7395,Z621⟩,⟨Z1352,Z5206,Z1352,Z1352⟩,⟨(R u121 Z2516 121),Z5955,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3266,Z6737,Z3266,Z3266⟩⟩,⟨⟨(R u80 (R Z828 u72 72) 80),Z4502,Z7703,(R u80 (R Z828 u72 72) 80)⟩,⟨Z1506,Z5432,Z1506,Z1506⟩,⟨Z2672,Z6089,Z2672,Z2672⟩,⟨Z3456,(R Z6888 u85 85),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3757,Z7066,(R u65 Z118 65)⟩,⟨Z1039,(R Z4912 u42 42),Z1039,Z1039⟩,⟨Z1650,(R Z5678 u42 42),Z1650,Z1650⟩,⟨Z2874,Z6280,Z2874,Z2874⟩⟩,⟨⟨(R u65 Z437 65),Z4138,Z7237,(R u65 Z437 65)⟩,⟨(R Z1200 u85 85),Z5116,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R (R u104 (R (R Z2060 u72 72) u103 103) 104) u120 120),(R (R Z5800 u42 42) u48 48),(R (R u104 (R (R Z2060 u72 72) u103 103) 104) u120 120),(R (R u104 (R (R Z2060 u72 72) u103 103) 104) u120 120)⟩,⟨(R Z3102 u108 108),Z6520,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z676,Z4348,Z7519,Z676⟩,⟨(R u91 Z1382 91),Z5322,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2580,(R Z5980 u85 85),Z2580,Z2580⟩,⟨Z3302,Z6765,Z3302,Z3302⟩⟩,⟨⟨Z908,Z4550,Z7851,Z908⟩,⟨Z1524,Z5462,Z1524,Z1524⟩,⟨(R Z2699 u120 120),Z6114,(R Z2699 u120 120),(R Z2699 u120 120)⟩,⟨Z3522,Z6915,Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3603,(R Z6960 u85 85),(R u65 Z20 65)⟩,⟨Z934,(R Z4616 u42 42),Z934,Z934⟩,⟨Z1547,(R Z5493 u48 48),Z1547,Z1547⟩,⟨Z2764,Z6158,Z2764,Z2764⟩⟩,⟨⟨(R Z188 u72 72),Z3825,Z7115,(R Z188 u72 72)⟩,⟨Z1106,Z5006,Z1106,Z1106⟩,⟨(R Z1814 u103 103),(R Z5735 u48 48),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u121 Z2939 121),Z6388,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z506,Z4200,Z7316,Z506⟩,⟨Z1229,(R Z5153 u120 120),Z1229,Z1229⟩,⟨Z2211,(R (R Z5849 u48 48) u120 120),Z2211,Z2211⟩,⟨(R u46 Z3172 46),Z6692,(R u46 Z3172 46),(R u46 Z3172 46)⟩⟩,⟨⟨Z714,(R Z4408 u120 120),(R Z7586 u85 85),Z714⟩,⟨(R u27 Z1404 27),Z5372,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2641,Z6024,Z2641,Z2641⟩,⟨Z3353,(R Z6814 u85 85),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3642,Z6991,(R u1 Z36 1)⟩,⟨Z989,(R Z4678 u120 120),Z989,Z989⟩,⟨(R u91 Z1580 91),Z5545,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2802 u120 120),Z6189,(R Z2802 u120 120),(R Z2802 u120 120)⟩⟩,⟨⟨(R Z294 u72 72),Z3866,Z7172,(R Z294 u72 72)⟩,⟨Z1137,(R Z5047 u120 120),Z1137,Z1137⟩,⟨Z1854,(R Z5759 u42 42),Z1854,Z1854⟩,⟨(R u121 Z2975 121),(R Z6416 u85 85),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z565,Z4254,Z7344,Z565⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5182,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R (R u46 (R (R (R Z2351 u38 38) u42 42) u45 45) 46) u48 48),Z5890,(R (R u46 (R (R (R Z2351 u38 38) u42 42) u45 45) 46) u48 48),(R (R u46 (R (R (R Z2351 u38 38) u42 42) u45 45) 46) u48 48)⟩,⟨Z3211,Z6719,Z3211,Z3211⟩⟩,⟨⟨(R u80 Z806 80),Z4460,Z7656,(R u80 Z806 80)⟩,⟨Z1476,(R Z5404 u120 120),Z1476,Z1476⟩,⟨Z2658,(R Z6051 u85 85),Z2658,Z2658⟩,⟨Z3413,Z6853,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3729,Z7044,(R Z87 u98 98)⟩,⟨Z1027,(R Z4714 u120 120),Z1027,Z1027⟩,⟨(R Z1631 u16 16),Z5602,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R (R Z2853 u103 103) u120 120),Z6240,(R (R Z2853 u103 103) u120 120),(R (R Z2853 u103 103) u120 120)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R Z4094 u48 48),(R Z7215 u85 85),(R (R Z350 u72 72) u103 103)⟩,⟨Z1180,Z5091,Z1180,Z1180⟩,⟨(R u104 (R u101 Z1934 101) 104),Z5786,(R u104 (R u101 Z1934 101) 104),(R u104 (R u101 Z1934 101) 104)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6460,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R Z642 u45 45),(R Z4300 u120 120),(R Z7492 u85 85),(R Z642 u45 45)⟩,⟨Z1356,(R Z5218 u120 120),Z1356,Z1356⟩,⟨(R u121 Z2532 121),Z5959,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3273,Z6746,Z3273,Z3273⟩⟩,⟨⟨(R u65 Z859 65),(R Z4518 u42 42),Z7729,(R u65 Z859 65)⟩,⟨Z1510,Z5441,Z1510,Z1510⟩,⟨Z2677,Z6093,Z2677,Z2677⟩,⟨Z3491,Z6897,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3780,Z7084,(R u65 Z129 65)⟩,⟨Z1063,Z4935,Z1063,Z1063⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5702 u120 120),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2884 u40 40),Z6284,(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨Z455,Z4152,Z7246,Z455⟩,⟨(R u8 Z1207 8),Z5125,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u121 Z2093 121),(R Z5806 u42 42),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z3110 57),Z6526,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R u46 Z680 46),Z4360,Z7537,(R u46 Z680 46)⟩,⟨(R u91 Z1387 91),Z5329,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2589,Z5984,Z2589,Z2589⟩,⟨(R Z3311 u120 120),Z6770,(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩,⟨⟨Z913,Z4568,Z913,Z913⟩,⟨Z1528,(R Z5469 u120 120),Z1528,Z1528⟩,⟨(R u37 Z2710 37),(R Z6120 u85 85),(R u37 Z2710 37),(R u37 Z2710 37)⟩,⟨Z3563,Z6920,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3615,(R Z6969 u85 85),(R u65 Z24 65)⟩,⟨(R u27 Z945 27),(R Z4624 u48 48),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1551,(R Z5499 u120 120),Z1551,Z1551⟩,⟨(R Z2774 u38 38),Z6162,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R Z193 u72 72),Z3832,Z7124,(R Z193 u72 72)⟩,⟨Z1110,(R Z5017 u120 120),Z1110,Z1110⟩,⟨(R u44 (R u34 Z1820 34) 44),Z5740,(R u44 (R u34 Z1820 34) 44),(R u44 (R u34 Z1820 34) 44)⟩,⟨(R u121 Z2943 121),Z6393,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z510,Z4222,(R Z7320 u85 85),Z510⟩,⟨(R Z1249 u120 120),(R (R Z5158 u42 42) u48 48),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R (R Z2221 u108 108) u111 111),(R Z5853 u120 120),(R (R Z2221 u108 108) u111 111),(R (R Z2221 u108 108) u111 111)⟩,⟨(R u46 Z3178 46),Z6698,(R u46 Z3178 46),(R u46 Z3178 46)⟩⟩,⟨⟨(R u47 Z742 47),Z4416,(R Z7603 u85 85),(R u47 Z742 47)⟩,⟨(R u91 Z1424 91),(R Z5378 u120 120),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2646,Z6029,Z2646,Z2646⟩,⟨Z3373,Z6818,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3649,Z7008,(R u1 Z40 1)⟩,⟨Z1008,Z4686,Z1008,Z1008⟩,⟨(R u91 Z1590 91),(R (R Z5555 u42 42) u120 120),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2806,Z6217,Z2806,Z2806⟩⟩,⟨⟨Z298,Z3879,Z7179,Z298⟩,⟨Z1141,Z5074,Z1141,Z1141⟩,⟨(R u37 Z1881 37),(R Z5773 u48 48),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u121 Z2979 121),(R Z6438 u85 85),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z593,Z4266,Z7352,Z593⟩,⟨Z1329,Z5186,Z1329,Z1329⟩,⟨(R u47 Z2401 47),Z5910,(R u47 Z2401 47),(R u47 Z2401 47)⟩,⟨Z3252,Z6728,Z3252,Z3252⟩⟩,⟨⟨(R u80 Z813 80),Z4470,Z7682,(R u80 Z813 80)⟩,⟨(R Z1498 u85 85),Z5409,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2662,Z6055,Z2662,Z2662⟩,⟨Z3434,Z6879,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3746,Z7052,(R u1 Z99 1)⟩,⟨Z1031,Z4722,Z1031,Z1031⟩,⟨Z1641,Z5616,Z1641,Z1641⟩,⟨Z2860,Z6246,Z2860,Z2860⟩⟩,⟨⟨(R u8 Z359 8),Z4112,(R Z7224 u85 85),(R u8 Z359 8)⟩,⟨Z1184,Z5099,Z1184,Z1184⟩,⟨(R u37 Z1970 37),(R Z5790 u42 42),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u44 Z3069 44),Z6482,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z648,Z4312,(R Z7500 u85 85),Z648⟩,⟨(R u27 Z1363 27),Z5276,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2554,Z5963,Z2554,Z2554⟩,⟨Z3282,(R Z6751 u85 85),Z3282,Z3282⟩⟩,⟨⟨Z885,Z4532,Z7791,Z885⟩,⟨Z1514,(R Z5450 u120 120),Z1514,Z1514⟩,⟨Z2687,Z6098,Z2687,Z2687⟩,⟨Z3508,Z6901,Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3799,Z7093,(R u8 Z146 8)⟩,⟨Z1068,Z4947,Z1068,Z1068⟩,⟨(R (R (R u34 (R Z1734 u33 33) 34) u38 38) u42 42),(R Z5713 u120 120),(R (R (R u34 (R Z1734 u33 33) 34) u38 38) u42 42),(R (R (R u34 (R Z1734 u33 33) 34) u38 38) u42 42)⟩,⟨(R u57 Z2918 57),Z6290,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z482 u42 42),(R Z4162 u48 48),Z7263,(R Z482 u42 42)⟩,⟨(R u8 Z1211 8),(R Z5131 u48 48),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u121 Z2106 121),(R (R Z5813 u42 42) u120 120),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z3132 121),Z6532,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u46 Z690 46),Z4368,Z7564,(R u46 Z690 46)⟩,⟨(R u91 Z1391 91),Z5346,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2593 u98 98),Z5993,(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨(R Z3315 u120 120),Z6778,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z920,Z4584,Z920,Z920⟩,⟨Z1534,(R (R Z5474 u42 42) u48 48),Z1534,Z1534⟩,⟨(R u101 Z2729 101),Z6124,(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3569,Z6929,Z3569,Z3569⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41817 ok41817)
