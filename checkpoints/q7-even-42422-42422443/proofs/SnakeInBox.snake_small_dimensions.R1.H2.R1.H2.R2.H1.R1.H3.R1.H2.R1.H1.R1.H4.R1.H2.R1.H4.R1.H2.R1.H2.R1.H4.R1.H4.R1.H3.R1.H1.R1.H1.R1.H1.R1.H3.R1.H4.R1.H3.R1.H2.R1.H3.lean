import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1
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
private def s34964 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3285391) (lf 8560136023695180660784) (lf 57349)) (node (lf 57727649128457) (lf 8486285987109820284958) (lf 57727649128457) (lf 57727649128457)) (node (lf 178127595151364) (lf 9298194964217533874272) (lf 178127595151364) (lf 178127595151364)) (node (lf 2056439) (lf 720650714552205320) (lf 2056439) (lf 2056439))) (node (node (lf 147337511018500) (lf 139648580960286) (lf 147337511018500) (lf 147337511018500)) (node (lf 1062946280693858444) (lf 1035945573314510888) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 53332555767837) (lf 1044933529236733964) (lf 53332555767837) (lf 53332555767837)) (node (lf 141304224768221) (lf 8707583855704349605900) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 10404368998033204142098) (lf 139650862661696) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1515687) (lf 8486367060699206123566) (lf 1515687) (lf 1515687)) (node (lf 128108474179749) (lf 1112492472791433248) (lf 128108474179749) (lf 128108474179749)) (node (lf 9482770504547611443392) (lf 1153011673150554126) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 10625756967207516209176) (lf 9371702679952213475356) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 106115557187757) (lf 9298167925027583557696) (lf 106115557187757) (lf 106115557187757)) (node (lf 68727060930667) (lf 1112518863486812228) (lf 68727060930667) (lf 68727060930667)) (node (lf 3359035) (lf 1062934181837635610) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2483101701) (lf 3473785) (lf 8560172059089269456956) (lf 2483101701)) (node (lf 101716705222793) (lf 9298194927933650157598) (lf 101716705222793) (lf 101716705222793)) (node (lf 15638012041) (lf 9298240003512342544486) (lf 15638012041) (lf 15638012041)) (node (lf 8389566565) (lf 7231970428395444469768) (lf 8389566565) (lf 8389566565))) (node (node (lf 1269907) (lf 13423181868) (lf 1269907) (lf 1269907)) (node (lf 1450033) (lf 9298239969427482083368) (lf 1450033) (lf 1450033)) (node (lf 1135030266232471708) (lf 135800423710734) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 9445872510601273245884) (lf 9445525676248111906828) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 51131384569883) (lf 16107880560) (lf 51131384569883) (lf 51131384569883)) (node (lf 4362543145) (lf 9298167915131978907694) (lf 4362543145) (lf 4362543145)) (node (lf 1108013067185963174) (lf 846775147242684452) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3326217) (lf 1062957271447273486) (lf 3326217) (lf 3326217))) (node (node (lf 11208532131) (lf 8412499009715336232988) (lf 11208532131) (lf 11208532131)) (node (lf 4362592315) (lf 131955758268528) (lf 4362592315) (lf 4362592315)) (node (lf 138554371768492) (lf 1153049056546578536) (lf 138554371768492) (lf 138554371768492)) (node (lf 3293509) (lf 8117414157129253093408) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1006706695) (lf 3211649) (lf 990899677543759940) (lf 1006706695)) (node (lf 1417261) (lf 8486285992607378423848) (lf 1417261) (lf 1417261)) (node (lf 5704933445) (lf 1112473779482869768) (lf 5704933445) (lf 5704933445)) (node (lf 1040503) (lf 1044909887723470856) (lf 1040503) (lf 1040503))) (node (node (lf 954848893111255172) (lf 125356003328046) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 106114751766697) (lf 8412580083304722071596) (lf 106114751766697) (lf 106114751766697)) (node (lf 8657838173) (lf 135804450734094) (lf 8657838173) (lf 8657838173)) (node (lf 70927023808609) (lf 8707908114877520871436) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 121508719730843) (lf 136354877866086) (lf 121508719730843) (lf 121508719730843)) (node (lf 4094124059) (lf 9298023803242437673012) (lf 4094124059) (lf 4094124059)) (node (lf 13282196226605860044840) (lf 846775148047990832) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3277083) (lf 7231844337501482516506) (lf 3277083) (lf 3277083))) (node (node (lf 125906229436579) (lf 1008916278163537948) (lf 125906229436579) (lf 125906229436579)) (node (lf 12819226783) (lf 1144046260170244208) (lf 12819226783) (lf 12819226783)) (node (lf 70926084202605) (lf 8559919828922833928200) (lf 70926084202605) (lf 70926084202605)) (node (lf 3178841) (lf 1062937480372518944) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1188972293469052932) (lf 126454307012636) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 59926672416781) (lf 117661167321128) (lf 59926672416781) (lf 59926672416781)) (node (lf 8120967253) (lf 76973800013836) (lf 8120967253) (lf 8120967253)) (node (lf 8389615675) (lf 5903651734897633214476) (lf 8389615675) (lf 8389615675))) (node (node (lf 1253401) (lf 116560715481146) (lf 1253401) (lf 1253401)) (node (lf 1532083) (lf 8486529189186280128556) (lf 1532083) (lf 1532083)) (node (lf 59930430971973) (lf 806241100657721370) (lf 59930430971973) (lf 59930430971973)) (node (lf 116061638510497148122693696) (lf 738678302235164686) (lf 116061638510497148122693696) (lf 116061638510497148122693696))) (node (node (lf 2080595991) (lf 6862900449926877265948) (lf 2080595991) (lf 2080595991)) (node (lf 68723570860085) (lf 9298113878533520130106) (lf 68723570860085) (lf 68723570860085)) (node (lf 132506789159081) (lf 990895284127760444) (lf 132506789159081) (lf 132506789159081)) (node (lf 3522857) (lf 9445525683944693301274) (lf 3522857) (lf 3522857))) (node (node (lf 6912548903) (lf 9371954881531346681884) (lf 6912548903) (lf 6912548903)) (node (lf 106115557171377) (lf 9298276022413756923988) (lf 106115557171377) (lf 106115557171377)) (node (lf 17248952557) (lf 6051225685288554807304) (lf 17248952557) (lf 17248952557)) (node (lf 3514795) (lf 8560172045895129923620) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 286727) (lf 3441009) (lf 8117450194722365145136) (lf 286727)) (node (lf 97318121824421) (lf 117661167239198) (lf 97318121824421) (lf 97318121824421)) (node (lf 125358554284229) (lf 9372026976508780085344) (lf 125358554284229) (lf 125358554284229)) (node (lf 2056419) (lf 8117306057544056471560) (lf 2056419) (lf 2056419))) (node (node (lf 10470137988) (lf 102265856147496) (lf 10470137988) (lf 10470137988)) (node (lf 1433647) (lf 8855446054063609479208) (lf 1433647) (lf 1433647)) (node (lf 12839366271999406669852) (lf 76973196337164) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 141304224653533) (lf 7231862344203410636812) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 102815008792731) (lf 15436677222) (lf 102815008792731) (lf 102815008792731)) (node (lf 1466519) (lf 1008916279371497518) (lf 1466519) (lf 1466519)) (node (lf 134705543946405) (lf 1112510064977739808) (lf 134705543946405) (lf 134705543946405)) (node (lf 3227907) (lf 1044931877552914446) (lf 3227907) (lf 3227907))) (node (node (lf 123708011454623) (lf 900814493943431196) (lf 123708011454623) (lf 123708011454623)) (node (lf 139100906021037) (lf 9150666030031676768320) (lf 139100906021037) (lf 139100906021037)) (node (lf 68726792429613) (lf 1153029268759904324) (lf 68726792429613) (lf 68726792429613)) (node (lf 3277117) (lf 8117306070738196004896) (lf 3277117) (lf 3277117)))) (node (node (node (lf 4630814725) (lf 3375485) (lf 8560280145480326545468) (lf 4630814725)) (node (lf 6789194545579406164104) (lf 7822194198753371848744) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1843401) (lf 9298276037806919712880) (lf 1843401) (lf 1843401)) (node (lf 7852564533) (lf 846751504118808584) (lf 7852564533) (lf 7852564533))) (node (node (lf 12147957907) (lf 125355869110316) (lf 12147957907) (lf 12147957907)) (node (lf 62125695688745) (lf 900815594528817196) (lf 62125695688745) (lf 62125695688745)) (node (lf 192422991364186) (lf 96760446189582) (lf 192422991364186) (lf 192422991364186)) (node (lf 141304358985919) (lf 8707709956493916209164) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 51131384569869) (lf 125359358771296) (lf 51131384569869) (lf 51131384569869)) (node (lf 8120639513) (lf 9371972905825460846638) (lf 8120639513) (lf 8120639513)) (node (lf 62129454243941) (lf 990890335318802468) (lf 62129454243941) (lf 62129454243941)) (node (lf 3260685) (lf 1062970465587003406) (lf 3260685) (lf 3260685))) (node (node (lf 1351717) (lf 900822190524940316) (lf 1351717) (lf 1351717)) (node (lf 4228341791) (lf 1035951073020133472) (lf 4228341791) (lf 4228341791)) (node (lf 62129856897071) (lf 135805524623468) (lf 62129856897071) (lf 62129856897071)) (node (lf 3227975) (lf 9445579730438756728864) (lf 3227975) (lf 3227975)))) (node (node (node (lf 122887) (lf 138548666662936) (lf 9445777908613570691140) (lf 122887)) (node (lf 7315267629) (lf 6862999535715749363752) (lf 7315267629) (lf 7315267629)) (node (lf 121510330785989) (lf 882803942382665736) (lf 121510330785989) (lf 121510330785989)) (node (lf 2023655) (lf 1152996279988371464) (lf 2023655) (lf 2023655))) (node (node (lf 954862087519273092) (lf 138550143057966) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 864788446912544936) (lf 1035937877001551916) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 17248821469) (lf 135805256138766) (lf 17248821469) (lf 17248821469)) (node (lf 70927023611969) (lf 9445795892225754628108) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 103914654638221) (lf 138554572243056) (lf 103914654638221) (lf 103914654638221)) (node (lf 138001394393243) (lf 8265006138411358617658) (lf 138001394393243) (lf 138001394393243)) (node (lf 136905372803303) (lf 990890336124108848) (lf 136905372803303) (lf 136905372803303)) (node (lf 3490077) (lf 720660610156855322) (lf 3490077) (lf 3490077))) (node (node (lf 125906229469349) (lf 1117002669220626460) (lf 125906229469349) (lf 125906229469349)) (node (lf 35738221944865) (lf 1080981572541087828) (lf 35738221944865) (lf 35738221944865)) (node (lf 70926084202545) (lf 693629111150690312) (lf 70926084202545) (lf 70926084202545)) (node (lf 3195229) (lf 8117360116132747804708) (lf 3195229) (lf 3195229)))) (node (node (node (lf 92919001325701) (lf 139648446742556) (lf 92919001325701) (lf 92919001325701)) (node (lf 59927477723149) (lf 1080973873006903336) (lf 59927477723149) (lf 59927477723149)) (node (lf 189124053827668) (lf 806232303625043980) (lf 189124053827668) (lf 189124053827668)) (node (lf 16980598971) (lf 7231817308207136849932) (lf 16980598971) (lf 16980598971))) (node (node (lf 10268893321) (lf 131953878499386) (lf 10268893321) (lf 10268893321)) (node (lf 11363464596172608782372) (lf 9150666019036560490540) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 107598678076773038304280612) (lf 882803943590625306) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 141304358969537) (lf 990879885126008846) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 855771900802187414) (lf 8855148809891132719132) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 35738221977645) (lf 9298185936127558189114) (lf 35738221977645) (lf 35738221977645)) (node (lf 8855486620552901755048) (lf 1062952873400696883) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3260715) (lf 8707709964190497603610) (lf 3260715) (lf 3260715))) (node (node (lf 11342766215) (lf 9371972895929856196636) (lf 11342766215) (lf 11342766215)) (node (lf 106115288670369) (lf 1035951073959657568) (lf 106115288670369) (lf 106115288670369)) (node (lf 141303419314353) (lf 8117261021547782684680) (lf 141303419314353) (lf 141303419314353)) (node (lf 3408231) (lf 8560280132286187012132) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 1204357) (lf 3473779) (lf 9445615768031868780592) (lf 1204357)) (node (lf 128104984289447) (lf 8412670147600688250910) (lf 128104984289447) (lf 128104984289447)) (node (lf 125358554259588) (lf 9150621013826612281444) (lf 125358554259588) (lf 125358554259588)) (node (lf 1859763) (lf 9445471630853560107016) (lf 1859763) (lf 1859763))) (node (node (lf 148436083138566) (lf 126455112319016) (lf 148436083138566) (lf 148436083138566)) (node (lf 7449468943) (lf 8486529186987256873000) (lf 7449468943) (lf 7449468943)) (node (lf 139103322218709) (lf 1153019920293822476) (lf 139103322218709) (lf 139103322218709)) (node (lf 139104664527037) (lf 738667312084975628) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 102265051635858) (lf 17047289982) (lf 102265051635858) (lf 102265051635858)) (node (lf 1368215) (lf 1117002670428586030) (lf 1368215) (lf 1368215)) (node (lf 9003056068993060733092) (lf 98417029005344) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3326211) (lf 882808885621522446) (lf 3326211) (lf 3326211))) (node (node (lf 123708011454617) (lf 8486276978811053899804) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115557073053) (lf 9372062987713613070400) (lf 106115557073053) (lf 106115557073053)) (node (lf 13429788191944845590572) (lf 120953661784115) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3408193) (lf 6936768493214165762080) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13221568645) (lf 3473789) (lf 8707908141265799938108) (lf 13221568645)) (node (lf 8560118009301034123400) (lf 9150359772062875484200) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 16107962568) (lf 16576307214) (lf 16107962568) (lf 16107962568)) (node (lf 16712114357) (lf 8707745983091911983112) (lf 16712114357) (lf 16712114357))) (node (node (lf 12147990681) (lf 138550008840236) (lf 12147990681) (lf 12147990681)) (node (lf 62126769446953) (lf 6862999537914772619308) (lf 62126769446953) (lf 62126769446953)) (node (lf 192422991314974) (lf 103366105989134) (lf 192422991314974) (lf 192422991314974)) (node (lf 140754603131070) (lf 8560172032700990390284) (lf 140754603131070) (lf 140754603131070))) (node (node (lf 88521223397517) (lf 138553498501216) (lf 88521223397517) (lf 88521223397517)) (node (lf 16711622837) (lf 9371981913024715604014) (lf 16711622837) (lf 16711622837)) (node (lf 62129454243881) (lf 1062947929356861476) (lf 62129454243881) (lf 62129454243881)) (node (lf 3211535) (lf 127550731649038) (lf 3211535) (lf 3211535))) (node (node (lf 55528894341157) (lf 8855274910680699322396) (lf 55528894341157) (lf 55528894341157)) (node (lf 8523341855) (lf 1144037464077221984) (lf 8523341855) (lf 8523341855)) (node (lf 69826438324271) (lf 630578715562180616) (lf 69826438324271) (lf 69826438324271)) (node (lf 3162443) (lf 882793495277371424) (lf 3162443) (lf 3162443)))) (node (node (node (lf 11208302727) (lf 94568469331996) (lf 8707908158857985982556) (lf 11208302727)) (node (lf 4094009357) (lf 900822191330246696) (lf 4094009357) (lf 4094009357)) (node (lf 14832804037) (lf 1062947927477813256) (lf 14832804037) (lf 14832804037)) (node (lf 113643749955258445950943288) (lf 792710503452491788) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10671562903) (lf 125356405981236) (lf 10671562903) (lf 10671562903)) (node (lf 1080969475564880040) (lf 8486457131592242069548) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 140752589652128) (lf 135805524606990) (lf 140752589652128) (lf 140752589652128)) (node (lf 70926889525345) (lf 792718200033984526) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 14832345229) (lf 139654889193596) (lf 14832345229) (lf 14832345229)) (node (lf 1126003273486450842) (lf 954873084648259642) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 128108608430249) (lf 1112516663121346608) (lf 128108608430249) (lf 128108608430249)) (node (lf 3277089) (lf 8117306067439661121562) (lf 3277089) (lf 3277089))) (node (node (lf 6641602578041397330052) (lf 9150539909450900865052) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 96718788228421268288241712) (lf 8486511196778003169364) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 70926084153393) (lf 846751500762988552) (lf 70926084153393) (lf 70926084153393)) (node (lf 3342685) (lf 9445525689442251440164) (lf 3342685) (lf 3342685)))) (node (node (node (lf 756688309476966532) (lf 105563719991326) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 103915728511117) (lf 963886879764807720) (lf 103915728511117) (lf 103915728511117)) (node (lf 189124053827608) (lf 806241099718197260) (lf 189124053827608) (lf 189124053827608)) (node (lf 68727732019293) (lf 693631315811188748) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 12416393353) (lf 13423345728) (lf 12416393353) (lf 12416393353)) (node (lf 12685090997) (lf 7084360467899201519662) (lf 12685090997) (lf 12685090997)) (node (lf 130307497681093) (lf 84669777731610) (lf 130307497681093) (lf 130307497681093)) (node (lf 141304224751809) (lf 1153009474127265806) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 104464343359638) (lf 900812294920142876) (lf 104464343359638) (lf 104464343359638)) (node (lf 68723570810925) (lf 9372080998813587701818) (lf 68723570810925) (lf 68723570810925)) (node (lf 7449976939) (lf 103361475477555) (lf 7449976939) (lf 7449976939)) (node (lf 3211569) (lf 8560172040397571784730) (lf 3211569) (lf 3211569))) (node (node (lf 11745419399) (lf 9150666010240467468316) (lf 11745419399) (lf 11745419399)) (node (lf 9445602264933595545776) (lf 1080990368768327782) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1007733) (lf 9445426594857286320136) (lf 1007733) (lf 1007733)) (node (lf 3195245) (lf 8707908128071660404772) (lf 3195245) (lf 3195245))))) (node (node (node (node (lf 1335443) (lf 3375481) (lf 9445723854422925869104) (lf 1335443)) (node (lf 128104984289445) (lf 1035945572643422238) (lf 128104984289445) (lf 128104984289445)) (node (lf 21878325254) (lf 9298276031209849946212) (lf 21878325254) (lf 21878325254)) (node (lf 8389599349) (lf 8560081958509419560968) (lf 8389599349) (lf 8389599349))) (node (node (lf 1204243) (lf 139649252048936) (lf 1204243) (lf 1204243)) (node (lf 11812593830) (lf 9150620980841263448104) (lf 11812593830) (lf 11812593830)) (node (lf 138553499295956) (lf 84670381506574) (lf 138553499295956) (lf 138553499295956)) (node (lf 9445872513900345131196) (lf 8117360102938608271372) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 33537319477275) (lf 131955623329876) (lf 33537319477275) (lf 33537319477275)) (node (lf 1515577) (lf 1008923975952891950) (lf 1515577) (lf 1515577)) (node (lf 7449944167) (lf 806241101328810020) (lf 7449944167) (lf 7449944167)) (node (lf 3211529) (lf 103361475477518) (lf 3211529) (lf 3211529))) (node (node (lf 1008911880453079192) (lf 9371720694350722990108) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 9298023808194401632412) (lf 1117009269243183188) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 139104396091565) (lf 127555362209896) (lf 139104396091565) (lf 139104396091565)) (node (lf 3178821) (lf 8707655924293503942688) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1351813) (lf 3408255) (lf 9445795918614033694780) (lf 1351813)) (node (lf 1342104577880981538) (lf 900815594260381736) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 14430134419) (lf 98415417606152) (lf 14430134419) (lf 14430134419)) (node (lf 16443547861) (lf 8707854069482969071624) (lf 16443547861) (lf 16443547861))) (node (node (lf 14295670937) (lf 105564793733166) (lf 14295670937) (lf 14295670937)) (node (lf 97318524526761) (lf 7822257251347178405932) (lf 97318524526761) (lf 97318524526761)) (node (lf 6510321697) (lf 107760126033934) (lf 6510321697) (lf 6510321697)) (node (lf 70927023841393) (lf 8560280119092047478796) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 12684861595) (lf 136354743648356) (lf 12684861595) (lf 12684861595)) (node (lf 12416524441) (lf 8264979113515059462196) (lf 12416524441) (lf 12416524441)) (node (lf 66527500738601) (lf 1153011673150677028) (lf 66527500738601) (lf 66527500738601)) (node (lf 3326223) (lf 140746079191054) (lf 3326223) (lf 3326223))) (node (node (lf 95119098552483) (lf 900825489059872796) (lf 95119098552483) (lf 95119098552483)) (node (lf 17114341567) (lf 1080990367828803686) (lf 17114341567) (lf 17114341567)) (node (lf 13503584177088541573166) (lf 6493884492663606050824) (lf 13503584177088541573166) (lf 13503584177088541573166)) (node (lf 3293515) (lf 990879886334459936) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1188963496369373188) (lf 116558702215196) (lf 1153042459476738140) (lf 1188963496369373188)) (node (lf 26941055082509) (lf 9150449844055423057960) (lf 26941055082509) (lf 26941055082509)) (node (lf 16510542034) (lf 135798813736968) (lf 16510542034) (lf 16510542034)) (node (lf 1121531563521933496) (lf 1044912086343335948) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10671546503) (lf 138550545711156) (lf 10671546503) (lf 10671546503)) (node (lf 483379) (lf 1008923975818674220) (lf 483379) (lf 483379)) (node (lf 15369789603) (lf 140746078707726) (lf 15369789603) (lf 15369789603)) (node (lf 70926621089857) (lf 1044919782924828686) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 18144022454287) (lf 1080973871933161496) (lf 18144022454287) (lf 18144022454287)) (node (lf 35738222026797) (lf 8412670162993851039802) (lf 35738222026797) (lf 35738222026797)) (node (lf 136904835899593) (lf 98418102747184) (lf 136904835899593) (lf 136904835899593)) (node (lf 3326245) (lf 7231916395095520575514) (lf 3326245) (lf 3326245))) (node (node (lf 8412526040113556504708) (lf 8412724189696705167388) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 141300197744829) (lf 9298194957620464107604) (lf 141300197744829) (lf 141300197744829)) (node (lf 13577380161132323209264) (lf 1062924286097997832) (lf 13577380161132323209264) (lf 13577380161132323209264)) (node (lf 3277151) (lf 8707709969688055742500) (lf 3277151) (lf 3277151)))) (node (node (node (lf 900812294652502150) (lf 123155906297886) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 130304812884133) (lf 9150539916047970631720) (lf 130304812884133) (lf 130304812884133)) (node (lf 1810525) (lf 882803942651101196) (lf 1810525) (lf 1810525)) (node (lf 68727329366109) (lf 6936696424625011425292) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 17044376608787) (lf 126456722931776) (lf 17044376608787) (lf 17044376608787)) (node (lf 9002857885867424759972) (lf 9150422825756193669166) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 130307766132933) (lf 806241101060374560) (lf 130307766132933) (lf 130307766132933)) (node (lf 141303956119745) (lf 990882084149297166) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 35736342749209) (lf 8486258964412544385052) (lf 35736342749209) (lf 35736342749209)) (node (lf 95509714830349899919622172) (lf 1035945574925123648) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 7449960547) (lf 1112510067393658948) (lf 7449960547) (lf 7449960547)) (node (lf 3424565) (lf 8707854079378573721626) (lf 3424565) (lf 3424565))) (node (node (lf 1384489) (lf 9372062967922403770396) (lf 1384489) (lf 1384489)) (node (lf 9445602263833815416992) (lf 9150612004428334268512) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 2056437) (lf 7231844327605877866504) (lf 2056437) (lf 2056437)) (node (lf 3342701) (lf 9445795905419894161444) (lf 3342701) (lf 3342701)))))) (node (node (node (node (node (lf 155653) (lf 3309935) (lf 8707709976285125509168) (lf 155653)) (node (lf 89464347826477860678582308) (lf 8855220868584682405918) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1459221260487139332) (lf 9371981940512506298464) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 2023651) (lf 6493992579054663139336) (lf 2023651) (lf 2023651))) (node (node (lf 147337511141389) (lf 94569274638376) (lf 147337511141389) (lf 147337511141389)) (node (lf 1062952877965025420) (lf 1117010366607327272) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 68725987057693) (lf 1112516660705427468) (lf 68725987057693) (lf 68725987057693)) (node (lf 139105067180253) (lf 720652913575460876) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10404369013426501156891) (lf 1753288) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1515671) (lf 9298023799943902789678) (lf 1515671) (lf 1515671)) (node (lf 134706081079493) (lf 882803943993278496) (lf 134706081079493) (lf 134706081079493)) (node (lf 9482761497348356702400) (lf 846773490995822606) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 123705863954589) (lf 6420241642551826022428) (lf 123705863954589) (lf 123705863954589)) (node (lf 139101174472891) (lf 9371954901322555981888) (lf 139101174472891) (lf 139101174472891)) (node (lf 59930565189677) (lf 107759522054195) (lf 59930565189677) (lf 59930565189677)) (node (lf 3391803) (lf 6493992592248802672672) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630585349) (lf 3539321) (lf 8707746011679214305340) (lf 4630585349)) (node (lf 128105521225897) (lf 9298239963929923944478) (lf 128105521225897) (lf 128105521225897)) (node (lf 127556839309448) (lf 9372026979807314968678) (lf 127556839309448) (lf 127556839309448)) (node (lf 8389566549) (lf 8117414143935113560072) (lf 8389566549) (lf 8389566549))) (node (node (lf 1728659) (lf 116559775957036) (lf 1728659) (lf 1728659)) (node (lf 26941189365801) (lf 9298275998224501112872) (lf 26941189365801) (lf 26941189365801)) (node (lf 8523620443) (lf 90163376324622) (lf 8523620443) (lf 8523620443)) (node (lf 2089087) (lf 7231970430594467725324) (lf 2089087) (lf 2089087))) (node (node (lf 33537319477261) (lf 16644751480) (lf 33537319477261) (lf 33537319477261)) (node (lf 8120705081) (lf 9371954891426951331886) (lf 8120705081) (lf 8120705081)) (node (lf 135255501365414) (lf 846766897885577252) (lf 135255501365414) (lf 135255501365414)) (node (lf 3178765) (lf 107759522054158) (lf 3178765) (lf 3178765))) (node (node (lf 15235063971) (lf 8855220867485170778140) (lf 15235063971) (lf 15235063971)) (node (lf 4362592303) (lf 136353804779640) (lf 4362592303) (lf 4362592303)) (node (lf 1135039063399366828) (lf 1153057309863182440) (lf 1135039063399366828) (lf 1135039063399366828)) (node (lf 3342661) (lf 8560136014899087638560) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1543577607) (lf 3277185) (lf 9445723865418042146884) (lf 1543577607)) (node (lf 3288703013) (lf 9150368779262130241576) (lf 3288703013) (lf 3288703013)) (node (lf 6241820741) (lf 806234502379896840) (lf 6241820741) (lf 6241820741)) (node (lf 974951) (lf 9445777875628221857800) (lf 974951) (lf 974951))) (node (node (lf 954862087519273106) (lf 126455514972206) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 132503030833321) (lf 9298023798844391161900) (lf 132503030833321) (lf 132503030833321)) (node (lf 6510321697) (lf 127550328561678) (lf 6510321697) (lf 6510321697)) (node (lf 70927023808577) (lf 1044912086746726412) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 10805813389) (lf 138553901154406) (lf 10805813389) (lf 10805813389)) (node (lf 94905178124558541550665754) (lf 9371810779537410097204) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 13282196226605860028456) (lf 1112492473865175088) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3293467) (lf 8117288053041151606810) (lf 3293467) (lf 3293467))) (node (node (lf 99517413531813) (lf 1026930676673052700) (lf 99517413531813) (lf 99517413531813)) (node (lf 17114325167) (lf 1135043458961997944) (lf 17114325167) (lf 17114325167)) (node (lf 62129856946225) (lf 8707493781512778776584) (lf 62129856946225) (lf 62129856946225)) (node (lf 3211609) (lf 1153009474127904800) (lf 3211609) (lf 3211609)))) (node (node (node (lf 92919001325703) (lf 131951865233436) (lf 92919001325703) (lf 92919001325703)) (node (lf 33538124849165) (lf 1008916278968844328) (lf 33538124849165) (lf 33538124849165)) (node (lf 6510256153) (lf 135799081385996) (lf 6510256153) (lf 6510256153)) (node (lf 8523833435) (lf 6051225687487578062860) (lf 8523833435) (lf 8523833435))) (node (node (lf 18143619768329) (lf 123157785346106) (lf 18143619768329) (lf 18143619768329)) (node (lf 1466531) (lf 9150611975841031946284) (lf 1466531) (lf 1466531)) (node (lf 59930430971941) (lf 1112485875318915098) (lf 59930430971941) (lf 59930430971941)) (node (lf 141304359002361) (lf 792721498568917006) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 2080595983) (lf 900806797361922076) (lf 2080595983) (lf 2080595983)) (node (lf 33539064438813) (lf 1008923976758198330) (lf 33539064438813) (lf 33539064438813)) (node (lf 136904835670185) (lf 1112510066856788028) (lf 136904835670185) (lf 136904835670185)) (node (lf 3162411) (lf 7231970438291049119770) (lf 3162411) (lf 3162411))) (node (node (lf 6912598055) (lf 8486529180390187106332) (lf 6912598055) (lf 6912598055)) (node (lf 106115557105825) (lf 9372062998708729348180) (lf 106115557105825) (lf 106115557105825)) (node (lf 141303419347121) (lf 6493947543058389352456) (lf 141303419347121) (lf 141303419347121)) (node (lf 3391845) (lf 8707745998485074772004) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 286739) (lf 3457393) (lf 8560172052492199690288) (lf 286739)) (node (lf 92919941079177) (lf 1008916278297755678) (lf 92919941079177) (lf 92919941079177)) (node (lf 116561655931012) (lf 9298276029010826690656) (lf 116561655931012) (lf 116561655931012)) (node (lf 2056403) (lf 8560027915313891016712) (lf 2056403) (lf 2056403))) (node (node (lf 11543879812) (lf 105564391079976) (lf 11543879812) (lf 11543879812)) (node (lf 3288719375) (lf 9150593959243499175976) (lf 3288719375) (lf 3288719375)) (node (lf 12839492374438441861148) (lf 98415686828044) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 141304224653501) (lf 8117306059743079727116) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 837756402579759250) (lf 16107765872) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1564839) (lf 1026930677881012270) (lf 1564839) (lf 1564839)) (node (lf 9003074085041039229124) (lf 1044933530578911264) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3252619) (lf 1062946276330831886) (lf 3252619) (lf 3252619))) (node (node (lf 106113677893785) (lf 7822194192156302082076) (lf 106113677893785) (lf 106113677893785)) (node (lf 106115557138605) (lf 9298239982621621616704) (lf 106115557138605) (lf 106115557138605)) (node (lf 13429788193594314408036) (lf 1153057307447263300) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3309885) (lf 8560027928508030550048) (lf 3309885) (lf 3309885)))) (node (node (node (lf 9463472261) (lf 3391869) (lf 8707854098070271393852) (lf 9463472261)) (node (lf 8560118009301034123428) (lf 8264916056523206393896) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1974473) (lf 9372063014101892137072) (lf 1974473) (lf 1974473)) (node (lf 16980582645) (lf 9445579717244617195528) (lf 16980582645) (lf 16980582645))) (node (node (lf 14295441555) (lf 126455380754476) (lf 14295441555) (lf 14295441555)) (node (lf 62126769446959) (lf 963865989312004140) (lf 62126769446959) (lf 62126769446959)) (node (lf 192420978049054) (lf 98418102239246) (lf 192420978049054) (lf 192420978049054)) (node (lf 140754603163894) (lf 846753703142064140) (lf 140754603163894) (lf 140754603163894))) (node (node (lf 10478020867438799962124) (lf 126458870415456) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 12953526453) (lf 8855473078959908634670) (lf 12953526453) (lf 12953526453)) (node (lf 66527500755045) (lf 1044925280483172388) (lf 66527500755045) (lf 66527500755045)) (node (lf 3293453) (lf 120953661784078) (lf 3293453) (lf 3293453))) (node (node (lf 55528357404707) (lf 7822257242551085383708) (lf 55528357404707) (lf 55528357404707)) (node (lf 8523341883) (lf 1080987069293920352) (lf 8523341883) (lf 8523341883)) (node (lf 69826572574767) (lf 1153051258992459884) (lf 69826572574767) (lf 69826572574767)) (node (lf 3260743) (lf 8117450185926272122912) (lf 3260743) (lf 3260743)))) (node (node (node (lf 188423) (lf 139648178307096) (lf 1062957271581818948) (lf 188423)) (node (lf 4094009381) (lf 7084360464600666636328) (lf 4094009381) (lf 4094009381)) (node (lf 14832804051) (lf 990890333439754248) (lf 14832804051) (lf 14832804051)) (node (lf 2023639) (lf 693631310173945868) (lf 2023639) (lf 2023639))) (node (node (lf 1237015) (lf 139649654702126) (lf 1237015) (lf 1237015)) (node (lf 8855301943827497320616) (lf 1080973873275338796) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 15101304993) (lf 129749620252686) (lf 15101304993) (lf 15101304993)) (node (lf 70926889590897) (lf 1152998479011627020) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 121506840682637) (lf 139654083887216) (lf 121506840682637) (lf 121506840682637)) (node (lf 855787295844221082) (lf 9150449853951027707962) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 132506789404841) (lf 1044931877552939056) (lf 132506789404841) (lf 132506789404841)) (node (lf 3522845) (lf 6493992588950267789338) (lf 3522845) (lf 3522845))) (node (node (lf 99517413499013) (lf 1135017067730141212) (lf 99517413499013) (lf 99517413499013)) (node (lf 70922862567473) (lf 1117010369560117332) (lf 70922862567473) (lf 70922862567473)) (node (lf 70926084186217) (lf 720650709317566472) (lf 70926084186217) (lf 70926084186217)) (node (lf 3244381) (lf 8560081973902582349860) (lf 3244381) (lf 3244381)))) (node (node (node (lf 110511187370117) (lf 92369580261406) (lf 110511187370117) (lf 110511187370117)) (node (lf 103915728511141) (lf 1117002670025932840) (lf 103915728511141) (lf 103915728511141)) (node (lf 189122443116568) (lf 1112477078286237708) (lf 189122443116568) (lf 189122443116568)) (node (lf 17114816699) (lf 8117261023746805940236) (lf 17114816699) (lf 17114816699))) (node (node (lf 88520954929289) (lf 136351925076026) (lf 88520954929289) (lf 88520954929289)) (node (lf 93091568025198314593337380) (lf 9298276000423524368428) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 130307766132963) (lf 990890334647713818) (lf 130307766132963) (lf 130307766132963)) (node (lf 141304358904001) (lf 1044923081459761166) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 87971601793174) (lf 6346436651858344083484) (lf 87971601793174) (lf 87971601793174)) (node (lf 68723839311925) (lf 9298194943326812946490) (lf 68723839311925) (lf 68723839311925)) (node (lf 9150634525732254580904) (lf 1062952878165819452) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3309867) (lf 846761399723458586) (lf 3309867) (lf 3309867))) (node (node (lf 15503532199) (lf 8855473069064303984668) (lf 15503532199) (lf 15503532199)) (node (lf 141300197695665) (lf 1080987070233444448) (lf 141300197695665) (lf 141300197695665)) (node (lf 16175145137) (lf 8559982879317617229832) (lf 16175145137) (lf 16175145137)) (node (lf 3424615) (lf 8707854084876131860516) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 1335429) (lf 3506547) (lf 8560280138883256778800) (lf 1335429)) (node (lf 128104447402121) (lf 8855392005370522796062) (lf 128104447402121) (lf 128104447402121)) (node (lf 2670694) (lf 9298194966416557129828) (lf 2670694) (lf 2670694)) (node (lf 1728691) (lf 6936768480020026228744) (lf 1728691) (lf 1728691))) (node (node (lf 148437156880390) (lf 131952670539816) (lf 148437156880390) (lf 148437156880390)) (node (lf 61026049777679) (lf 8855464068462118993960) (lf 61026049777679) (lf 61026049777679)) (node (lf 123709890928797) (lf 1153057303689166860) (lf 123709890928797) (lf 123709890928797)) (node (lf 139104664395965) (lf 9445471633052583362572) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 102265185853586) (lf 123159530176596) (lf 102265185853586) (lf 102265185853586)) (node (lf 2023591) (lf 1135017068938100782) (lf 2023591) (lf 2023591)) (node (lf 9003074083391570215076) (lf 135800424349728) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3547567) (lf 990895278289027086) (lf 3547567) (lf 3547567))) (node (node (lf 864779649745649816) (lf 8855211860285916020764) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 7084401006900703232156) (lf 9372081002112122585152) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 13429788193594314358828) (lf 120958292443228) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3440961) (lf 7231916398394055458848) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1155205) (lf 3539325) (lf 1044938475025793084) (lf 1155205)) (node (lf 8560118009301034107016) (lf 9371720700947792756776) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 5704933395) (lf 16576790579) (lf 5704933395) (lf 5704933395)) (node (lf 16980549861) (lf 882780301137838088) (lf 16980549861) (lf 16980549861))) (node (node (lf 14295474329) (lf 139649520484396) (lf 14295474329) (lf 14295474329)) (node (lf 11216124826914795126824) (lf 7084360466799689891884) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1843297) (lf 135802302988302) (lf 1843297) (lf 1843297)) (node (lf 140204511772862) (lf 8707745985290935238668) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 103914654638235) (lf 139653010145376) (lf 103914654638235) (lf 103914654638235)) (node (lf 12953526441) (lf 9298276001523035996206) (lf 12953526441) (lf 12953526441)) (node (lf 66527500754985) (lf 1112518861339328548) (lf 66527500754985) (lf 66527500754985)) (node (lf 3244303) (lf 1153049056546455566) (lf 3244303) (lf 3244303))) (node (node (lf 88253503491431971867082756) (lf 9150422815860589019164) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12953575611) (lf 1035953272043389028) (lf 12953575611) (lf 12953575611)) (node (lf 69826438291503) (lf 5682227753418909384712) (lf 69826438291503) (lf 69826438291503)) (node (lf 3195211) (lf 9445615759235775758368) (lf 3195211) (lf 3195211)))) (node (node (node (lf 91269532549255) (lf 95667980976156) (lf 1044956067211837532) (lf 91269532549255)) (node (lf 7315365933) (lf 7822257249148155150376) (lf 7315365933) (lf 7315365933)) (node (lf 16443482325) (lf 1112518859460280328) (lf 16443482325) (lf 16443482325)) (node (lf 1153058410315284712) (lf 846753699786244108) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14429659287) (lf 126455917625396) (lf 14429659287) (lf 14429659287)) (node (lf 1080969475564863656) (lf 9150539918246993887276) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 6913040483) (lf 7382392846) (lf 6913040483) (lf 6913040483)) (node (lf 70926889525313) (lf 846761396367736846) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 14832607389) (lf 6862900447727854010392) (lf 14832607389) (lf 14832607389)) (node (lf 1126004372998078618) (lf 117661167468602) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 136905372803301) (lf 1062947930162167856) (lf 136905372803301) (lf 136905372803301)) (node (lf 3195173) (lf 8560027925209495666714) (lf 3195173) (lf 3195173))) (node (node (lf 8412526040113757855906) (lf 9298113862040845713436) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 96718788228421268019740704) (lf 9298185950421209350228) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 13577380161132323242088) (lf 882780298318823432) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3162463) (lf 7231970443788607258660) (lf 3162463) (lf 3162463)))) (node (node (node (lf 900803497552822404) (lf 13423067166) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 130304812916909) (lf 8265096200508301541416) (lf 130304812916909) (lf 130304812916909)) (node (lf 761947) (lf 1112485874379390988) (lf 761947) (lf 761947)) (node (lf 70926889492573) (lf 9445426597056309575692) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 101715631349897) (lf 14362869824) (lf 101715631349897) (lf 101715631349897)) (node (lf 12416622757) (lf 9150395804158429397038) (lf 12416622757) (lf 12416622757)) (node (lf 130307497681061) (lf 806234503990509600) (lf 130307497681061) (lf 130307497681061)) (node (lf 141304224686273) (lf 792723697592205326) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 104464276209814) (lf 7822176177757792567324) (lf 104464276209814) (lf 104464276209814)) (node (lf 68723570745373) (lf 117661167517760) (lf 68723570745373) (lf 68723570745373)) (node (lf 7315742819) (lf 103366106398780) (lf 7315742819) (lf 7315742819)) (node (lf 3244337) (lf 8707745992987516633114) (lf 3244337) (lf 3244337))) (node (node (lf 15503581351) (lf 9298239962830412316700) (lf 15503581351) (lf 15503581351)) (node (lf 9445602264933595545760) (lf 1117019165787357286) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 958563) (lf 6051252706886319079432) (lf 958563) (lf 958563)) (node (lf 3244397) (lf 1044925280886259748) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 89070240841860) (lf 3408249) (lf 8707908134668730171440) (lf 89070240841860)) (node (lf 101716168319113) (lf 1080981568917209118) (lf 101716168319113) (lf 101716168319113)) (node (lf 15638012101) (lf 9372063007504822370404) (lf 15638012101) (lf 15638012101)) (node (lf 8121131109) (lf 8707655911099364409352) (lf 8121131109) (lf 8121131109))) (node (node (lf 1812127763) (lf 95669054717996) (lf 1812127763) (lf 1812127763)) (node (lf 12752126127) (lf 9298194933431208296488) (lf 12752126127) (lf 12752126127)) (node (lf 123160135106716) (lf 87964353036302) (lf 123160135106716) (lf 123160135106716)) (node (lf 9445872513900345000124) (lf 8560081960708442816524) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 51129505521691) (lf 138552693194836) (lf 51129505521691) (lf 51129505521691)) (node (lf 4362543157) (lf 1026938374462406702) (lf 4362543157) (lf 4362543157)) (node (lf 108203214782563847118798886) (lf 792723702357032996) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3227913) (lf 1153024867290284046) (lf 3227913) (lf 3227913))) (node (node (lf 1008911880453062808) (lf 6862972507520915324956) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 9298010295745849426076) (lf 1135023667752697940) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 138554573168868) (lf 135805256188008) (lf 138554573168868) (lf 138554573168868)) (node (lf 3195205) (lf 792721502729797664) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1613957) (lf 3441023) (lf 1153024867290693692) (lf 1613957)) (node (lf 1342130966160048162) (lf 7822203205952626606120) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 117661972979858) (lf 74774776758280) (lf 117661972979858) (lf 117661972979858)) (node (lf 16443547829) (lf 990866692194926600) (lf 16443547829) (lf 16443547829))) (node (node (lf 14295474309) (lf 13423198254) (lf 14295474309) (lf 14295474309)) (node (lf 106114751783085) (lf 9150422824656682041388) (lf 106114751783085) (lf 106114751783085)) (node (lf 1056865) (lf 135802839924750) (lf 1056865) (lf 1056865)) (node (lf 70927023841377) (lf 8707854071681992327180) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 14832345243) (lf 138553766936676) (lf 14832345243) (lf 14832345243)) (node (lf 16711622825) (lf 9297996781644673400884) (lf 16711622825) (lf 16711622825)) (node (lf 66528037642281) (lf 1153019921904435236) (lf 66528037642281) (lf 66528037642281)) (node (lf 3358995) (lf 6051252716781923729434) (lf 3358995) (lf 3358995))) (node (node (lf 99517145063587) (lf 9371810766343270563868) (lf 99517145063587) (lf 99517145063587)) (node (lf 12819325103) (lf 1117019164847833190) (lf 12819325103) (lf 12819325103)) (node (lf 13503584177088541540398) (lf 6936606350433440595976) (lf 13503584177088541540398) (lf 13503584177088541540398)) (node (lf 3342667) (lf 9445723845626832846880) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1188972292462395396) (lf 14362574876) (lf 9445795942803289505896) (lf 1188972292462395396)) (node (lf 59926672416805) (lf 9298023796645367906344) (lf 59926672416805) (lf 59926672416805)) (node (lf 135254360342678) (lf 1153019920025387016) (lf 135254360342678) (lf 135254360342678)) (node (lf 1153058410315186360) (lf 1062926485121253388) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 14429708439) (lf 139650057355316) (lf 14429708439) (lf 14429708439)) (node (lf 417827) (lf 1144031964640034860) (lf 417827) (lf 417827)) (node (lf 15504007331) (lf 140749501890574) (lf 15504007331) (lf 15504007331)) (node (lf 70926620958785) (lf 1062934181702746126) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 2214846491) (lf 963886878691065880) (lf 2214846491) (lf 2214846491)) (node (lf 68723839311931) (lf 8486457139288823463994) (lf 68723839311931) (lf 68723839311931)) (node (lf 136904835899561) (lf 135801498091568) (lf 136904835899561) (lf 136904835899561)) (node (lf 3375401) (lf 8117360110635189665818) (lf 3375401) (lf 3375401))) (node (node (lf 8412526040113757855876) (lf 8855446047466539712540) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 106115691323553) (lf 9150666041026793046100) (lf 106115691323553) (lf 106115691323553)) (node (lf 141303419347177) (lf 74774172778504) (lf 141303419347177) (lf 141303419347177)) (node (lf 3293535) (lf 846766897281597476) (lf 3293535) (lf 3293535)))) (node (node (node (lf 900812294652502148) (lf 131951999451166) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 130303739076749) (lf 9298113868637915480104) (lf 130303739076749) (lf 130303739076749)) (node (lf 51133398294557) (lf 1112496869495832588) (lf 51133398294557) (lf 51133398294557)) (node (lf 68726792364093) (lf 7231844329804901122060) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 32437673631771) (lf 131954281152576) (lf 32437673631771) (lf 32437673631771)) (node (lf 93696104730989123072213014) (lf 9297996778346138517550) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 130307766132901) (lf 846764694902824992) (lf 130307766132901) (lf 130307766132901)) (node (lf 141303419248833) (lf 1044925280483049486) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 10625612834976808796184) (lf 8855193845887406506012) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 95509714816837451367415836) (lf 8412724209487914467392) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 8255299691) (lf 1044942877702815812) (lf 8255299691) (lf 8255299691)) (node (lf 3473717) (lf 990876587799576602) (lf 3473717) (lf 3473717))) (node (node (lf 26940786647049) (lf 9372080982320913285148) (lf 26940786647049) (lf 26940786647049)) (node (lf 1613893) (lf 9298185957018279116896) (lf 1613893) (lf 1613893)) (node (lf 2007267) (lf 8117288043145546956808) (lf 2007267) (lf 2007267)) (node (lf 3162479) (lf 1153011673151160356) (lf 3162479) (lf 3162479)))))) (node (node (node (node (node (lf 286725) (lf 3342703) (lf 846773494351364144) (lf 286725)) (node (lf 89464347826474012186542088) (lf 9297942726354516951070) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 125908377215173) (lf 9150666047623862812768) (lf 125908377215173) (lf 125908377215173)) (node (lf 2023635) (lf 6936714436824497684488) (lf 2023635) (lf 2023635))) (node (node (lf 1206988891270258692) (lf 95668786282536) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 1062952877763625100) (lf 8412724196293774934056) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 68725718556701) (lf 1062947927746248716) (lf 68725718556701) (lf 68725718556701)) (node (lf 139105067180221) (lf 6493992581253686394892) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10404369013426366930962) (lf 15034024032) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 1564851) (lf 954873083842953262) (lf 1564851) (lf 1564851)) (node (lf 134706081079461) (lf 1112496870838009888) (lf 134706081079461) (lf 134706081079461)) (node (lf 3162371) (lf 882802288551657486) (lf 3162371) (lf 3162371))) (node (node (lf 106113677910169) (lf 6641602571436743295004) (lf 106113677910169) (lf 106113677910169)) (node (lf 103916399665325) (lf 9298185939426093072448) (lf 103916399665325) (lf 103916399665325)) (node (lf 68727060930661) (lf 107764152909892) (lf 68727060930661) (lf 68727060930661)) (node (lf 3522875) (lf 6936714450018637217824) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2483134469) (lf 3187075) (lf 882808888440160316) (lf 2483134469)) (node (lf 128104984289417) (lf 9372080983420424912926) (lf 128104984289417) (lf 128104984289417)) (node (lf 876635) (lf 9298276032309361573990) (lf 876635) (lf 876635)) (node (lf 8389566517) (lf 8560136001704948105224) (lf 8389566517) (lf 8389566517))) (node (node (lf 10403111059) (lf 14362705964) (lf 10403111059) (lf 10403111059)) (node (lf 62125695688749) (lf 9372062974519473537064) (lf 62125695688749) (lf 62125695688749)) (node (lf 6510305311) (lf 98417296834574) (lf 6510305311) (lf 6510305311)) (node (lf 8658083951) (lf 8117414146134136815628) (lf 8658083951) (lf 8658083951))) (node (node (lf 51129505521677) (lf 16913186940) (lf 51129505521677) (lf 51129505521677)) (node (lf 3825541145) (lf 8486529190285791756334) (lf 3825541145) (lf 3825541145)) (node (lf 135255434215590) (lf 882803944261713956) (lf 135255434215590) (lf 135255434215590)) (node (lf 3195149) (lf 1153029265336860686) (lf 3195149) (lf 3195149))) (node (node (lf 15235080355) (lf 9150368772665060474908) (lf 15235080355) (lf 15235080355)) (node (lf 8523358271) (lf 138552828035196) (lf 8523358271) (lf 8523358271)) (node (lf 69826572574827) (lf 129749754937395) (lf 69826572574827) (lf 69826572574827)) (node (lf 3162439) (lf 8707709967489032486944) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2617319431) (lf 3309953) (lf 8707908145663846449220) (lf 2617319431)) (node (lf 4094042157) (lf 9297942731852075089960) (lf 4094042157) (lf 4094042157)) (node (lf 7852499029) (lf 806241099449761800) (lf 7852499029) (lf 7852499029)) (node (lf 2040055) (lf 1062924286232985608) (lf 2040055) (lf 2040055))) (node (node (lf 954862087250788484) (lf 131953073193006) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 132504104607917) (lf 117661167353900) (lf 132504104607917) (lf 132504104607917)) (node (lf 70925010313249) (lf 127555362160654) (lf 70925010313249) (lf 70925010313249)) (node (lf 70927023743073) (lf 9445777877827245113356) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 12684894365) (lf 139653412798566) (lf 12684894365) (lf 12684894365)) (node (lf 105016045559963) (lf 1008923976355545140) (lf 105016045559963) (lf 105016045559963)) (node (lf 136904835916005) (lf 882803945067020336) (lf 136904835916005) (lf 136904835916005)) (node (lf 3326235) (lf 8560009910810986151962) (lf 3326235) (lf 3326235))) (node (node (lf 95119098552453) (lf 1035937875927810076) (lf 95119098552453) (lf 95119098552453)) (node (lf 17114325151) (lf 1144050658216755320) (lf 17114325151) (lf 17114325151)) (node (lf 70926084202601) (lf 630578722004631560) (lf 70926084202601) (lf 70926084202601)) (node (lf 3277145) (lf 6936768495413189017636) (lf 3277145) (lf 3277145)))) (node (node (node (lf 110511187370119) (lf 136349911810076) (lf 110511187370119) (lf 110511187370119)) (node (lf 59927477723173) (lf 1026930677478359080) (lf 59927477723173) (lf 59927477723173)) (node (lf 8120868889) (lf 806229005090111500) (lf 8120868889) (lf 8120868889)) (node (lf 8523833403) (lf 6493947545257412608012) (lf 8523833403) (lf 8523833403))) (node (node (lf 2214797321) (lf 125356808634426) (lf 2214797321) (lf 2214797321)) (node (lf 1466515) (lf 9371972904725949218860) (lf 1466515) (lf 1466515)) (node (lf 57731139018789) (lf 846775146571595802) (lf 57731139018789) (lf 57731139018789)) (node (lf 141304359002337) (lf 846764694902669326) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 88521357615255) (lf 963857192145109020) (lf 88521357615255) (lf 88521357615255)) (node (lf 68723570860077) (lf 9298167921729048674362) (lf 68723570860077) (lf 68723570860077)) (node (lf 9150666052579048063176) (lf 1044938479656304700) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3195179) (lf 8117414153830718210074) (lf 3195179) (lf 3195179))) (node (node (lf 11342766243) (lf 9150611967044938924060) (lf 11342766243) (lf 11342766243)) (node (lf 141300197728433) (lf 9372081013107238862932) (lf 141300197728433) (lf 141300197728433)) (node (lf 16175177905) (lf 6936669400828223897608) (lf 16175177905) (lf 16175177905)) (node (lf 3457381) (lf 882795694300626980) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 1161947396767268868) (lf 3482023) (lf 8707746005082144538672) (lf 1161947396767268868)) (node (lf 128104447402149) (lf 1035937876062027806) (lf 128104447402149) (lf 128104447402149)) (node (lf 125357748953220) (lf 9372063005305799114848) (lf 125357748953220) (lf 125357748953220)) (node (lf 2056371) (lf 8707601867903835865096) (lf 2056371) (lf 2056371))) (node (node (lf 11544002701) (lf 13423149096) (lf 11544002701) (lf 11544002701)) (node (lf 7449485359) (lf 9298167911833444024360) (lf 7449485359) (lf 7449485359)) (node (lf 12839492372788973043740) (lf 76973800800268) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 141304224522429) (lf 8560027917512914272268) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 86871888846994) (lf 16644636792) (lf 86871888846994) (lf 86871888846994)) (node (lf 1564823) (lf 1035937877135769646) (lf 1564823) (lf 1564823)) (node (lf 9003074085041039229092) (lf 1112516662047604768) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3293443) (lf 96764405612558) (lf 3293443) (lf 3293443))) (node (node (lf 123705863938201) (lf 8264916049926136627228) (lf 123705863938201) (lf 123705863938201)) (node (lf 106115557138589) (lf 9372026958916594040896) (lf 106115557138589) (lf 106115557138589)) (node (lf 13429734148749317144620) (lf 1044956071842349148) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3350935) (lf 8707601881097975398432) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1122437) (lf 3416479) (lf 990895279497248828) (lf 1122437)) (node (lf 8560081976655523119240) (lf 8412490009113151242280) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1974497) (lf 9372081028500401651824) (lf 1974497) (lf 1974497)) (node (lf 16712114405) (lf 8117450172732132589576) (lf 16712114405) (lf 16712114405))) (node (node (lf 12147990675) (lf 131952938975276) (lf 12147990675) (lf 12147990675)) (node (lf 35737416605737) (lf 8412499018511429255212) (lf 35737416605737) (lf 35737416605737)) (node (lf 1576329145255411742) (lf 96765009592334) (lf 1576329145255411742) (lf 1576329145255411742)) (node (lf 1153061709118619838) (lf 9445579719443640451084) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 10478164998020239958042) (lf 131956428636256) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 12416622761) (lf 9150620984139798331438) (lf 12416622761) (lf 12416622761)) (node (lf 57731273498665) (lf 1044933530847346724) (lf 57731273498665) (lf 57731273498665)) (node (lf 3326221) (lf 1153042459476590606) (lf 3326221) (lf 3326221))) (node (node (lf 55528357437477) (lf 8264979100320919928860) (lf 55528357437477) (lf 55528357437477)) (node (lf 4228243487) (lf 1117015866312949856) (lf 4228243487) (lf 4228243487)) (node (lf 69826438324327) (lf 140746079191091) (lf 69826438324327) (lf 69826438324327)) (node (lf 3293511) (lf 8560172043696106668064) (lf 3293511) (lf 3293511)))) (node (node (node (lf 319495) (lf 86871887822876) (lf 9445795923012080205892) (lf 319495)) (node (lf 3020201997) (lf 9297969753449839362088) (lf 3020201997) (lf 3020201997)) (node (lf 14295916741) (lf 1044933528968298504) (lf 14295916741) (lf 14295916741)) (node (lf 2039929) (lf 720652908340822028) (lf 2039929) (lf 2039929))) (node (node (lf 2080579607) (lf 102266661453876) (lf 2080579607) (lf 2080579607)) (node (lf 1080961229026328744) (lf 1117002670294368300) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 141302345474209) (lf 129754385448974) (lf 141302345474209) (lf 141302345474209)) (node (lf 70926889590881) (lf 720660604922314766) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 121508719763613) (lf 138555109113976) (lf 121508719763613) (lf 121508719763613)) (node (lf 1126004373065261234) (lf 9298023806540972556346) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 136904835915977) (lf 1044933531652653104) (lf 136904835915977) (lf 136904835915977)) (node (lf 3178785) (lf 6936714446720102334490) (lf 3178785) (lf 3178785))) (node (node (lf 125906229502117) (lf 1144024266984898588) (lf 125906229502117) (lf 125906229502117)) (node (lf 70922862567457) (lf 1144031967324389460) (lf 70922862567457) (lf 70922862567457)) (node (lf 62129722695729) (lf 738665108095483912) (lf 62129722695729) (lf 62129722695729)) (node (lf 3277149) (lf 8707655926492527198244) (lf 3277149) (lf 3277149)))) (node (node (node (lf 110512261111941) (lf 94568603549726) (lf 110512261111941) (lf 110512261111941)) (node (lf 97318390243469) (lf 1135017068535447592) (lf 97318390243469) (lf 97318390243469)) (node (lf 1549304248956256280) (lf 806234502648332300) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 139654890217658) (lf 8559982881516640485388) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 10805780617) (lf 138550948364346) (lf 10805780617) (lf 10805780617)) (node (lf 11363716799950966136882) (lf 9372080991117006307372) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 128108474425541) (lf 1112510064575086618) (lf 128108474425541) (lf 128108474425541)) (node (lf 141304358772929) (lf 1062937480237678606) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 855771900802187414) (lf 6420223628153316507676) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 35738221912093) (lf 9298239979323086733370) (lf 35738221912093) (lf 35738221912093)) (node (lf 9150666052579047833768) (lf 1062952874139287612) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3326251) (lf 9445579727140221845530) (lf 3326251) (lf 3326251))) (node (node (lf 11745419427) (lf 9150620974244193681436) (lf 11745419427) (lf 11745419427)) (node (lf 141300197630113) (lf 1117015867252473952) (lf 141300197630113) (lf 141300197630113)) (node (lf 17248952497) (lf 8707556831907562078216) (lf 17248952497) (lf 17248952497)) (node (lf 3309929) (lf 990882085357715492) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1204359) (lf 3539315) (lf 8707854091473201627184) (lf 1204359)) (node (lf 101716705222821) (lf 9150539910550412492830) (lf 101716705222821) (lf 101716705222821)) (node (lf 2670598) (lf 9371981942711529554020) (lf 2670598) (lf 2670598)) (node (lf 9224480056518695862450) (lf 7231916385199915925512) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 148437157003279) (lf 136350717116456) (lf 148437157003279) (lf 148437157003279)) (node (lf 104465417232550) (lf 9150611973642008690728) (lf 104465417232550) (lf 104465417232550)) (node (lf 139103322218653) (lf 84665818103822) (lf 139103322218653) (lf 139103322218653)) (node (lf 139104127525053) (lf 6936768482219049484300) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1286173) (lf 125358553464916) (lf 1286173) (lf 1286173)) (node (lf 2023575) (lf 8855392014166615818286) (lf 2023575) (lf 2023575)) (node (lf 9003074085041038983332) (lf 1153019921635999776) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3383707) (lf 1044938474622779406) (lf 3383707) (lf 3383707))) (node (node (lf 1008894837821505688) (lf 9150359765465805717532) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 9298023808194401697964) (lf 1008922878186094676) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 139104396091621) (lf 1062977067421630568) (lf 139104396091621) (lf 139104396091621)) (node (lf 3522881) (lf 8117360113933724549152) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11074117765) (lf 3359103) (lf 9445777904215524180028) (lf 11074117765)) (node (lf 3959808045) (lf 6641611585233067819048) (lf 3959808045) (lf 3959808045)) (node (lf 1522266157712302098) (lf 806221308240166920) (lf 1522266157712302098) (lf 1522266157712302098)) (node (lf 16980549845) (lf 9445615746041636225032) (lf 16980549845) (lf 16980549845))) (node (node (lf 12147957893) (lf 98967723868206) (lf 12147957893) (lf 12147957893)) (node (lf 11216124835161333678124) (lf 9297969755648862617644) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 794717) (lf 107756703342606) (lf 794717) (lf 794717)) (node (lf 2105473) (lf 882782500161093644) (lf 2105473) (lf 2105473))) (node (node (lf 121506840682651) (lf 126459138850916) (lf 121506840682651) (lf 121506840682651)) (node (lf 12953526425) (lf 9372080992216517935150) (lf 12953526425) (lf 12953526425)) (node (lf 66528037642341) (lf 90167335870500) (lf 66528037642341) (lf 66528037642341)) (node (lf 3260687) (lf 129749754937358) (lf 3260687) (lf 3260687))) (node (node (lf 88255274378863047984037892) (lf 9297996768450533867548) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953575599) (lf 1080989268317175908) (lf 12953575599) (lf 12953575599)) (node (lf 13503584177088541573222) (lf 5903588682303826657288) (lf 13503584177088541573222) (lf 13503584177088541573222)) (node (lf 3244363) (lf 8560280130087163756576) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1122313) (lf 105563585773596) (lf 9445777921807710224476) (lf 1122313)) (node (lf 7315234829) (lf 9297996775047603634216) (lf 7315234829) (lf 7315234829)) (node (lf 16443416773) (lf 74774173081608) (lf 16443416773) (lf 16443416773)) (node (lf 9445854497302812360888) (lf 882782497342078988) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10671546515) (lf 131953475846196) (lf 10671546515) (lf 10671546515)) (node (lf 1466419) (lf 9298113870836938735660) (lf 1466419) (lf 1466419)) (node (lf 7181492323) (lf 12013387790) (lf 7181492323) (lf 7181492323)) (node (lf 70926889394241) (lf 882790193923571726) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 121508719730829) (lf 8264898033328603856920) (lf 121508719730829) (lf 121508719730829)) (node (lf 1548349) (lf 1035937877941076026) (lf 1548349) (lf 1548349)) (node (lf 132506789388489) (lf 1112518862144634928) (lf 132506789388489) (lf 132506789388489)) (node (lf 3227941) (lf 8707601877799440515098) (lf 3227941) (lf 3227941))) (node (node (lf 8412490009117514285188) (lf 1008923974744932380) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 106115691421873) (lf 8855473099850629562452) (lf 106115691421873) (lf 106115691421873)) (node (lf 111225898279995991999184944) (lf 990866690986328072) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (node (lf 3211615) (lf 8117414159328276348964) (lf 3211615) (lf 3211615)))) (node (node (node (lf 900812293645844612) (lf 116558836432926) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 130304007577741) (lf 8486457129393218813992) (lf 130304007577741) (lf 130304007577741)) (node (lf 6241869851) (lf 846775145632071692) (lf 6241869851) (lf 6241869851)) (node (lf 70926889492541) (lf 6051252709085342334988) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 828750302635278472) (lf 123158187999296) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12685058213) (lf 9297969756748374245422) (lf 12685058213) (lf 12685058213)) (node (lf 125909316706469) (lf 738678307805233184) (lf 125909316706469) (lf 125909316706469)) (node (lf 141304224555201) (lf 846766893925957646) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 1318945) (lf 8264898035527627112476) (lf 1318945) (lf 1318945)) (node (lf 95507501207548606221221916) (lf 1080973874617516096) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 8255283307) (lf 1153057306910392380) (lf 8255283307) (lf 8255283307)) (node (lf 3309873) (lf 882790196742488090) (lf 3309873) (lf 3309873))) (node (node (lf 15503515783) (lf 9372026939125384740892) (lf 15503515783) (lf 15503515783)) (node (lf 9445602264933595480224) (lf 1144052858179534972) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 111830139851395718072385586) (lf 6493974564656153624584) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 3260781) (lf 9445777891021384646692) (lf 3260781) (lf 3260781))))) (node (node (node (node (lf 1089541) (lf 3424633) (lf 1044931877956026416) (lf 1089541)) (node (lf 128105521160357) (lf 1144031963700510750) (lf 128105521160357) (lf 128105521160357)) (node (lf 13490495625) (lf 9372081021903331885156) (lf 13490495625) (lf 13490495625)) (node (lf 8121131093) (lf 792708308590264328) (lf 8121131093) (lf 8121131093))) (node (node (lf 10109185075051814371347) (lf 98967589650476) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 104465417232550) (lf 9371981909726180720680) (lf 104465417232550) (lf 104465417232550)) (node (lf 138553499295900) (lf 98417028366350) (lf 138553499295900) (lf 138553499295900)) (node (lf 9445872513899808129212) (lf 8707655913298387664908) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 33537051025421) (lf 139652204838996) (lf 33537051025421) (lf 33537051025421)) (node (lf 3825639465) (lf 8855446057362144362542) (lf 3825639465) (lf 3825639465)) (node (lf 135255501365474) (lf 1112485875990003748) (lf 135255501365474) (lf 135255501365474)) (node (lf 3260681) (lf 990899676335603726) (lf 3260681) (lf 3260681))) (node (node (lf 1335331) (lf 7084333436405832597532) (lf 1335331) (lf 1335331)) (node (lf 9298023808193998979228) (lf 123159665246304) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 131957302001836) (lf 1153049056546455603) (lf 131957302001836) (lf 131957302001836)) (node (lf 3227973) (lf 9445525687243228184608) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13221798021) (lf 3473791) (lf 8560280149878373056580) (lf 13221798021)) (node (lf 1342130966965370924) (lf 8264925063722461151272) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1744981) (lf 135798812950536) (lf 1744981) (lf 1744981)) (node (lf 16443416757) (lf 9445723832432693313544) (lf 16443416757) (lf 16443416757))) (node (node (lf 14295670941) (lf 14362722350) (lf 14295670941) (lf 14295670941)) (node (lf 132503030849709) (lf 9297996777246626889772) (lf 132503030849709) (lf 132503030849709)) (node (lf 794657) (lf 120952453488654) (lf 794657) (lf 794657)) (node (lf 70927023841345) (lf 990868891218182156) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 103914386186381) (lf 139653278580836) (lf 103914386186381) (lf 103914386186381)) (node (lf 16711622809) (lf 8265006135112823734324) (lf 16711622809) (lf 16711622809)) (node (lf 13282196226605860044900) (lf 1153011673151234084) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3162395) (lf 6493974574551758274586) (lf 3162395) (lf 3162395))) (node (node (lf 125905424130211) (lf 954873082634993692) (lf 125905424130211) (lf 125905424130211)) (node (lf 12819325087) (lf 1117024662405972080) (lf 12819325087) (lf 12819325087)) (node (lf 1974385) (lf 7231754255613330292744) (lf 1974385) (lf 1974385)) (node (lf 3162451) (lf 8707908125872637149216) (lf 3162451) (lf 3162451)))) (node (node (node (lf 9740061028098481635332) (lf 123155772080156) (lf 1153049056546504808) (lf 9740061028098481635332)) (node (lf 33538393350157) (lf 9371810772940340330536) (lf 33538393350157) (lf 33538393350157)) (node (lf 135254360342678) (lf 76969236611084) (lf 135254360342678) (lf 135254360342678)) (node (lf 2056315) (lf 76973196034060) (lf 2056315) (lf 2056315))) (node (node (lf 14429642887) (lf 105565599039546) (lf 14429642887) (lf 14429642887)) (node (lf 417811) (lf 9150593961442522431532) (lf 417811) (lf 417811)) (node (lf 126459139874978) (lf 806232304564568090) (lf 126459139874978) (lf 126459139874978)) (node (lf 70926084087873) (lf 84669777526798) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 2214846487) (lf 1008923974476496920) (lf 2214846487) (lf 2214846487)) (node (lf 33539064504365) (lf 8855392020763685584954) (lf 33539064504365) (lf 33539064504365)) (node (lf 136905372803273) (lf 882808893070671932) (lf 136905372803273) (lf 136905372803273)) (node (lf 3424553) (lf 8560081968405024210970) (lf 3424553) (lf 3424553))) (node (node (lf 1368103) (lf 9150593952646429409308) (lf 1368103) (lf 1368103)) (node (lf 141300197744817) (lf 9298239993616737894484) (lf 141300197744817) (lf 141300197744817)) (node (lf 16175177961) (lf 1152996279987585032) (lf 16175177961) (lf 16175177961)) (node (lf 3318163) (lf 9445579732637779984420) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1155085) (lf 136350046027806) (lf 1155085) (lf 1155085)) (node (lf 130304812884109) (lf 9371900844932887904296) (lf 130304812884109) (lf 130304812884109)) (node (lf 68725718605853) (lf 990890333708189708) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852675792889672658419772) (lf 8117288045344570212364) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 50029859676187) (lf 136352327729216) (lf 50029859676187) (lf 50029859676187)) (node (lf 1515699) (lf 900825490267832366) (lf 1515699) (lf 1515699)) (node (lf 134705812644037) (lf 846775146974248992) (lf 134705812644037) (lf 134705812644037)) (node (lf 9482770506747171700960) (lf 1062939679260966926) (lf 9482770506747171700960) (lf 9482770506747171700960))) (node (node (lf 10625756950164884652056) (lf 9150341751067296202780) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 95509714830349899516968988) (lf 8855446067257749012544) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 909419) (lf 1112516664463523908) (lf 909419) (lf 909419)) (node (lf 3359031) (lf 8707908122574102265882) (lf 3359031) (lf 3359031))) (node (node (lf 57727649128485) (lf 7822176178857304195102) (lf 57727649128485) (lf 57727649128485)) (node (lf 178127595274309) (lf 8855473106447699329120) (lf 178127595274309) (lf 178127595274309)) (node (lf 2007251) (lf 8560009900915381501960) (lf 2007251) (lf 2007251)) (node (lf 3211631) (lf 7231970450385677025328) (lf 3211631) (lf 3211631)))))) (node (node (node (node (node (lf 155655) (lf 3375473) (lf 9445579739234849751088) (lf 155655)) (node (lf 89464347826477860678582280) (lf 9371729702649489375262) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 125907571875973) (lf 9298240000213807661152) (lf 125907571875973) (lf 125907571875973)) (node (lf 2023603) (lf 7231862342004387381256) (lf 2023603) (lf 2023603))) (node (node (lf 94568470126724) (lf 98967321215016) (lf 94568470126724) (lf 94568470126724)) (node (lf 8707709976289488437388) (lf 8486511172588747358248) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12839492374438441861204) (lf 1112518859728715788) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 139105067049149) (lf 6936714439023520940044) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 10404369013426501148690) (lf 15302459492) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 1466535) (lf 117661167370286) (lf 1466535) (lf 1466535)) (node (lf 130307497435301) (lf 990890335050367008) (lf 130307497435301) (lf 130307497435301)) (node (lf 3195139) (lf 990888681219162126) (lf 3195139) (lf 3195139))) (node (node (lf 123705863954585) (lf 6862963500321660567580) (lf 123705863954585) (lf 123705863954585)) (node (lf 139100906021045) (lf 9371981922920320254016) (lf 139100906021045) (lf 139100906021045)) (node (lf 68727060930605) (lf 135802840268868) (lf 68727060930605) (lf 68727060930605)) (node (lf 3178813) (lf 7231862355198526914592) (lf 3178813) (lf 3178813)))) (node (node (node (lf 4630618117) (lf 3219847) (lf 9445615774628938547260) (lf 4630618117)) (node (lf 128105521160329) (lf 900814494748737576) (lf 128105521160329) (lf 128105521160329)) (node (lf 22146793562) (lf 9372081023002843512934) (lf 22146793562) (lf 22146793562)) (node (lf 7852564565) (lf 8707709954294892953608) (lf 7852564565) (lf 7852564565))) (node (node (lf 10537345171) (lf 123156845821996) (lf 10537345171) (lf 10537345171)) (node (lf 35737416622121) (lf 9372080988917983051816) (lf 35737416622121) (lf 35737416622121)) (node (lf 8523620383) (lf 90167939727374) (lf 8523620383) (lf 8523620383)) (node (lf 115457138711704186634747966) (lf 8560136003903971360780) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 51131384602653) (lf 17047404670) (lf 51131384602653) (lf 51131384602653)) (node (lf 8120639529) (lf 9150611976940543574062) (lf 8120639529) (lf 8120639529)) (node (lf 1908841) (lf 1112496871106445348) (lf 1908841) (lf 1908841)) (node (lf 3244301) (lf 1044956066809085966) (lf 3244301) (lf 3244301))) (node (node (lf 1017911383462019235) (lf 9297942725255005323292) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 4228341807) (lf 139652339662974) (lf 4228341807) (lf 4228341807)) (node (lf 69826572574823) (lf 129754385465452) (lf 69826572574823) (lf 69826572574823)) (node (lf 3211591) (lf 846764698258341920) (lf 3211591) (lf 3211591)))) (node (node (node (lf 73735) (lf 13423018008) (lf 1044942873072304196) (lf 73735)) (node (lf 3288702989) (lf 9371729708147047514152) (lf 3288702989) (lf 3288702989)) (node (lf 7852433477) (lf 846775145363636232) (lf 7852433477) (lf 7852433477)) (node (lf 2089207) (lf 9445795890026731372552) (lf 2089207) (lf 2089207))) (node (node (lf 954862087519223940) (lf 136351119769646) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 132504104607913) (lf 1026930677746794540) (lf 132504104607913) (lf 132504104607913)) (node (lf 8657838113) (lf 127551335628814) (lf 8657838113) (lf 8657838113)) (node (lf 70927023743041) (lf 1062926485256241164) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 14832378013) (lf 136355548954736) (lf 14832378013) (lf 14832378013)) (node (lf 138001528627387) (lf 9298167918430513791028) (lf 138001528627387) (lf 138001528627387)) (node (lf 128108608659625) (lf 1112496871911751728) (lf 128108608659625) (lf 128108608659625)) (node (lf 3375389) (lf 8707583863400931000346) (lf 3375389) (lf 3375389))) (node (node (lf 125905692598437) (lf 1080973872201596956) (lf 125905692598437) (lf 125905692598437)) (node (lf 1581121) (lf 1008923978503028820) (lf 1581121) (lf 1581121)) (node (lf 62129856913457) (lf 9445363544462503018504) (lf 62129856913457) (lf 62129856913457)) (node (lf 3178845) (lf 7231916400593078714404) (lf 3178845) (lf 3178845)))) (node (node (node (lf 110512261111943) (lf 138548935098396) (lf 110512261111943) (lf 110512261111943)) (node (lf 59926403915789) (lf 1035937876733116456) (lf 59926403915789) (lf 59926403915789)) (node (lf 8120967193) (lf 1112473779751305228) (lf 8120967193) (lf 8120967193)) (node (lf 17114833147) (lf 6936669403027247153164) (lf 17114833147) (lf 17114833147))) (node (node (lf 10805780631) (lf 126456320278586) (lf 10805780631) (lf 10805780631)) (node (lf 1482805) (lf 8855473077860397006892) (lf 1482805) (lf 1482805)) (node (lf 59930162274341) (lf 1112492472388780058) (lf 59930162274341) (lf 59930162274341)) (node (lf 141304359002305) (lf 882793492458504206) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 105014166282395) (lf 8412426952121298173980) (lf 105014166282395) (lf 105014166282395)) (node (lf 68723570860061) (lf 8486529196882861523002) (lf 68723570860061) (lf 68723570860061)) (node (lf 9150666052579048063144) (lf 1112516663926652988) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3244331) (lf 8560136011600552755226) (lf 3244331) (lf 3244331))) (node (node (lf 11745435815) (lf 9298185919634883772444) (lf 11745435815) (lf 11745435815)) (node (lf 141300197728417) (lf 1026943874704900192) (lf 141300197728417) (lf 141300197728417)) (node (lf 17248952553) (lf 7231817306008113594376) (lf 17248952553) (lf 17248952553)) (node (lf 3359079) (lf 9445615761434799013924) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 1106053) (lf 3424627) (lf 882802291370393648) (lf 1106053)) (node (lf 97318121824393) (lf 1144024267119116318) (lf 97318121824393) (lf 97318121824393)) (node (lf 1026937276696404100) (lf 8855473108646722584676) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1859795) (lf 738665113061720072) (lf 1859795) (lf 1859795))) (node (node (lf 1215997190170861574) (lf 125355600674856) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 61026184060943) (lf 9371954888128416448552) (lf 61026184060943) (lf 61026184060943)) (node (lf 12839492374438441811996) (lf 135799082172428) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 139104664527069) (lf 8707601870102859120652) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 102265185861787) (lf 16913072252) (lf 102265185861787) (lf 102265185861787)) (node (lf 2023615) (lf 1080973873409556526) (lf 2023615) (lf 2023615)) (node (lf 8707908163813707907236) (lf 87968312614944) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3318163) (lf 1153018270220419086) (lf 3318163) (lf 3318163))) (node (node (lf 123708011454621) (lf 8412490002516081475612) (lf 123708011454621) (lf 123708011454621)) (node (lf 139101174472885) (lf 9298276011418640646208) (lf 139101174472885) (lf 139101174472885)) (node (lf 13429788193594314407980) (lf 1112516666074136668) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3375425) (lf 738678307201253408) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11074084997) (lf 3441021) (lf 9445723861019995635772) (lf 11074084997)) (node (lf 8560118005452542083208) (lf 8486276985408123666472) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 16175079625) (lf 9372081032898448162936) (lf 16175079625) (lf 16175079625)) (node (lf 16712114389) (lf 8560172030501967134728) (lf 16712114389) (lf 16712114389))) (node (node (lf 10537345157) (lf 136350985551916) (lf 10537345157) (lf 10537345157)) (node (lf 62125695672361) (lf 8486285994806401679404) (lf 62125695672361) (lf 62125695672361)) (node (lf 192422991364126) (lf 103358119960590) (lf 192422991364126) (lf 192422991364126)) (node (lf 1153061709118619838) (lf 8117450174931155845132) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 10805813403) (lf 136354475212896) (lf 10805813403) (lf 10805813403)) (node (lf 12416622745) (lf 9298194936729743179822) (lf 12416622745) (lf 12416622745)) (node (lf 66528037642343) (lf 1044925281490239524) (lf 66528037642343) (lf 66528037642343)) (node (lf 3162383) (lf 1062977062656868366) (lf 3162383) (lf 3162383))) (node (node (lf 55528894308389) (lf 8412553052910864777244) (lf 55528894308389) (lf 55528894308389)) (node (lf 8523341871) (lf 1135030264822464608) (lf 8523341871) (lf 8523341871)) (node (lf 61030076833839) (lf 140749501890670) (lf 61030076833839) (lf 61030076833839)) (node (lf 3342663) (lf 8707745996286051516448) (lf 3342663) (lf 3342663)))) (node (node (node (lf 10134560903) (lf 92369446043676) (lf 1153029265337204804) (lf 10134560903)) (node (lf 7315234853) (lf 7084387486198430908456) (lf 7315234853) (lf 7315234853)) (node (lf 134705007206597) (lf 1112516660436992008) (lf 134705007206597) (lf 134705007206597)) (node (lf 8658034793) (lf 738667307118739468) (lf 8658034793) (lf 8658034793))) (node (node (lf 2080563219) (lf 105565196386356) (lf 2080563219) (lf 2080563219)) (node (lf 1080969475564880044) (lf 8265096202707324796972) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 17248821409) (lf 129750358917134) (lf 17248821409) (lf 17248821409)) (node (lf 70926889590849) (lf 738675003700232206) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 12684861581) (lf 139654620758136) (lf 12684861581) (lf 12684861581)) (node (lf 9224227824150620029082) (lf 9371810782835944980538) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 136904835915945) (lf 1044931878560006192) (lf 136904835915945) (lf 136904835915945)) (node (lf 3211553) (lf 7231862351899992031258) (lf 3211553) (lf 3211553))) (node (node (lf 125906229436549) (lf 8412670146501176623132) (lf 125906229436549) (lf 125906229436549)) (node (lf 70922862469153) (lf 8412724220483030745172) (lf 70922862469153) (lf 70922862469153)) (node (lf 70926084186161) (lf 792708304429236232) (lf 70926084186161) (lf 70926084186161)) (node (lf 3293533) (lf 792723701753053220) (lf 3293533) (lf 3293533)))) (node (node (node (lf 110512261243017) (lf 95668115193886) (lf 110512261243017) (lf 110512261243017)) (node (lf 130304007577765) (lf 1144024267790204968) (lf 130304007577765) (lf 130304007577765)) (node (lf 189124053729304) (lf 1112479277309526028) (lf 189124053729304) (lf 189124053729304)) (node (lf 2072701) (lf 8707556834106585333772) (lf 2072701) (lf 2072701))) (node (node (lf 12416458905) (lf 139650460008506) (lf 12416458905) (lf 12416458905)) (node (lf 11363716797751741530148) (lf 6862999539014284247086) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 128108474425509) (lf 1112516661644951578) (lf 128108474425509) (lf 128108474425509)) (node (lf 141304224751841) (lf 87968312459278) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 104464343359642) (lf 6862945485923151052828) (lf 104464343359642) (lf 104464343359642)) (node (lf 68723839311917) (lf 9298276008120105762874) (lf 68723839311917) (lf 68723839311917)) (node (lf 9150666052578913616040) (lf 1112518862949941308) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3178801) (lf 8117450182627737239578) (lf 3178801) (lf 3178801))) (node (node (lf 15503515811) (lf 9298194926834138529820) (lf 15503515811) (lf 15503515811)) (node (lf 7121298999747529801888) (lf 1144037465016746080) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1153054011597586608) (lf 693629116787933192) (lf 1153054011597586608) (lf 1153054011597586608)) (node (lf 3178861) (lf 9445723847825856102436) (lf 3178861) (lf 3178861))))) (node (node (node (node (lf 1335431) (lf 3252619) (lf 990888682427482160) (lf 1335431)) (node (lf 97318121808009) (lf 9298113863140357341214) (lf 97318121808009) (lf 97318121808009)) (node (lf 21878325254) (lf 9150666049822886068324) (lf 21878325254) (lf 21878325254)) (node (lf 2007157) (lf 8117360100739585015816) (lf 2007157) (lf 2007157))) (node (node (lf 1215997190170861574) (lf 138549740404776) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 104465417232550) (lf 8855473075661373751336) (lf 104465417232550) (lf 104465417232550)) (node (lf 139103053717661) (lf 98416625664014) (lf 139103053717661) (lf 139103053717661)) (node (lf 9445872513900345131228) (lf 7231916387398939181068) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 18143888236557) (lf 126458065109076) (lf 18143888236557) (lf 18143888236557)) (node (lf 9076653869361316282518) (lf 9150539919346505515054) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1892455) (lf 792723697793630244) (lf 1892455) (lf 1892455)) (node (lf 3178761) (lf 1062952873400696846) (lf 3178761) (lf 3178761))) (node (node (lf 1008911880453079196) (lf 9297933718055750565916) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 9298023808194401697948) (lf 1080980472224153684) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 132507057823917) (lf 127550731649075) (lf 132507057823917) (lf 132507057823917)) (node (lf 3547567) (lf 8560081971703559094304) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221601413) (lf 3383707) (lf 1062952873535307836) (lf 13221601413)) (node (lf 7181033517) (lf 7084333443002902364200) (lf 7181033517) (lf 7181033517)) (node (lf 14430150867) (lf 74770213355528) (lf 14430150867) (lf 14430150867)) (node (lf 16980549813) (lf 8560280116893024223240) (lf 16980549813) (lf 16980549813))) (node (node (lf 14295441541) (lf 102266258800686) (lf 14295441541) (lf 14295441541)) (node (lf 11216124835161333661736) (lf 7084387488397454164012) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 8657838173) (lf 107764152565774) (lf 8657838173) (lf 8657838173)) (node (lf 70927023841401) (lf 9445615748240659480588) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 10537361549) (lf 131956697071716) (lf 10537361549) (lf 10537361549)) (node (lf 16711688377) (lf 7084387492795500675124) (lf 16711688377) (lf 16711688377)) (node (lf 62129454227497) (lf 98417297440804) (lf 62129454227497) (lf 62129454227497)) (node (lf 3293455) (lf 1153051255569743886) (lf 3293455) (lf 3293455))) (node (node (lf 88255274414894044026257412) (lf 9371783744745506291740) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953575583) (lf 1117018065336205412) (lf 12953575583) (lf 12953575583)) (node (lf 13503521126143666995246) (lf 6051162634893771505672) (lf 13503521126143666995246) (lf 13503521126143666995246)) (node (lf 3260747) (lf 8707854082677108604960) (lf 3260747) (lf 3260747)))) (node (node (node (lf 9740061028098481635332) (lf 13423050780) (lf 1062970465721352284) (lf 9740061028098481635332)) (node (lf 33538393350181) (lf 8265006128515753967656) (lf 33538393350181) (lf 33538393350181)) (node (lf 1098999269653364932) (lf 98415418392584) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1153058410315284664) (lf 990868890009583628) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14429642899) (lf 136351522422836) (lf 14429642899) (lf 14429642899)) (node (lf 434227) (lf 9371900847131911159852) (lf 434227) (lf 434227)) (node (lf 15504023779) (lf 16576790542) (lf 15504023779) (lf 15504023779)) (node (lf 70926621089889) (lf 990876586591076366) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 1302559) (lf 117661167190040) (lf 1302559) (lf 1302559)) (node (lf 35738222026805) (lf 1135017069743407162) (lf 35738222026805) (lf 35738222026805)) (node (lf 132506789388457) (lf 96764405637168) (lf 132506789388457) (lf 132506789388457)) (node (lf 3309861) (lf 6936768489915630878746) (lf 3309861) (lf 3309861))) (node (node (lf 8412526037914533249156) (lf 1144031963566293020) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 106115691421857) (lf 9150621005030519259220) (lf 106115691421857) (lf 106115691421857)) (node (lf 13577312605488510992432) (lf 1044909887320080392) (lf 13577312605488510992432) (lf 13577312605488510992432)) (node (lf 3244383) (lf 8560136017098110894116) (lf 3244383) (lf 3244383)))) (node (node (node (lf 7379454317793297612932) (lf 14362591262) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 103915460010125) (lf 8855392010868080934952) (lf 103915460010125) (lf 103915460010125)) (node (lf 745499) (lf 1112492471449255948) (lf 745499) (lf 745499)) (node (lf 70926889361469) (lf 6493974566855176880140) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 1269787) (lf 125357211287616) (lf 1269787) (lf 1269787)) (node (lf 16443154597) (lf 7084387489496965791790) (lf 16443154597) (lf 16443154597)) (node (lf 134706081112293) (lf 1112479278651703328) (lf 134706081112293) (lf 134706081112293)) (node (lf 141303956250817) (lf 882795691481792526) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 18144022470681) (lf 8412471988117571960860) (lf 18144022470681) (lf 18144022470681)) (node (lf 95509714830349899919687724) (lf 1144024269400817728) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 893035) (lf 990899682174271556) (lf 893035) (lf 893035)) (node (lf 3391797) (lf 8560280126788628873242) (lf 3391797) (lf 3391797))) (node (node (lf 8486285992611741450374) (lf 9298275991627431346204) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 9445602264933327044768) (lf 8855464099248444571744) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 2023669) (lf 6936696422425988169736) (lf 2023669) (lf 2023669)) (node (lf 3309933) (lf 1062939679395774500) (lf 3309933) (lf 3309933))))) (node (node (node (node (lf 872488965) (lf 3449251) (lf 8117450201319434911804) (lf 872488965)) (node (lf 128104447385737) (lf 8855446048566051340318) (lf 128104447385737) (lf 128104447385737)) (node (lf 128106595131529) (lf 9150666050922397696102) (lf 128106595131529) (lf 128106595131529)) (node (lf 8121131061) (lf 9445525674049088651272) (lf 8121131061) (lf 8121131061))) (node (node (lf 1237139) (lf 102266124582956) (lf 1237139) (lf 1237139)) (node (lf 12752117926) (lf 9150666016837537234984) (lf 12752117926) (lf 12752117926)) (node (lf 138553297895580) (lf 87968916439054) (lf 138553297895580) (lf 138553297895580)) (node (lf 9335178535360133824700) (lf 792710507613519884) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 51129237069837) (lf 15034138720) (lf 51129237069837) (lf 51129237069837)) (node (lf 8120639541) (lf 9150593962542034059310) (lf 8120639541) (lf 8120639541)) (node (lf 1108013067185963174) (lf 846766893926080548) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3293449) (lf 1044942872669356046) (lf 3293449) (lf 3293449))) (node (node (lf 303139) (lf 900815593455075356) (lf 303139) (lf 303139)) (node (lf 1564735) (lf 126458200129638) (lf 1564735) (lf 1564735)) (node (lf 138554573168812) (lf 1153049059969204328) (lf 138554573168812) (lf 138554573168812)) (node (lf 3260741) (lf 7231970441589584003104) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1105927) (lf 3539327) (lf 8707854102468317904964) (lf 1105927)) (node (lf 1342130966965354530) (lf 8412499016312405999656) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 6241820755) (lf 806229004821676040) (lf 6241820755) (lf 6241820755)) (node (lf 991351) (lf 8707908112678497615880) (lf 991351) (lf 991351))) (node (node (lf 810733705035399300) (lf 123156980039726) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 132504104607919) (lf 900825490133614636) (lf 132504104607919) (lf 132504104607919)) (node (lf 8657838113) (lf 120958292295694) (lf 8657838113) (lf 8657838113)) (node (lf 70927023808625) (lf 9445723834631716569100) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 121506572230797) (lf 131956831289446) (lf 121506572230797) (lf 121506572230797)) (node (lf 1531963) (lf 9150449850652492824628) (lf 1531963) (lf 1531963)) (node (lf 13282160193960349040680) (lf 1153057305299779620) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3195163) (lf 6936696432321592819738) (lf 3195163) (lf 3195163))) (node (node (lf 99517413499043) (lf 117661167222812) (lf 99517413499043) (lf 99517413499043)) (node (lf 17114325179) (lf 1135039060915486832) (lf 17114325179) (lf 17114325179)) (node (lf 62129856946281) (lf 8117197971152999383048) (lf 62129856946281) (lf 62129856946281)) (node (lf 3195219) (lf 1044923081863004192) (lf 3195219) (lf 3195219)))) (node (node (node (lf 1188972293469052934) (lf 125354795368476) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 59927477755949) (lf 954873083440300072) (lf 59927477755949) (lf 59927477755949)) (node (lf 16510541974) (lf 98415686041612) (lf 16510541974) (lf 16510541974)) (node (lf 8523849851) (lf 1152998479010840588) (lf 8523849851) (lf 8523849851))) (node (node (lf 7895918115861830975622) (lf 13423296570) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1482931) (lf 9298167914032467279916) (lf 1482931) (lf 1482931)) (node (lf 1876069) (lf 1112477079225761818) (lf 1876069) (lf 1876069)) (node (lf 116061638510497148659695712) (lf 1153006175592333326) (lf 116061638510497148659695712) (lf 116061638510497148659695712))) (node (node (lf 2214846479) (lf 1117010365533585432) (lf 2214846479) (lf 2214846479)) (node (lf 33539064504349) (lf 9150539925943575281722) (lf 33539064504349) (lf 33539064504349)) (node (lf 136905372803241) (lf 1112496872717058108) (lf 136905372803241) (lf 136905372803241)) (node (lf 3457321) (lf 792718204194914330) (lf 3457321) (lf 3457321))) (node (node (lf 3154452519) (lf 9298167905236374257692) (lf 3154452519) (lf 3154452519)) (node (lf 141300197744801) (lf 9372026969911710318676) (lf 141300197744801) (lf 141300197744801)) (node (lf 132507057856689) (lf 5903651732698609958920) (lf 132507057856689) (lf 132507057856689)) (node (lf 3342687) (lf 8117450188125295378468) (lf 3342687) (lf 3342687)))) (node (node (node (lf 147336437276676) (lf 138549069316126) (lf 147336437276676) (lf 147336437276676)) (node (lf 1062952877965025444) (lf 1008923975550238760) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 68725987057749) (lf 1112510063635562508) (lf 68725987057749) (lf 68725987057749)) (node (lf 114852675792889672658288700) (lf 8560009903114404757516) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10404224882845128286226) (lf 138551351017536) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1564857) (lf 8412580084404233699374) (lf 1564857) (lf 1564857)) (node (lf 134705812644005) (lf 846764698862321696) (lf 134705812644005) (lf 134705812644005)) (node (lf 9482770506746634698944) (lf 90167335747598) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 10625756967207516225564) (lf 9297915703657241051164) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 106115557187765) (lf 9150593972437638709312) (lf 106115557187765) (lf 106115557187765)) (node (lf 1941613) (lf 1062957276212330564) (lf 1941613) (lf 1941613)) (node (lf 3522871) (lf 1044919783328120858) (lf 3522871) (lf 3522871))) (node (node (lf 57727112224777) (lf 963864888860835870) (lf 57727112224777) (lf 57727112224777)) (node (lf 178126521409540) (lf 9150621011627589025888) (lf 178126521409540) (lf 178126521409540)) (node (lf 2007219) (lf 8707583853505326350344) (lf 2007219) (lf 2007219)) (node (lf 3244399) (lf 8117414165925346115632) (lf 3244399) (lf 3244399)))))))
set_option maxRecDepth 524288 in
private def p34964 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4640938e6aa3c3478409481211cc1478673e811d1e85477e48088f50d8223f2262c4c509150d3e170834ea3bb0c0c1f74fbb8cea19ec7dd417ba32e05ea8edc13b093947661e482b48fd7207c3f551d7840242828e6d1cd020947563b2823ca3a7005c0ea51d1802e07428e7c6fb13254736005823ea397137c2c651c990021c728e3c02709c243028e2c4c30911470e47d842f11e14706100806181ca017e030800100bd46fe2219142943f05ac0ad84bd143d46f618683eea1e7034487951bba0e602128dcc03b08211d3e41287988e9b1e6c3a7434d85c20d3239ec73d104a1d328dbc02b00e944463259110a36b0f240bf51b38492163a8d8c4c1090d46be0a3849aa35b038406051ab805e03cc10d807aa35319a41a651a781ca06028d2c28b05690d2e229834a949b29541ab8a4ca3470cd41f747878ec620943c351a1896e122a8cfd0c70fdd46760768072a33710748b9478990021e22396c78d0e59466608e8082a32f20043a851958ee20ad28c9c763104a1dba8c8c8270f911176325845ca31f049c245518d814204328c5c01f0101462618386110a3d1fb63f68400a30f05340cd5185803e016a3a0c8010e81460e0fe90d0a30345d4040517f84d60b228bec67b04d204a42c79073010545ee2c791798efa1f3a8bbc2e505c6006a8bad0730b1d433e00f8201219d1dd63ee8774a2e700ec228840aa2e307840e247f7a0e616323bec7dd0fed116e19c80f481af035c22d46af8c8e0efc3be43858c8e1aba1a5c6690d310be6170838505f20d2c01c81bf22df028400d516d8cbe190435c85ab0d4d457e170915ea0e3067c838516b812245a602c872f8e5e209438b516786060bfc0b951658082458e0408725104e1c6402c47bb8f76109a8b0c4cb0939457e1de834aa2bb0ee41f846578c8a195a86fc64521bd456e02080810e4e016c38dc8170e35196e32283370aba196a8acc6450cb51fc641387f0a13b191484e51578f220bb28aac33d2139454e1dc86eb07ed0d0e16c80fb0685454616c8342a29f1e3c41ac83710690cee322833b0ca9453623b81630201452e89e8080a2931cc43cdc8270f35451e3d287eea28b41e43915143804e44fc03f50df8ac6437a8a0c081227f0ffc89ec72d0f1a1e8a89dc7a9102e1cca3bcc81f0ef11e0641b87808a4307ac290513989d6185289bc16f05d944d61db83f6a25718cc895508f84060bec847875aa26713fc0eb42ed85ae0bb2898c6470cce1aaa896d12d040d1d7e406875ea25f0b843358352903b207c40e512d8ebe2034410512b8b2a1a620b7c777103505ae0b5830d02dd44a63928795904e1d3a389c7130f29449e7bb8eb9022e3ed2892c6450c620cc432a47918f221dde41687768efb19ac35747158e2a1df417d475d903e1d723f3c8370fcd448e0f985229017203440551218c8e0f0c358511f85be0be288ec24d049e3a7288dcfcd04aa3a1288cc7e7106e1d6a356c2550aee163a14dc6670d590a6614c830b0535445e0d081f6a22b059c0b281110d430b841a68601062d1a7635085f90d390d46170866906a1444e32580d3222310dc22d510f8c8a18b44af510d8c661a7c885c6090a194426170834aa20f19148834a7f8c6a1a7a28ac64514fd143e32481ef09b6147a1fcc50f0bf614521fac3f905fe0fd252bca5d14ae1b0452c5087800211cc0948427010a421c3d85107867618bc32c51059706302436c8c0ca2070bfc185822ea2032e2461486bd185543fe0a390fd88a2126a87dc6390a1543e619c82308287050c87a50f7816643d60198088a1e70cd40c280f4a1e30fac1ee83168fdb1e8429f870f8e1e1fb2877c27b006a022a876d0bf218643ae3f9879d902e1e72874c03302a20222873c3370cb52556545864512a91f0e3cd88270f8525564aa8a831515439601b840ca1c7191486f50e1806e022a86fc33b0cb5436686c830d0d6143762fc860b08ad436e136808aa1b3191c22d860b0d5508ce0f58522845b08b4180823292bf0cec32c495d92ba257a541c33d0cb529fe19e865894e32a0c53f846114e125764ae895b88c2256a86bc1f321ab135c28f50d38c5a194a868c02504b2433e04090cd8566432e39288270ee143262e690bea18f20943b150c58e461e641ff843d010a045424f50c389c2008c20050c181021c2e393870b0f3a100285fc4e10b1942f639490bb90021f3285cc4e7080142de2738029080142d601081ff00b51dae387876aa16703b405f50b1805210040db90af8f421d5e3ee87568ecb209c3b250ad809242ae1478092a153024c83ad0750ec9429e0f2822aa0e300948388080a14b17742ce50a3805207ec850c04700b5427e2be828d047542763158656a13700a40fe84e50369426600b8013212f089403a47a5904a1e9284ac753104e1c62849c5c30b1942462bb858ca11f20dc3be508d876a0a7a845c21700e942263b19087904a1c8a842c0490125420e10f8074a1031464564507f8e4641f6412872ea0f703ac18b5079904a1cf283bc73f20eb209c39850738fee1f743955071836a1c9c3aac8170ea941be23f86230cfd41b605380af003541ae32481eb062d41a60f98524953341a460f8537153141a6294852d153d419e2948bbca0cb034c22d50638446084418b50618c862fca82fc31b06ae0f420e2c4d30a3506e60dc81c50035) (ReplayFast.packedGroup 6 0x38421e81b305ce030e064801101854bb611b90d8a5d709640fd918b25d347bc8c252e78e6247b4972c24701014b8e1268080a5c3007c0ff92a1246a461296fc05b0e324b768f692d48fc747bc04044e98fd21f8c27452db8072075400c80c0a5b30eec3cb52d7a5a2475a96ac24723154b4e12c90a325a347bc8c552cf82c60242966c24d2597462c39192c9a0fa45c2412c8250e454b1e2839240a58b16dc3fe87ff0eca1ea484f92c38012105a960c22100e14afe344859a904f1cac391876b20fa209a95ec025033e0214844909ea577207c39891ed01054ae613a90e0a56f1c8c0425139807a141c20847e58e061c04335c6670d650efe1df866b0d6513de27b91388f6f13a43f287b6a56b422411d52b38bbe1442958c741084d4abe100805b246a0ffa956c475020941ee239848881e703cc83d527b88e649ea955c72d00fd4aa620a92a7a5460ffa952c4e5253d4a8e3d28798a5431394200529f880214643cc87a5082d4a762ef84fb0b394a6e393871b21414a6625592978fb21eaa29ec541035a14f294ac7a723da01fa949c7a50e2d4a46011879d24ad4a3e01a826d010d4a363ce83fea517035406c801aa51341f404852878e821cd40485285893610f41ff5283812e41d411d52818ce6173c2c9527f802a01ca93ec19f047549ee25a8488a4f3102c31c850ca4ef19cc2e7858ea4eb1cc404952738aee1ec2938c71724df1e9420a5067851642a4833526d8e0e1fba934d269047549ae9098070a4d31db43dd5267806e0222932c0412155498e1f68198a4c314dc02d525f825e463292ec2910475496e23987baa4b3009c92bc44307fd20fe22686148f0b1e1441f52558b1e1094245508f825e423a929c4f50a1218522a2c54509ae1432075c0eb044148de01c9236a4a311d4383524f8a32105a926c417249716dc924c8030f5949160179244a48f010402c5245842e01c2910c3db2441490e00f807ea3d303b48f4524180761144208523f804e0ffa91ec5770e0d48ee0208090a3cf09848c551a981ce03bc18b5189807e02428b8c0410522024a86cc0410125423e05080c0a0cf15dc145823ca0bf19ac1df834c92b7058c8a680070121211600c80be908715c414785b88443083c1108316906f012420a482d80821c8c415d07d0125209e04980090475209683e881f8516421240bc28b0125205600f908e90270b848f348118c8645c2407c64721b12036233895a838b190c0e2451b8c86146a328c63f0ca11a9e32086a68fc314ac83342e985ae0ba2175c2d705d50bbe16b82ee8f730e8482f479785c246a23c2c7970f091d863cb87608e971e5c3a5478d903e1ee2388c78d0e211db63c6876c8eb31e343ac47458f1a1d1239cc78d0e7110d641384348f63209c3d8400d904e00323a9c8270ea51d263f087488fcb20343f24801905a20aa3f1c82d0fc51e0e4168782813b20dc04e47dd8fba21123c5c7dd0f151fee40088428f8b20043e24709902e1c223d4c8170f511ed641287b48e0f20943834705904a1c123e9c8250ff51efe41287d28beb20542fa47bd902617d23dcc80f0be91ede40885f4886b1efc21a47b58f7a10d2213c7b7084d1ece3da84268f631ecc213473b8f72109a383c7b1084d027639d809c801b1c1c00647118e220032386c70d00191c26384800c8e0b1c140064131826202228b6c0310819455632291548cb71bdc32d4521875e45b221cc6490a41035e21c80d68537191c14d51238c92448a86ac64921a92a0e3228a82a1a7191486950e78c8a439a4afc64512bd435e32490d68467192411946ab8c8e1aaa1a9c2e106a51ace32386b28cb3191432c46558c8a1952329c6450ca51ac632386b0a0d3192483445258c92149228ec6490a39147e324851e8a47192429141a785c6069a832c64b20c91166325845888bf192c22f510f8c0e46222adc55b221d418631f9060a47310f424d47d990021f6291bc31701de0bcc05f52358f361c62227c03d089e48ce2848410a4631a94615522f8c9e251a916c427082a1ecc41387a690071f74401522b89da13f430a52298d4a16e2913c3ed2449488e08a9222a44b051c911c0ed03351c964138724a41f03b4907522187d2484a90fc03903a94876024921b8f4e105290cc02704ce139c86047258e4a485290bc7190e62016404880e102ae0652909c04f2425485612a8080a427014418b520fa41e0302847d18500b20c94847521184aa0212907c01500e1446688c8202a41b43ac2c6414b8296482e01580888e431e3439052098c9e2eb203dc22500f301e4007807aa40f18cc34c52058cf6122a901c0472309480607284c30301087602391e283b7087418b41d383b6004c0e951ff801604128fec027218147ee8bc8590a393089c18b477f8ed61d0a17dc2fb0f2e1dfa39fc8270e7d1d468e48750a3f3006406251f786660fba3e4c48b0f2b06043ca87c8a3eb15bc2b684d70a4939e614181da9ccf47cc73c8e6702363a928f9d1f3022e04947b251f39f42047c79f51f18402017a8f7c71923db209c39251eb807a10328ebc01f23ad479680f8673204d432e8f2807e8f9b1f34400879e954f19ec2c74aa3803e080404090cb056d1d8e5518a8d0d822a9a3a7c74f0ec547a60168070a3cf46a424e51dd876e47740b851e58e4a209c38c91e381ca01628f0d1e10246)) (q (ReplayFast.packedGroup 6 0x31aa49c02300b152460138080a2d301048b48092a91f223c29d8936a91b32940208c42a9170534a44c68d0941256e83c907d12b5521e2708400a27b44f4042533d804e4cf2a42c5331219520e13482671f895206a40900304c63f32a40c25d04b23f62a3fce8d09ce3b02a3ec041011d255e32f941b0cfe200441c4467973a255c2338ba2a8f70bf432c54798092025aa3bc26104b6097c74353a18c3e4e82a3ac81d101127ae29989eaa8e71e0441454718a7614c45dd5141804e4502a37c04100b551b601c80bea8d7027c05f52af80464abaa34c05322ed519e27084e31a49453615a93df210941de9959077229925764ae880d178f2f2c2318bec901b11944068bc6a8cb484c03b4a6594ca51945da85391779519629b853b176d29965348a6b0a6a2992a31c2610b86163aa30d0bd0911517e2218486a8bb012420b545ba876462aa2cc2b50ee21dbc8f6907d010200040475457823e2172a2ac0d901a201caa29c02727fd514685d848ea89f00ac9c944ad8d4a12b2a26c15504e20232a25c339045d45d68ba8084a8930f8c1675447826a0432a22d27b096a11cc3e387a50f7e1c1c20c85ad0951510e07783e903355106221943f87fe1f34244543d81da00b41ed83e307d24c4c909809f258150ee00f804121b202448c28059075a033415181df102950e607882f185e202faa1bc577047d50d60238414a867047ca18c02700fd50be0e881d50aa64492a16c6b10d560bfc2fc8656a857158c4af5429803645dc0f68316a84f0ebc3535425801e005c0ec5423851a08f2a10c55b220e103aa0fc7010dfe18ac4af53e5804a138c9f2541d8cca4542a0dc65f0d4d5066a0c8a6b14ce14ac5325419a83214e42998bb2a8332eec2968bb6a34311cc8d043258e4e47b43ce90b9064a1002a0bc02504ce0202974c08100124ba2a0ac5190a7f14fc38787aca8270f143595411822a503e1208084a81b19bc2cf540b8e0e1fbc2c75409806a436a408c3c507090c9602387190f4e016402d8417064a20423bdc75f0ef54e669cc918ca68f4d1c0865407826a126aa02c03302a2021a41fc455107d500e09b918ca803007c9ffc12500fd4a269448716a7fb109c9fdd0bb090d4fe63228566a7ef086413782d2a7eb1c2439353f3a4f64e2e239938aa6471a249914449889218529f8c3ed05a51d663ac87f8a7df493c2b893b2a7db093483853eb833e06d29f4c7f10b194f9e00f93e58b1a4f8e8398080a7c311d43d853dfa0fa1dba9eec28b20fa431c8558009274d4f6e3b2909ea7b3005403b53d78046495a833c24920cd4f563cd83fea7a71ce43dd53d1804648ec8a48400a75718ec9d5509583fe42529e7c00900b54f3698184aaa797173487653c98e0e4ec284ac02109c64d0c84a81b4a78f00849b250afa15e06d2864c24921914f1601193c3888647143e683fea78307e416653bf802a03129ded26d0b194eee17d8822a77300a42738402a76f11d48e253b5809202429d9c7a90f654ec63e391c4a75f008c1ff8059235b10f48d653ad8e724d3a9d5c1cd223d4e160729384a65f107c9974095851e02529d4c28b04714e9e2bb824904754e962bb823aa7470ffc3e6907aa7430c7c328539f852242129cec15724754e6e1e382d0a7330ef40885397a15249729cac8010cf94e4e13a808aa7230a44941538fa17641ea9c6c4f10a0618529c5d0bb084d4e263f89092a70f41ec9a787390fa141d683a9084a70b01049a953838a02075a8e2c4432389136e0f784db034d4e062739092a6ff10f4946537d805a114492080c1018e18ec078911ea6f7036c22f50938ae2424a3e1c3ff0f8611aa8e4c21323914de6319850ca19315dc864537788ee1c1a9bac11726e711dc0ad84ab26e31f543eb873f0f5204040038414a6df1c2c042536d824a46fa83dc4b920f54dae09d9369814204429b3d24304394d9610e9271808e49c2921c71923da490a9b1c1c1003544662be823a9023078488c8810a6c309bc0ea535f88ea0564080873d02f94a1e23a8159250e04029aec0f124254d6e00b81d6a6b315dc12a823f2112020a9abd07501294d560ab8090a6a7057c25e934f02fa465c39a53518e2e41f49a7c15f01214d362ef859ca69701240ac81172693024483f807e8d1f1a3c229849ea68f127c0889345877a1e5a97ad2f50c294d0e0ff90a0a6830cbc07a533f81ca491a99ec70b00fd4cee12a91c68e1b1dac386533984f600d4043533784b2020299ac689213920960138824a5ef18c497b5333821a0444998c49d02ce1e5a997c4f922d94c6698c9084a65b14645cf4333866608aa995c16301294ca605080bf037706ec00d463d817e18f4060532784b207f48385325a4f64c2c98f5323899a1272990c32d223d4c7e28c8412a63b009c12c931b89ca430298cc73123da0202918c64f24614c5e3d1872d25c94c5601392e785164b9c8425313817e0304988c63d223d4c3e0769244a61b178c344859e904b2094040530b8f521f2a2a1c70f0a854c263ba82b2a60f093492ec57d033e4972982c4df08014c0e3d887d4a603146420b92ff8f4e4bf62be87b0a5f713e497cc03b0819015e932872f00ad4bde1988656a5eb028c21d52f3845a2232978c01903a94bbe28391eaa5ab1cb496a40c9803e09640fd918b0e561c9c3ab871b0f3a461402f83ff0012) (q (ReplayFast.packedGroup 6 0x10bc14188a0ab7b56bc12a8eacab7309848e355afa12a409c01190e9205e495c9a8c7a30e420872980c04126a2478a86dc0a1275d4256ad795bd200e00dc86d8fdd033e438412093012072425481a841b2b7157063178652ab7b570481a82012b7a4c0481c903b2b861dbc14682490565570e81d907d24ca3c6aae0d5bd2b5e4c0481c841b2b7643947ee84df0042096c0fd903b2b7f0a349f582b30eaa1dcaaded3012072170c81d55bb883656ea9e0c289278156bead78eacab7714048f555b9a5f63c6aadbc519121156be00f93012072011c12a95af010147be00f91d723de532a9a1c4df08114c069808ead21de3f7401092b9006e56cc81a90070402428481d5301a60240bc00f94350f5e1c84ad290352686475c7ee90072b6b141c2f2826f0b394c06239803b2b6640d4980903aab67106c27c840ca603011c98055b1808e56be9378722a15f42bc20055a783f6010401095a6ab57010404881572b563db492f8fa8aa0b057c25c84732a0956b60508112ab57559404855a9887a48faad3d5a700b54c16982859cab4f1c5c83e8816a5f740ecad2902f08324bec81c55a5883645caad1c5eb08611066024857108e612d43dd84270f621ce43ec87a7095210642d98092ab4301249f7559f895210642d3858cab3b10dc22c559b88e61c1aaccc5710b7e163294dd29b0101565e21e95958076102a97cc41b25f1564e12c8084aaf3067c9c8418d88420634abc8078831b108481d802b24163c6ca7e82412b260894a2794090bd601d481c8fdd086200fc2b8819f05220634941815f1f5155e60a18fa91e3640eca7e8225043e401cabc8fdcab27108481d90071e360a3cac8c299117555e6147824102be4d5a96cc18506690e261c492d882df55e40b793a0ab1f0284085558d82ca497aac5c6b10d5e0ee41cc558982c63cfa33fc6610cfd561e31086610b0a19f2176c62905d9399e8f08e66838b078c2d481c4ab0b0c9c32853bb819a4eeaac1d0892749560617a81d8aaff17942ce557d8c5e50aaabdc6190a7619422afc55f21c555e630f82eaaaef0cacabac637223d55ce3788337213955c63c09150aadf085c0ea556d8c56194aab5c835283555a62d586c70cca509aab3c19105a555960b18f1aa3ff431c83c823d047210948ff5357a6ae4972ab1d3f501015586346849caabf0c4414f5243803e0104921805aaabb137c99e43318c620cc2aadc3b707e50cc61988658aab30cc4318911eaaaf1e24394555585120b42aa9c6090a1555462f1868b0b3d553e34a859eaa9b091c95d515d866e1ba48ae550d9e425434806904b2a9754fc85655498c5e1452aa3d0452a8b42b4024913b249d550e48695419506438c03c553f8e6654f63d48836aa0b5414255553b8e721f7aa9cc4bb123d0e461c883f48dc30f2c33b86e0aa6f11cc2555535824a020aa99c19f213d1a4e0129336808b1a4c30a404380860112a98c137010d4f7e932828f27bd54be40b93dfa7be0acaa92c0352a4954b60a790f4aa5704dc87a5529806a09dc04555278792049c900552584ee021aa91c813022153ee1e594faa84715f4a1155218a562252a88d5110125547e024924eaa3b15f4928551b8d4a4132a8cc3bd062d545e02080e102ae45aaa8ac0ed00f1544e3d78739273d474e00791d2aa231cdc40185b8aa1f00849a1524ba496105aa86d04b1e420a44790904b0bd64114a85c049249e1ebc39c8092aa1316dc402c76d1009541e26b851caa0b1f7c39c8090aa0700cc045405da5260172a80c02525c553fe2178908a9fb00ac04550a1808e4284949924ea9f719dc1bc518787c6461aa7cc167032553de3b5823ea9eb0d040908104a9e704fc90554f1814a059408654ef85ea0742a76c14507ce0e72a75c20b03420742a74d0bd0105539e10b82d285df0c7c17754e58cf615c48ba54e380720bd40eb801905c6068491b54e182be2b0aa6fc6950996053424e53cb8aee4f2a2bdc5710af61edaa6ec57704a60d04213873b0e821dac082800b286d42e601490b90f421dac3be84e7033e093c2bb90b1286e1644173833f0cde0e6aa6dc27d01194eb641b8049275a1ebaa6cc04725321052080c47502360402a6bc127097211cc90254d582460212a69c02307fd534620f916ca5c301049704417808e105aa67c66f0b1553360fd805aa997098404054c987fe531e08a9238a6cf007c0929366a98b122c955d2ab0fa15186a308084a98708048c254c18f9652fe3ce83fca97b1a2c2d154afa8c2020aa56d4af295952ee4ad8722a97304744ad54b7806e1042022c0450e2947e601c91f903b152d610b81d2a95f0f34a5754b384061dec17754b1869a0442a57c3cb1f3152b67d283cf200552ae0d68f8ca953045ca1849638232056c4b14335866a0fcaa53c30d05fe03d28d2c7752349458e020801f22c5529601c80c5294700640eb535ba6b601c29dfc02d277e01c2a50c45d12b9527e0b1923aa93b07e402f549b84c60212a4cc3c50d6151c6a388ef71df6138477e5471a8e213942738f2ea8e33c842718f1ea51302dc055801a9597494c535c03d0821299ea388a6b0a5e299a561c0412512016a55bcacb158e14d45664ab584aa09448184ab398ca058c62f4ab195622b0c55a835715792ac65588ab706c22aca558c35b06d62ac2a4bc0d102e552560a384510076) (ReplayFast.packedGroup 6 0x6dc0405095876a0cd437a859ea11703440b85075826a127281dc3cf05693f7612391409f531a547154dada66e09640dbc72b0eae06da6d2c1650325364610f80789b071fbc2c84d718ce615c49fe4d5784ba3f7269ac2472b79322608f9433228a3222687c02d0f9603b409780eb244253e2678c02d01da423a644c2dd05b24ab262ac2dd05b6009c9fa9430986700bcab74711884201ec2f582252ace10c213ac64f174506ce0b383db032d020e13a8c8905ba0b6c0418d83004e06cca18872300921c120d9c2751912020c6c1802705ba0b6c02487090e664d540d98cf1022a46320d9c2751912020c6c1802705ba0b6c02487090e664b3a041c275191206cc3888c55083a364481d841d22da00c4619808300fe3ea40128d571a6a09842838da4986730cc16a8115023e04a40928cf11ae2343c050882501da50e490980729b231c4462a841d22da09d464482dd05b61c8c8cd8d9100921c140128d350a0e369483a81151b5941d616c82db26b140ee8b98d908e2309d4644801f00820b7416d93f504ea322481d8d91231611cc13a8c89003e010416e82db001a1c443dd873125d940ee13a8c89003e010416e82db0e0a003438b91e31a1e132c0a39216a06b0284088918d077a00b407694f1258140be01c94ee9f533ea41268d349f53085c1288d7105ea074c28382551b4936b608f8129024a33c46b88d0f01420bd4076946c836f0b6c16b8025036d365e91f94c728611e262f0859e84eb06cca81426d806e021a0d9c1b318aa01047d48d5704820b7416d826d1912007cab1426d84820b7416c82db04da09d469a8da5004215dc386823e8eab04ec8c641b39f52355c12082d905b61d5464481b31b221e2469a826f1b4a50dc3b5872b0102009c8cd8d828f133ea46ab875519120094120902e8f0f10748b641b39f52355c3aa8c8918660b543c38d35036604540948125023e35c46878cf107c603b401680a1032650e44128165044249aa3c3c24105b20b6c135826f1ae23694a1b8787207506ce7d48d570eaa322412082d905b60b5c01280850e561d5c3b5878b036607e43c48da504e635c41bd8375047219dc1e382891b5a178c16847898ed6090416c82db286d1d5612082d905b60b5ca27827104da36946b88d35286e365c3b387690eaa1e240db80291b0643a49338d91022a40d26cbc4df09ce138c6c194d11b2d40ee16c82d7025240d633d837aa05f012416e82db2ac53f7616c82d702463f727d4c28b048241d47d450278ed61cdc40b4fdd87920dd27d4c2d905b64ea27b6c04729253c6e12d93809c57050424f482582660d140b3810a81d7209403980eb00e92096028804f01e6088403c422784fa022a0c1d0951c56089c8138f1b104a40bc0c18031083a102c21e927b0f8e3ab63d28836830742547158227204e10748b68031081618e40c18ead022a049408f8fa91eda03b40508079017e07249904825a12a38ac113919b204d089e113882508ee3db47ee87990f4a20dc78d4227844e3ea40af8f1a904b089c7d488251eda3f743cc87bf200f12f42554fdd8142060c756923f087a110c817813b268d20961138fa903063ab4013934b1e35089e1138f1a8f9700b48ce4227844e40d402487cb200e422c7ee88250f321e94927903aa1170124113903503063ab401392a5207540e60ab8289012d209684a8e2b005e209400b930e8f9740e48f687caa0731cc440f4d75805e422a412c227206a060c7568027212a38ac95084011fba137c270821726c240e2113cf1b212a38ac2108227205e45cc81381831d5a35d480395dd1049089e0c18ead212a38ac016842125763ea407692fb00f201cc813821f044e00549898115237d4aee0c18ead1aea401c09292bb2bbb35d48038183048e3ab26bad0951c5610841128d75005a01d26bacd75212a38ac210822500f217ac02891f5067a576e32b95d98bf618b42928568abaf108411280790bd600c48b68873081618e402891f52b9f0cf432b55658a321fb2439c031083e425a3e5c1831d5a063601392e48307060c84a8e2b031a107481a902721d2559481787cb08861e741fe84e109ca21caab2c183212a38ac20e902724160454ae78f6d028643a47d493b7205d21ce81c90ef1fb9060eae78f6d212a38acaeb814b205e482cab284b510e6060c48255d79f52573c7b68f1b02b205ac43955d58a320a4458655cf826e42549058e2aab5f1d543b355ab888649ea84ad095204e56bc7d480232b9e132c81792570f3241f4ad58f1aab9f56bcae7902f1e3640ec23995ab25fa1cc2ae9d1412ba31e643d1907d0e4250eaae7cf1b2ba2425481380232b9e1e6c94255d1ab5e051c7d455cf808256bc7d49095204e008c90b55cd8082485aae4c4432b91572e21e95c984aa4502ae2c0a900354a469488726ab7b10f48a055afab7a40e484a90272b5e3ab4011825501021c9c38d821cab8711cc24555bda076425481395af1d5a008cade80812b861c8aaded5c509be56f4ae3c2410b39571684a90272076008c20087992b8741f48b88f1aab7b40ecad78ead0b7a56f42ee85e5206a401c1468247219d56f681c95af1d5a425481380232b7a0204393879d2b8a570c81755c5a12a4f5c81355c3ab5e3ab484a9027207256f48a0843d2076008c04085710b7a43b481a85eb0e561df42c7866f0932)))) (q (q (ReplayFast.packedGroup 6 0x15c43d853cf804642dc273825b03f61e8c8578721279d591e08d964588ea4f12b21c6fb07e9502e33d940aac830ee4358563f80b2016c07081f9294949ce2399272a8a351443cf563d823258ee1a0889cac731e6c9eb56378f461c840305635a7ae3faa26ec1a309b946ce2bb91b2abbf0a34aef563384825012b18d3d7205558be2b8858eac5b110c711525584be19ec0939254ac57075c00c80c6ac530f2414682450569589e063801903b158962218e38a6d304dc9b444e989a613a428d56238f36534ab10d5eb0f4143262e690c885e703c4179561f88ee4c0caf1561d800249bab0dc00320f20402b0cc7a10efa164ab0bc4e7215d585627384e11f15584e1b5816eac23139caf8560f8eca4e92b06c02909ce096c906560b85be0b8c0eb560985ca0b7c0625607829e021ab02c2df05c617fc308850b03ad580e01680e9013e0302b00c5192b1557fe10d820b062d57f609c8110abf7034418b42f385e651b28ecc25f23b157e61de8396abef1e9492740df81d2027c06f51b582b646d2afad0b70f421dacaf9c577049e49f2864c4e10aee09248648005241957c62b8920ca33f11d409094dca19343248cf93a6abdf10f41fe55df848a577aac5c57d2b1546d608c91b4abd7096c3be85772bd657b2553c25f154d57b61249090abd71dac3ab93eb055249f2af3c4752bcd57a62bb93eb0eb21642a05c5710b86502aaf3c11b0911029606880a5021957961e784bf02fd083613b902e83b708340ed4f1b851a092478d477f848a04641a094230efe2272af1c15b08ee12aa8bdd4d70cf645eaaf0c7f10ee1577e1e4811906820ad48ff876eabbb028409c946ca79b11cc25c93cc9e37355c8cf8f1aab1b139c12d858cab170a342db42b7879e0adaab7c1cf26c54bc600892f0aa470b7c17181d8a9f7085417981d2a93b01f48f9d1e123e54d6649a89370a5e24e295dc027023e4aec85e8084a57711d408f848aa46b0bd40a291f987c60e727b5cf6b023a04a47bd4f6b9ed6047c816513fa27e021288cc027023a0d0495d80849fb709341288fda87d30fa411182d2a14f09cc83dc6950b4536b6139954e9aaf067c88c4d35824a41ea66cc2511c4932f61268f8a995f0bd48fc81d301c25272644c4730afa1c1a4c2c047249d227623b815b02051c2616f82e107351c1617282e10221035606a80d128d90dde7c4811f1e750b7601c81d303b207e400c946d018e038421e805f246a534a16dc1b70482009c040872b0ed64d6466941b3899602840d9952285af110c8a041b7930a1c2416e8cbd099606dc65482db195e097401380810e561c9c3c5879d05ae168426f8403087a126216bc2d905ae19bc34483770796336216ec1b70e1232a416d8caf04ba0b6416b802702520214395878b29f60dec66c866f0f110b6e4c2870905b6537c65e42db8e1226140db8ca905ba0b6c16b8027191232540978247014202043918705007e011c61b80ed005a50e43e5889d00e2108400d82f5214d26163848c9b036e32a46ab8caf130a34d465e49858e1206dc6548c9b1aae32bc16b8c89024a325409c82472ade261417a8ca31b5a4bb626f85a09aaf009c6ab4d35836e1c2465482dd05b2009c34a8d35192a045c03f872320f2041421292ec9a6b34d47155557810a555c1ba5577814204e4abb557b814255de01c82f5018d55be16c82d7130a0e1c4c352ed85b20b6c013824725da4b926abc25d1aae555c04041b78bca1c240db8c3705ba0b6c013859d09be10043cc80470e09559e0f9909d0acd53e631d911ea7f3234c2d388daa55b0e54084839ca06b19249fc4c558e0a1c5a618c519184717143528c22836f17943848c55036e328c10b92ad19860b3466985190b3a167c86b8689127e171466c41b78e1230c4a7c8caf05ba0b5416d802704c606dc0408115023a048c3918c9519361c1401f9034aac71714352894aa9f31794aa78c55a9f231543848caf296b04a48df4c55a9f217943848c89192a028461882d518aa137c99e812519364bec412958d044131563848c55296a168a62ac02d044a4bec64d812518aa00fc84b54f98e1232f20dbc02700fe1cac3c582d905ae098c0db837b09be19bc2d154b59912325466194f902720284272811119460e1ca5a54f999120b546188c95027202840889439267a0d140929213206a326a857c029215d539613494e4a50f046c943532980724ca29afc11b26bd53d6898958aa6af0a449ab53e584ce4f92a77c04920cd4a9601492a4a57b091c95e54eb8046478a421c5c310854ab613792aca12f108484b416f863e05baa6ac47529e95346365957aa98f007ca6a53cb84924f2a8ccc2692331520e1309482901b03844065439805a50e29fbc5df27ed4a8601492a0a53b09bc94e409d85ba027284cc42121314b661db92d8838b14a40e25493805e53aa177c61f05dd522e266948aa83b0eaca0e520da41a1002a19c38f2aed45563779154a7eb00dc20540d78c96035a669c08319a54ea634a82730bca167a384c02701060a440248708a7030bd40e9535985b20b6c9a3c57d047d4cde139934c9b5b009c6d65321929e24043678950a5f70f8c16952eda11208fa384c2dd05b61c243998092a5771cac2be94f6a55b08942ef802f09f6074c0ea81a10346168c3448525233b4bdc2b3514589be16720dbc02704c6) (ReplayFast.packedGroup 6 0x3fa2841c4cb093540b617a96589ff7006400980c69a7b1c64398943a9a3f095468f4d398ce62522691c2df05c20e4a68fd4c90a4e02ac15080272106347cb6a92191c2234f469c94a51ff5347e2f582a12daa5b7c68f83e32432009c69185c10ae240b4704919d0ce60ffc875858ea05b462c8f695549a470b5c7f64d1f8a4e15fc013869d205a57c4b2984e71c0a348c68f94a4a33b110c704513f8bfe195c40a5083a99202ac01382190bd6489cb6d818321065b7c89f918b22ca1c8c07087a5233a145ca2e513f804e5a6489f8e3cadb708642f59227299202ac150857f21065b7c34e902d2ca64b2cb6d56538b825b72816d65305ae40b2b29c5272dc2594c8c556e1804e5aa471d56dfab7a5b32841c5eb0432108484c802f210610c48d5807900a20644168829f061e44ce8fa92f72266195a942c0270b8215c42c791750fe604543ce9284adbb19d44a456db804e388c33984432db31304b6c83fea46f028491b569d88425452b2cd64d205d594e013832486f304741bc54c984aa594c2f580ab004e59642658431084253243d3969d2db6139caf894351bb55b6ea1a8dccad3b50d46ee5659804e5b74b6d80272dba3c0479c965909ce5a72b6ecef91e5a5b2c79556db8ce6009cb2c844309825b663cf90bb2daf11cc243565384aa17ac05596532dae132c21884212d2e44c46ed8ddd09761a942e08c08adaf17ac10c92272ca65b54b68d6d11ba15b5621096d381da01eab68c0272d5237529cdc4e72c3242da1bcc0850e561e2c1c4834105124e6c1bc565987fe42dcb2c5115a22a1d52b17c5c12c5d5b3e35683410dba0de2b29c5eb0432489c01396532da247fe21e96cd23fd594eb4f80ab2d9e009c1ff93d7087a5b3433a8f2b0b821ab4b2987eead9f009cb6796d1ad3e0ffab67c43d2d9a110c79656cd899646bab65c4e72be31704af854a58526462a8ced1fd2282137c21e919d29495afe33a811d22e95a9e21e908ea44f0f8cb5350c189be4302055d6bf01560954b6084cf0bda0fb4013922700de0b441449318accf19143238700a44f0fb4013819b24c604540ab80850e46488e83e93b481570954b5f84cf01560fb42bf802707f6489ca3884010f461cb49118084a44f5afc2f680ab07da009ca73826b244e3c542708577241a16fc78c52278156009cb5596cb244e3c9c2709666ad9702acb659227899e489cb5f56cb9e4e16fc79556c984d64e02b63c02709c210043d1872d04aa462a149c0410e461c9c83e871b0122024c1498058ad8b009c9f156c3833603440cb56c18bda5acab5fc0ab07f65af62f684232d655aee1359234ad7351c412a91fcad6f110c79340ab815617a421096b281df1a8c37f40ab815603bcb5b82552d7111f63d087990f461df4383872d0b2211f404256b9a432383c26796b91c12532490e56b98ae24964acd8798ad6f02ac07792191b995ad61488827904e0202b59c4cf086159b6040872b0e461dac83e966cad631084218566dacda024ab57c79720be1bfa055c255015608642f483ed05a2009c14484cf106e1e9c3d791ed0e720214a3c81152d5b055c0cb40ab843203bc2f483ed004e133c21882d305a21084120826b051237441c48dc92d56375409a80ab2d2d5aae01396a9888644fe094913ead4f09ac16954e582525392b52c8150c6615bab2cc4431df151f6135902ea3ff110c78948158ade15b426b8512875b055c144947c852703341d6829310290e261a0811d23fe4ada077c5e907da133c07783892aaa365e8f6879b1b2d555602087190e62461486c81f92aa90e2607785e9099e10c41f683890482099c13482d30432158cb2c8ef4871317a407784cf08625a5c0a380ab8d0217a41f681970336126ca0987010ac60b4416980ab07820e240889496a993009c8f6879b29920212077c5e9099e10c41f680ef04820b3c16985632d471c04335c70307870f0c3355039822a065a077c5e9099e0fb4013808101de1c8c393804120fa1c6c8c2805903f203841689039033103be2f484cf07da009cb4f90b727ae32fc6608ef9043200e416882d304d63c4cb298723010a045408e819703363b5c1e080d101de02848d496a183e250a2b4fd6530f315a7601387a30e5a02143cc85712c9611f4b2a569b822e056caf25699888638f2262c67309895a5e0138499093a10f408a913ead2b050424e55dd85ea5772b49c13b093d5a4604284df0e15538e0a294e2ad1f04540c9568d897a578a844d089286d570e25c95c2ad1715e49bb568987ce1bfab43c11d022e3e92a44c153291142fe2b885bf217d521e0139486ad0b051c250568384024282b40c7f90e5a1a4ab3fc1a3003540ee2e7903aacfb169425450cda19a532ab3dc35b056915ee0a684a08af315e42bd567989be32ba258c6a3096159de1958316aceb1394857567389be47f2b38c2471141420e0179082acdf1e649eb566d80124e92b35c0a308ad508e1a09422acd345e42c954d3887a534ab33c5772419502e12f847528155996146857d2cc7067c9345661a39203cc03c565f8f621ff2b2ec67b0242122ab2dc6e7053559663468702acaf0ed414b5655880243ac2c856538f4a50d2b28c5712b35593e0ab8754886f10dc83280be8e7b0464b1d873d23691e5625c94d7024e1e52106c14f05ea0834b26c01928d9592e2b88706ac93)) (q (ReplayFast.packedGroup 6 0x10402d8719001a2b0c07c80cf025a02743a344ad849a3bf211ec47702c612b207cc0411586016c07c8c5481ff177c83d408f84aa471c11e8255011e03fc01395ad0246021439187a5106e009c12a823d01fe023cad68123010a1c9c3ce83ff087a1cac3be96ab1e4e5b3c264849b0276483c76c55ad804e3c549a580811ece1c8c393907d0f3a4ed40ab92590eaa40a211ec08f01563bac055808f01fe3e8c12a80270aee5b0c042872b0e461dac83e823d05223efa11ec027047a0e24a3c833f1e8a055cad656c39f46009c094811d1f6a3d149b58755077a1e5c75690c4a6bb00b403a935d00f158b6af982cd05a60ed48788334811f095404796c3005e08942f584210862425cb52807900a247d48aa962cad734bdc32b862d03ad5a4620083ff09be10f496d4ff5842e3fd28fec02d212d3fd6135802707f613bcb6481152d2103fe7fa808f042e03fa7fad6c304aa5ae48fe85772c2e3fd2b5cc57f07f65ae4b61c08f04aa15fc1fd85eb0842089421880792ae258b2b52c6490c8a15b2b16d1fd2d8a242ab0bc0272d6957ce16f82e303a157c6074926aaae34554b52533b81aa03d23c5c40107fe137c21e837481ff0954af9408fa6765b0c12a808f1bae450407f837d888638da1bdd0850b52517207fc02701565b0c6fe80810e4641e4395876b228210f48fe84df2ae20dd4712812301fe4d146f54375807209ac17a81532c4d023e12a91fd09be55c412a9617011e0864b6196c92da24504b16802701021c8c83e908505225b82047d571043217acb6180272be2021439587230e4e1dac3c5907d20f21e7420084df2d920dd4047966d05220dec9b58def01ff056407f437b867e50dc004934e811f023c1488e2886eb00e46e8837526d658ec6e443759ba20cfc82f9437033a075c173837d06ea0dec6ee83c70cde132437f56dd867e4dac6e4408f9ba215dc11e93a5067e00249b5808f02b23792af8d57104325b0c09181172be657c46f2561784aa5b0c05580271b96585c04287270f3a0ffcb6f80ab2d86009c04287270f3a100426f872b0ed615dcab882192dba0a4470056dd847a0cfcb6e56df888637eab6ed6c926d637dc1c48ddeac2f02acb6195710432585c6fd81292be637dab0bc0ab2d8655c410c95f31bee04746ef95f1a6d61d541de87972b7a5a4aab8d33b2d860a8401382552be215dcb6e84e7216e067cafa96550f421e8cb0b90b10ed61cb40ef831d286e021410383a706ce198408b95710eb55b76b61857704aa009cb6f8dcd05225b72b6fd2191c1d5b764138dccabe35b0caf856dba13a195c317849ea68b1d549b593452d255b3e7988f15235a3ccab62c585121d5b0e12a80272b620202a75c02701021c9c38d804729d559de16f9676ad7f137c20087a30e4253aab4cc0272d920bd481784df00321004a3687a301c259ce3909246acdf039484150fb84d632ba277c03905ea5b248178019034643ec0634453ad924dac225845309de594e1a48614ac331e9439155f3ace65b22af8c0ab243237ca07fc341286e002c07f55af87ca0b2a0b7c6b702dd537607095dc86fb19d41e6837ca9931a8c8ef86c30d9224ba24bc4970d3d529627395f32b5e4faa9f1c7e5283e257c2fc86b2a6ff15c427085bf24194ade6448129256d4aee644966e8e9f1d3c6ab528d87da17b41675039a072021291bc12f246d4a163379696a41f11dc08e94dca35b19d4b17517fad3e4f5a8adc4e72ca942461f1917e970b2fec60c86db17094176b62858c9feb139c2708ff29b43462c2b88da09eff19ccb174da3a7c6164a6d0c4e70fed367600b801300e5347e85d848c989f58642004c4d852601fa1cccc4f189a0c5a1bcc3e30996065c1cc9695077a132cb618173032d02ae7fa8d1f0156095484891c706f1366e10b91d3261d0de68fe928d03520a840138379030641746d18d9f1b3a3684a528e43261e4884b55965286f3137c1bc866f0cea19cc81487cd828e45821bcc02706f204540a3812f010a1cac3be878b2c5e40cc8298f7f2d9e4aea1bcc027007246b48ad92852066366c6cc83791c82085c907930f087a48841ff87cd29910de601c8027231645948a0872b01c210f43be908f01861ab47bf81c30b7a0de2942c039004e58bc942937f0fe546b601c80270032005c98792851c8245948d69140a6ff085c9bf920ea2b7009c0ea8c3303f24a148ad8e40a50b009c2b8962f0b821fe48ba872d231657c42659284a123095405580272d325afc27084010f421e8c3be872d010a04548488183025215dc79696552daf19bc8b050918b964242b5fcd1f04aa02ac79996991e2a3cc433a80270ae258bc2e096bf0fde1fcc76c87a50f3a0ffc21e8cf1286a375ab4cc2551fea4a3601383e304d6051417a91f9072619bc19f80390aee595426f81d900320674063823f087a4a343b35659a44249128e8c03901da085c8e89244a2d70eec14f458b8ae217042c543ad8ae216fc2c542c98082491c8c280e103f2064c1d682c8a10701048b54ff58156347c12a90831fea47f2b29ce432aaa4152af8ce25025238daaaac4cb24493fd601384e709c23fd47eb80810cea1cac3be962f1fe5420e12a908323f9532672080ed033612cc26590530ce6110cb6b5083828a095401384e709c23fd48a08081087a1cac3be8ff30b8215c42c790830ce6) (q (ReplayFast.packedGroup 6 0x1840db82cba28a4cf20dbc24106fa179409282cb042e0bd416682d3292606da1bec5e5005a089484b82cd05a601440dbc3d5053d03e60308241011e0fec07c824d1fe2085c27796c901ff0454aae40f9844a17ac210909905a65a9481783d507c20f9489f935c80c3003412080270542018407c85e5036e03fc1f49143267a01fc21e84df0e4e429c38d845321f60df2229d5ad004e490c0d68d2f05263fca1f4c241004e045408b8125059600e417a83e90f461c84b558deb255a38da1f4c4012dea137c8538f76859736b4b7d40ff81f201840068241004e375c07f9143267a01fc21e84df0e4e1c6c1268caf1df503fe12096e920f503e6030800d011e009c71f8f2f01f207e4a7040f9811e03e4921933d035a137cb648ff081f3090404781152d32471a030c00d048217ac03081f9043203e416580ff0482009c27f946f24861c5c08a8117024a41f4b78939d23190b2e10c83e881f3018410c808f08660034030821901f2033a030c5eb001a0904030957b08a60b2c07fc5af22864cf426f80ff049a46722d7c1251b5a5b92165c00d004e01048658027048213fc2f58125022e0104abd8241004e5bc4b5f80a10b4657f4345834507060b2c14f8301197913fe02096e688a755ec1f4d6e304824cf426f80ff049a46fc77c4061801a0904047806107d200e417a95f3205e5b2400c84d909be13fc99e8115022e0494b4c80c71bda38e4629844b2ca64daa1f4c08f0866003403080f9804e4c02030c08f004e3764229933d00fe137c39396c90e363bf40d68060801b0904047800d01f20fa47d18d0119fa08942f5847b88420b3416983b526b90fa6016824101da1c448188d671aca1794b70845a841f028407ec12f017d03e600683e901f23e8c10c96de81f307e4120808f004e03e47128f15206201042f2805b041e1c64b1c902881f307e412080270bd6086407c8fdb2da20104107805b0e2e41f43d2945d210a16bc01380412486016c5618c55022a1c640ab83ff0f62463407e847b1ec903e68ff92a701f10fa6006802705420fa46fb8ee519f633fc69e8115267a490c03f81ad05263e9a69ec00d1dca33fc67d8241004e5b7c0d48fa7052245a469e80e11b4b1e6cb4843e98482023c01383e91c4a3c5481885e518aa4c121f4c2410bd60fa416682d307b60fb46d2909109f632f2848c5eb011e009c78b8e27041e3154b184da5848217ac16983ed07b60b341f480272d9e5b0c65e84df0802342e7568798997b168cab3829e841f009cb66843d18aa0ffa07cd4351ba10036047800d01f2342c10b820f197a05146d24cbd9a16085c07c8cbc9b4b090407683e30326483c2f296fd059d342e1208d0b028a3132685c02d01f209046858d0d1f7a179416682d307aa0f8493580e9197a0c5c0f6902e989b03b41f192fb00f206ae217819a81f300b412082250e2217ac2109099212e0b4cb52902f07aa0f84909824d19e5003607c800d022a05146fe8eeb24864cf40fc84df035a5b247c5400d81f200340d580f90482009c62681f91b4a37f4a37871720fa45c47df4da58bca0f8c16781e71b4a0bd48b54da58bca0f8c67ac2cf03ce440c14f4c4d8bca090497d8dfd2d3232f20d5c5e504823bac6628cc907c64bec16781e720f60bd491a83930d0a0eec1a991a92bb9003607c8241011e0fec71f8f2f001a490c99e81f9035a13bc7f8400d811e009c62681f928de1c643cd840107fe4f5c26f843d20a20dd47f881ab0019313604796f881f303e46d29091022a051467a8219189933d62f582412af64bec626c241036e0a8412680271be633d46268f8ea123369407c85eb048252ac10c9091042208642f596fea957369407c85eb048255ec97d9091849a09040db80271be633d4ae384df2ba210026d2c0f9011e369408a81451bfe490c99e81f909be06b4b648f8c9b4b03e42f5808f1b4a52ac0fc8219248610ca6d2d7010482023c84882192dda0284b7583e3104a348c6d2824d1a653696108906323523692b76c08f2dda047cb7757039f6e047c7a35091a12203e2a55c241011e4bec6ff9699248652ac99e570181f217ac04790910432084412096eb07c6132c16781972dfb0f0414f50918bd6090404792fb1bfe5a64b7540f9811e4244b8081452dfa086407c5701811e4244b7e808f212217ac1208219042203e4b7fc3e3059e0a7c18683c10776014c0c98393016a02a42ce84eb034e006ab7ec5eb048255ec97d80f8a1230904776909109595bee1268fe8adf309041fd84ef238d5bde3cb85a2adeb028420083ff09be10f42d181112de70e1c06356f1849a3d42b77c24d1fd55bb61268f54adc3085cb7056eb849a3e32abdc4fb2d91114e6688ccd022a045c0928edb1e5212b4229957a88b701c491082d2814b5774052845aadd30bd408b81251db23c9c956d5dd0eaa1a5487992acadcf5afc07f56e5849a3822b71c125049a177c6d68ef8adc309347eb56df849a3e1262ac7990f4641f43908c54ada3093470256cf811e5b161268fd8ad87093477a42dd89be0b72b55c0272d3207e4a37509185ea00e410c81d10342051484883e322d745ac1c955ad849a382a907c08f238f09347f8507b849a3bea62ad46f0e8f4f0486c4433849a383207cc24d1dc102763028456801b010404e805b0e321e6c006843307fd033e04784ac813b) (ReplayFast.packedGroup 6 0x68418b80e92489029603082c9014a00342568527048206ac0478ff3004e01fc393871b011e094402091e31f4912b600685270482029416480610356023c30284ad0f171e2c09181291f6d1e2e7d28125205518166ff81231c4d12b604780612d0e045416480a50482009c12880411f4a3da49b58755077a05c4a70934f01a207e46d287308357023c01381ab095a4cf403f914309be1c9c21e871b21f65892256c2f50072023c0138115095a5aac38c879b09df10041ff84df087a589a256cdff024a38e20d5c2f5011e009c1fd81530f1613bc3d181f9042a1cb4390946f00fe37fc08b8ded0eaa4cecaee4061859200e4120800d0a4e0fec25680ed042e366c8e895f300f2137c17b933d0a16045430180610b5e06aa256c00d048202941648433095a18141208433011e09448df902a8c0b023c3028e390252389a302c08f04a201048159631023e1e647b4907d26aa497a256c00d014a0b241208433011e3fcc0a382410866023c01383fb008212b426f84010f36132c90b44ad8482149ca7d84cb19fa17b48ac82510b7a40dc0c1857d0c9e0a444639511057e5322219c52707f605141f1923505ea20442778d2307260824334843300720fec302801901460764319850b0d2e115c30184cf251a12b40614605817e031c31a84570d2e1814267928d095b46a41e08196886705141f182f50726348c04780270f161e8c39096ab18a6132c0cb9187077a46a21bcc027267d0b2612682c885bb4eb47c642c9811e0b247c693ad01490b26052800d05920b74126808f296a3f6216ec2dd011e0de41318d6f1ad634f481543799a6634c469e8fea85bb023c16e92e104c6389a16ec08f04a23f62164c0a5001a0b24013808f04820f8c0a280ed0326055c561802d0a4e313426790e305ba0dd6911879885bb0ffc950843d1ff2030432780d712450b26052808f05ba10cc1f181450482009c9eb87990f4641f439082c885bb0294006808f05ba38e49708fea85bb0514052808f0866009c067c3e30996461ca8b8196814b023c0528f29019e3bb42568125267a137c16e8dd9042e5b247f842dd811e029479480cf1dda04948a1843d267a137ca2987270e3612b41208caf1fe1033e04780a51e52090406782dd1bb2366c8e884df05ea4cf40948f1685bb033c04780a51e5209047f8808f001a149c1fd814505ea13bc0fc82dd004e100499e87a3023e1c8476d94dd00bd0296120800d0a4e023c1fd84ad014a3fc40a98810814b023c052808f19a2333469e83fb001a149c67e8241001a149c04785ed1e6a3cdc1bc8eed06ea00b425682170a32131c3279543085e24ac497850f285d204610b84ee86eb023c00685ed06f202967f8800d0a4e023c1fd80a5267a450c21e8374814b054c7768241022e12b476d80a509dd0de61208ff1028e132c79b852706f20f8c5618687032e2a0ca64864f1022253a1bac4df06ea51c2853c7a90ecd13ae2ef82cd269a167c275915520d215b284ad42903e20c5a848c2512d8541ee12896d098ab0c0462a40ff8b4603fc24e48f191420b144784ff384a2389a7f8c2511e2d03e608f895a801b003407c8fdb804e0b2e16580809c4b009cb668cff887a1c4262ac2ff053d1a3ead8918a833b1a3c24f868325e903e600680f9033a33fc62a4d3d81da051c26585af033533fe016802700fa177c1128421212e5b4c03c84312d4a005402891f501e24554229859b0b3e134426f82730df2100416887a3053e1cb41dd83c1010a044c8f94cfd899633ee2118430833b06740068c55a28203e401380810e4641e4393879d0802137c62a8eeb2d6e179485384ff1e2a3b6465ec1232c75315621e96cd2d6d2fbe09281291dc92b0e0a283e303351e5e33b91a089ff4dac3aa83bd214e1e5c2cd447b89761a945f7419d801a009c04091410e46110c3d2819d286a37520cec0f90bbe009c00680810e4e1e7420084df0e561dac853847b29d637440ce84ff1bb506760ce819f1b9a00e410c936089ff4464b6e934688f700348a0843d2d9a009c04087230f4a50d46e543e184e652f207cc00d01f20f8423d808f004e13fc7de808122821c8c221907d20a24d2c9da964f1ef913fe047847b004e13fc388cd0b07fd16be0769659287913fe21e84432d9a414223dc225005a17ac21090972da601e402880f108a60b5c04793ad1f6d116e1d982d088a710c4b5284c92bb647d21f4c57d2c2d0f8607c802d001a023c0138f2f199a334411283e10bd6108484c90972da64d740288eed05fe0fa47949259024a44f21f4c431099244ca1f0d141044a00b4047802707f617ac2109097086201e401f957108863ca493790c481f300341f0800d011e3764013808122821c9c07c871b043a3bb21f0c3e1011e45041f493ad1bfd0fa621e96cd2c490f868c582cb9d5a1c8a0dbc4431e5103e621e84432d9a3ca2030c02d01da116a006c2510482003403080f90bca06dc78a82cb009217940138117024a3d9c814936b0eaa0ef4b7b84df080245249a741b781f21794030800d02ea09040db822508420b341698079212a10c20dbc0f900c2003401381b7253a5b440138fdb06fb03941489168836f4d946e840f980c20034120808f1ade3c5c6b590310bd603e4713822508f503e601380412196045c0928f6920561d540ab966e80c3090400680f90bca))))) (q (q (q (ReplayFast.packedGroup 6 0x89e0158226ac6b465c9005631827a5492b13c15301425bcc9b556258486599294cd299106d584e37b85530ca952c629d93a08ef71b3cb0942eb85d61dec10245498a92456632991590bf60c0428f50dd8aa6434a673c0a105e60274673802f2426437407483170342006a86ec0a121ba5774a58409d8bee0272673c6130bfe115a5c1c11f19cd2d8e2838786968b27545b1835f1689276e4fa89f10d82276a36ecb830dba2dfc3638c0c8dbb1b1436e8b9097071b6436b86bf1705560601c9580ac3312d463e56178d6e23fab07d4c912655826b078730abfb09541f455db8c9e3a9a03fc11f00fd57460208159250e000c84155c78c5e195a155c89311160aac44251cd848e54d23a2c7450eda4732a4ad4951b2503f601682df05ca03b407e55ad8bfe184c16f82e508ae031aabdc005213d542601684572a1142ce01690b2aae3051417082df07c609cc1c955678f4a51722bdc6950af5426e004909aaacb0b8c16f803903ad537613c94dcaabb0524a6d5555848e0fa2aa1c2471a9934b669693071b31545e09a8704aa1303b4b0454e1860e0bf49aa94e104de08c2a75c52f0a762242a70c2e305be141c0eb54dd85c20b7c34a814d0735464e8c982b2a99f091c1268d18a97b24242d3891098cb317c0ac8c649ac3091c642478d851a52f221fc43f0f1933961708125022e35849b58ce4a97b0a2c66a54b5807a09e49aa4cdd85c204a408e8d0726d63372a55c0492505529617082df2937233c46e836111fd50be2738906a7d700dc8bb4a6984ce29a29c1c2e105ca044a384c1530e1131960ab82e105ca044c632537184a20fa29b0c26f16c94d5617182df0a0e07629a6c2e305be4e0a8abc16319b9366e970800c96cb085c6cd4b4985c60b9401d801a8e131a543844b47849a09446904b3d86ae455c3dc4b3985c20b7c59e8b3916ca0d5c5a34b3985c20b7c1ad836b16712cf617082df167a2d241b08b80a677030419780c6a56f094495b434981420d24afe5149824e452299bd59b0e4546b613491aca637137caf75305a6fe42fc00095f70fdd4bd6119950725db143c0ea52e9822e3dba953c03904d6086417a92a6a5871a944acc9590f594ac627c9336a55b054c34a8451093d4a9e0638019205d2116422902e9ef300cc7bc5291ac721e9a937d5f304323202933c47725622272922c251010934ce6998726a46b19bc247522389be533a90bc66f1c55483ea1a86a523ff1eac3ec84a8a3a300848e851f3814257f2262c475023613128f1c04727dd47460ff90a0a38f11cc8d4d3b328694676a1a847325fd162e86192a3130914fe339858a882f14642df81ff09c614fc20b408d84e204f4046405d808e07fc02e924ea28f493c8a3858ca2d70c9c10151498cf6123a3ffc5710b6e1ff43ff87650f524b0c9d25145abe609bcb0245418e1e150289fc13724cd44f635284bb095d44ce933802d00e602cc9fa50fb804a526a865c4bd17d143163f7858c9aaf15f4a848d56a15f138c5634ff589c632ba7f9c0852c324c7a069c0d308bd2ec65d8880f17393fc61448d569fb709a41338fd29ef309c4b034df7849e4faa6d4c15b2bc611dc08c93709b4b1ff43ff879b0f521004000924e98cf00a412794a497e7319c632831695032a045f8853b17e5366e01795f29a7b1394ab24d338f3a100a691c6a51d2532f675381191cfd32be5708a2d0a662b8a629c4bd26e90dde0928376989b124c0624c339b4e36a418b4bef87da13340cd4a69849a34c2533c0270f364bb42004959900616d2232cb9712b211945de474f8e9e4a82495c45f2659204634a96948d1b1a34b4a40458d0e011210ac255042913be0a282f5072510ce1288df686f32fbc77481231e250b7622580a30181033e17a80ce8593299c5de8bb90a6629a2067c03909dd01860308fdb019d06de0db811d02523de20dbcf69023e40aa0d5d6871ed2048c7a340cf819e018404780271e2e06acb548f28835706ac04780cf1e2e33446668061004e34f47768123010a1c8c39390790f3a0ffc21e8f1719a2333469e82c91dd906ae0478061228206dc04781ab019e3c5c7768061004e02043919079228210f4164ccbd268a3b6a0d5c08f1bb2033c78b8061004e06ac794812903674a4404241ab811e033c78b8061004e3cd42be81ab1db6047404293770e4506ae0a381b2819f01840068527019e3fd416480cf04d6003429381ab0592033c006826b08650b260678061001a149c7fa808f00c2033c1358dd9004e02048a08727087a1c6c3ce96790801033e030800d004e0b24067931b011e0b72067c2c9019e0034030808f06f2204401384e525421e843ab87a30e5a021408a80ed005a067c9f590b103f20b9c0388015017d20467f584ad9a1649621bcc0cf07c65552164c00d00c2023c013931b1df9033e030800d011e009c16480cf01021c9c38d879d254238341bc8f8c819f0b240068061011e009c04087270f3a4a847068145019e58d2164c061001a149c047802707f6376477e947103fe4ba4857421584a25b12104c0492549029610a8209062d018603082c9007209040068527011e029410b84ad267a137c61991d303a6068c0d080710a3e02c4302c84f0a5a2182256c0390482085caf983fb022a2044b43878b04a235bc7b4936b0eaa0ef41a685f90c12142ca7d8c3323a6) (ReplayFast.packedGroup 6 0xdbc1b48b3a842b06ac10a824f1d0d40ae180831101e9408e0d594771c163a522a0c5410f59400e0fd820101313f6627380989f4b0944b554bc7807a5382406c80d178d3da612195329e2f0cdcb094ea981424e62672c12319c9389e01e934c9adf00f49aa4cdd824633721f0c5e307c1037e02780de9ad70c9ca6840db81b64442192c023064935a612195be92571c6c3ce926108011e2e39891ed0d2506ae3c59023125635a401b840b035643dc423492b925606ae6b481ab1c4e0394b5a492b8f16408c0d58e27286a1ebc390892b2006106c8f890309ad324ac80181ab1c4e1e2c8118d6b2b7640c41008ea91ad2007c94d4d6b9ad6137c7548d690356389c49590031fb207ec8384d6b9d5224ac6b582870f16408c97c81ab1c4e24ac8018d6b1fb207ec6b4822d110535ae6b481ab1c4e007c49590030f16408cadd903104024a6a6b4c92b2d5506ae49581ab048253f4b558ea8835706ac7548f170092050c7d295052d85204e26194ae835740dc78b81ab206224acaa29002835724ac801878b20463c5c03e95bb050e06ac5c78183206e0a3c352889b224222ca0d5c78b204656ec7ec80251256400c6b78d6b1e2e00c420e840b087a3e940d580850e561dac8b9902b098652bc212828b24f91e2e8688ea91ad23e943c58f69004e4d2c78b478b9ad2434475491c5022a1e2cb62936b2732204c6b490d11d5247143c5892b200613240c183f5295a470c2e49036a38b35a47d2892b20064344754943122861ca421e8443232e40ac9c387550992055caf28182a1a335a47d290e920564344713920b022a3c5c91c8159238948e6a958f68a38b130c2218475238a50fcb0d87c6a1a343a48158d691f4a54ac87a8f69022a59126b4cd6920565adc6b4902b0996051c91c8f171adb342c91f4d699e2e434471380411256400c0118d6d1ad2110c9eb92af0f321e8c83e8721028651bc75481fb28764502868cf1721a240c449590032a8a40da868c421171e060c81b86a509762ec42109515099640ac23984431256400c78b9037051e2e3c0c184bb0b9207e410f8fd900524344754920b25230454a1f492b9256408c9488e271e2e0184754940929fa3f64120802921d240ac22183ff0f421dac92e9036a52324ac81196bf286a4a44815492b92563e949be8e2701ca544c81895d71d5250247ec805d206d575e00f936480bb008402e5513ab764f1c7ec537d9ade35ac018841d08164df4aeb85eb2b76425c1128051009e01e487882d321ee0a129bed0370f0e107481895072b6d41de226922a92573c5c81b892b20ee389a842d513130941deb5f943520561eac3d784b508e6471c3ec8739095216c4842492b9ade35ac018841d0f0e5b0407590372bae0c34185903121aa24aa1dec29120ed06ae01881152d8a06ac3c5937d021a4904228936b05e6031c1de92132add061e01d84510eaa43fc0c3908ead8b02840d556c3a1d240aab5fc047082a1ebc39c8f17276a527c0ab87551ed15ade8748ea8ad6b050c7d25287aa8a4082928d2510e464ffc0008003250d32ce77a8cb31962494ab55c255048e400ab54c001102d533601094cca4db15c49369092836b096c0da524b8a320a3492553dbad06261400293db0f4d5a664a390e311255a5601b95b2ac734994b1c8730ad2319cc487545b8f4e1ebc8f687210e721a4ca2d5687879e060aa31c57128c5460e2e3828f23050ade2e882b6ac771cac3b59306ac4f434cae091b8ab871cbc8f854db8bca0182a4bc027269505ee0bd8734a9070954b5a5481aa26547a9bcc59526f14cc63278182a4ff04d4265875526624daa5c7c4210bce5aca5c5c01124fd2dde5c58b8f16ed51fe45688b10b0a22a29d8c0ed028a064a8c4d189208a41342e8900ca313462480585cb202146262e785cd209144ce32785cb1779440609490fa9fd300940404fe188863f727ebd51f24923f2e2df85190ae216da7c5c475096a3d4e0b192989df7055c92f4e8d8022005403a4e0ba9065202699c3c1292d004e00b801300e934be12c82611fd52e3e6978b8f220130be5c59320971f34bc6174b8b971e44046978b8a971f1afc36386b9171d30be3698c2e9a5f1b643618d2e97171afc35b8b8a9a5f1b3c6164d2b8612184c22e495b809239520bfc02702fd0406080947e82ff34cc042410189c2139474740999a563a3404c90e91fd102666978f8b02fe3d4c0ad81011fc2026439a895b1c16527c77d495b9a563a3420e8efb231244ca44ec14f29b502666978f8b02fe02647a9417f9a563a34080913f1fc104066978f8b1a563a34080952b1ea50406b138fe908e6046c77d895b2761026608d815b097211cc6958e8d00661d048cb90bb020222740be817f0912570c04c80e106b610f47eb80c09a5f58ec695cd2f2c4e3fa46958fe10e4e1e7492c4d2f9a563f84006818d1f9534ae77d8d2b1a5e5a1cb3c8e0b106e1e9c3d791ed0e421ce4a1d8080acf300c4b3c5687803a007c7059679883a59be205844d08b2240ab13cefb106e1ebc39c93b502ae058c3aa8f52a70f04ec24d52979a6a04949c387d100021cb49ff5007882a4a5c8034e2bac4e38aab36c261051659b27ebc14f1fad599683e90aa88771854226843a85271c8c83e9265052559663a287ba954f15c42e18aa6aca7170c8ec4d398b9e34e2b1dc1431d19)) (q (ReplayFast.packedGroup 6 0x1a742f686b52a560d44a0482a1166e02b447480cb11a902b6a048f79166e026c19190e900664e4c34e86b52a560d4415080ad0a4e14d488688e511a2032e30f8b3c815b50247bc8b370066022c15c809b064643a49c9869d0bda1ad4a9583510542032c10886e50cce10c434f85510c2e1944411871306321ee445a80ad11a50c6645b80ad11cd0846191821104462b641ab88ef0b5622da111c8b50b56236a108c5d91012201c40e88350ca24e842f888b5284e236a065d4091ef22cdc04d83c721d200cc9c9869d0bda193419186b505424434065870104221764404881d0ca24e8430d88d0842308cc21494bc819719341e3869d0dca199c2188a7f0d3e17f43f2830d22061174037895c813743a47bc803327261a742f686b52a560d4404594090542026c15c82c1166e22e447d88dd119e032c47e831f04224e84056882111f2202c2ec85ab12021b942188551046508462938535221a23da065c3a711f61a7435a86e30dde240421886650b56158c071910d046623dc29488f8813743a47bc803327261a742f6952b06a2022ca0480cb01360c64193831d2aea235c37888ce81971a7435a82a11116224c44486e705761bc444c8885112a0eac33285ab01c6149c29a910d111d026e8748f7900664e4c34e85ed2a560d44a0482a10286026c47d88dd05a2032c47e853b04221b94335421191f61ad448083ab0cca038c2d388f909b623cc0f1c0d70036037422f40cb8d3a1b8c377890111ea05ac2538870813743a47bc803327261a742f686b52a560d44045940902861b9c15d86f528661bc41f5816b013621f44a784a7125d026ea95814302d6026c43788bf094e232a04dc2a1019623bc47488cd0b5614ec04d94b0819754ac0a1816b0542032c496887b094e252a065c3a705b2077c29d80cb0cca05e62d580e38d4e1764066c80b1079032e29d863f1102236ca58881910421c543af80cb019a081c425805501e9010e019808b21d2050c2a2894d008617ac4a481790bae038a0bcc323064e23fc160889681c7010c2f589490a4e15144a680330112022c15081e31042202c2ec80e311fe0aec46480ad0b56250c4a883b90d662cec49240e38542010c29385eb129200cc0448545129a078c410880b0bb2208c389875f103218fc0458f7902f2250c2d485a71192254415c905f112e23b40f082d90f720e8438a820711b20f4c071913682f30a8402185270bd6252401980890a8a25340f188211016176441187132a56022c7bc94090422232415c845b11da1ee41d088d907a602c4424817907a108461e3894905420a242d582d112a20844111905f0a4a23b42fd87b921ed010e2a2894d0066022c150890f08562524021889705720b0446488ff06461b6428d85350a5e24ec4a184d70871146e4a480ad0466250a0f1c6512742187446c80bd123502b60f185a90a35010e487842b129215144a68033011254ac04590e91ef250241508143064e14ec056894303c2010c15d88c90b52146c2ebc6b50dae1344498451b8bb220243f5881d0a3617cc32840439ef200cca95890f085607e422d88ed028650249c9808b011215144a680ad1286252429d8099064e090487482a111fe0b4436c828900850f4688e887e8087067c0218f451eee3d9c7be93a529ae42ec3b4404387420b641a081ab07a215dc3c9878f0eba010a22dd1090776116a056c5d709b60c9c0fc863f1292148c1888301061607d40f9910920da006c46482d111da212405683a707e605a416c88d90d6a21fc9dd94b08baf07742914545921e50247bc955911b20a842a2855922a218a449d4545a8123de4aac88d90066022c9c982a10286151444b82c305720b04abe8949119223fc18d862d128616a42ad893b296e14a40e287e90fce1ddc40382ed0bb2175c1e696151f5918b621c85fb12bd15168e18545127614dc2968949128617b42a4454587f218b42a29627128617b42988948a387556446c8099035e24ec1fc862d080a145406280d71249454629385630ab2153444b893b12860c740d781e1296544de0588848a23b54ac0a1816aa1ef447c46c501986160bfc114501184fe022a6fbc57d0b8e492a3accdf70eb257b27e8c7450fa11d4608d935f02b2000c0be8751267d3e7600f929528b93d8621e92349e1f00ec9c6840c84071ccc3d4943480b30164750820308e643a480c420380b23a840a18f9d04061f54874952b20323d8470fc4b92bc5080e02c8ea104063c3c808919100b23a8470f920b21d20454ad590189c3f3c3c808879b1c3e011c80393d702ae056c80c87551ec13c3e02c8ea102863e7425e80591d4244fca968f611b52060a101c1431f39016602c8f9d275a3c3a02cc20321ee404488d9019096a1eac3e287a7232247b402c843d24f611ac08f812901c23d840c195dd2a023f4202cc7af0e421e9c8f6803b0816107470f8047003e016403f80e1211e3d8288dc4512d9943de87b90190996080c888cd970f4d43de92c87990f4a080a868c3b707e141c6127925c8e1b56a4a03417f84ce05fa101c8371e1d026ea3a85d88087190c0f08203040e1c54010927d033e010c04d870ca06f198433e9031a8e6454259dc6090c1611741888524966f0cb4aba4adb85be0cb418b437186e20d9459b4ad98c3e44dc9d049ffa23a446a1b4cad913fe129c56d435986b2) (q (ReplayFast.packedGroup 6 0x18842c285b309d11b964bc8a2f06e62a6a1d7c6ef121214cc4e48b11178a2e645d68acd1786120c1d785b30c461b92377c895112228e4531897114da29bc5138a5f075e16cc24086190dcb0dcc4ab461b865e0ecc30d85628dc707c42b146a18d4231ac63f812718ed1a863508d6302463422350c12502523402335c3b3231a442232ec3b30699194e4b289d5094e275a328c5f9069918b6315885d08fe2162315c867123612044984629931a265c23f898a8c3706843504617aade53e22f8c32f05be0c5c0f4c1e903ca158e05a95c482ff07a40bf45458cc20eaca0d883904924e5226dc665106a0a34a13445bab564c2c20a414b88b63ff40a58fff0be2446c7c8414b896a11cc0a58e130be23e4478194d91f16055c2b1445b8296384c22d917f1ffd116e2a2807d0296384c2f8845b1f21123e19890e32b824efa0a5c48f0be23e44076814b00f1123e2f88f911a863504247802f043e082c800814b0c2e5154aff8f0302ce3d5c23b84db2d6617840d595a12009185e0a5848f043e082c781861709b740140c1900109b606ac2e585190a4617bc5dc46179e06052c247821f2002082c2f88f91099e5acc2f081ab200a148c2f9c5192b422ea42528a0c891f123c2f88f9102961f2a247cf0300ce013c247845f09b60a1c8118ac4891f123c2f8d3ad1e0512e60af84b908e64a6226dc4db20091766b2587ee8baf17143278c2a8ac7497c7ab454f8ce6468228dc4551595116e74a845b0a9e158c7ab445b9d2a008c040824128620454781851b0e2e1e64923946f07fe100407081f9087a137c0d6845a8a3741f4a4f851b2475158e781872320fa527a2a7c7270f3a158c265854e8ac71c9c3ce870d0a9d154601193648a9f4f5c7ff44db8092158c210932f0bba3ff421884db0aa212cc7ff8e9508e643bca7e854f1f8a09047c8815f0afa55e22b1d4812001154602485dd0862136c2598fff08e6153c7c8945320fe4d3a2a7cb8f03061a9411f4545a1d23a5228dc1570eaa3d5a26dc14b0862132426581831f223c0c0af913d2a7a1f5a22dd2db1f89052e210814b0f4e116a0a5c41d1ffa46443cd84db1d2a482c08a95ab1ffe052c09f8f91074a3d5a26dc41d1ffa496491f8fff087a5b347c884bd26ea4d147ab448f82863e4222dd001263e401221cc00d1d4d0fae011870b23150f4e32990d30c56166a11fd1ff106d05fe0f2801a820715dca7b40e3897611a2056c4e702fd022e01391bb217d022627384e32079010e07180ad008608fc0a18033272643a4a95808b0482022408a81030aee0d0493340e3815a010c11f867b028600cc9c990e92a56022c1208089022a040ca048f511dae067c0af80e31ef50f4641b92a3216d08fe0a18033272643a4a95808b0482022408a8043015a040ca04823e877b15f49c8423f848208fc005819f1eaa3fdc1de8efc847f0f4411f815f1db50f4611f8f811db6038e2be80e2847f0d04b1e87430e7e1dac3ea93471c3e415a081d40902063e347a3819f1f823bb42be80490522058c9414103a81219ec7c48f430aee067c1a0823f08ee1da43a0810302c63ba2056d52b21d23de40a183d11f423cfc23a80ad1f4e3b9497e804905221cc404b43d1a1d23de4019952b272606ac1e88577097a587a1e8cf650aee4f340af8ed287870a447eb43a5897a4dca1d1c41b21c90e867d184e31f090d461a08f708137026c7d643238bf2442a18fc4d9034d0c6e68f87f486330fecb0a809b1f790bbe22194c1091d0bb6014915a85d315dc8e342b9944628142d58a248447183c2fd845684230b442b18702838b507c16841af8a622a520bcc291140e28042d38a0281c70a44a5540cb8196038c549852b152d038e29c8533181d032e29d852f0a6a2a4204dc09b1f1a13947d740adab123b9204dc4e109c63e1a021d52b0066022c8748f7927265024150814300861a741a886b50bda026c05680e30d3e199c065894712961bbc496816b094e21ea065c2a10d3a1ad4071869f0bda09040d782b90195038e319862b05de23ac49c831b05d9032e34e86090cce038c0e286670cba182406583a1074622da065c6b502f2032c4a788cb11de1bbc2d483570862158c8194179844605e446382111185088e4a789450423153c21c41c58d3a1ad4293910d0872084429488e7118607144a2421191ca230449e81c58f72453cab440e38cce197459b869d0d6a22d411188db0746509c071883b0a4e1fac119910d11a6071446841af878e1a742f686b505420b4417482ef0d3e18240d783a104225564443831f20d214c446942118422235a177c62b0c6e235a174c69d0d6a0c6c174869f0c6618ac475893905db1ee41ab879105d90ba618d82890d3a1ad40d787b906ae1e4c0d5877905da0ba40cf93a50aee431c6c141af8cce197430486b5111223bc1d2906911ce14c4065c5a701c502b604d83c721d23de401993930d3a17b435a952b06a25024150864d015a0b4418c832301962224a58881b0eee0bbc0d788e5221a18cc34f86090a2641a420d856c86470d4418c832307860e841d288cd11de18dc333869e87871a7435a8211110e14ec18f869f0c2e17ec3288821101617641e1906927f10c7e304865d0cce236c07190690b4e234a18cc69d0d6a23a406588d504233154aba40cb8646032a056c09b064643a47bc80332726) (ReplayFast.packedGroup 6 0xdceac78f67023e215a17bc5eb07b908561ee80b1015206bc08885eb07ba18dc31d86ef05ee073c04c81af016202d416282c7010e1b943c885e50bf217f47338191030a0fb41c2845d06e608540d683688ddf18ec05c86310c6e17ec1ee82c7058a073c0d780b105ee4dac87485a10942064437d833506161f9444385250ad50f760e781af01720cbc1ee86370c6218ec05886ef26d643a43b488569133262c4d5836513a51da62508191110e15bc11280f4820304047584215958e1da410a46ef8dde10c2440c22101e91bbe1ee863b016a02c431885f7035e0b7c377856f0582418c04388808fcb1b9410a89888ddf010c0e78191016202a40d781692b1e1bba110c22126b90f761ee819108610f7619780f5065e1f940d7936b0162447c0e780b9251e0f74377c88710ad0d467b890211f5a3c7c1a886ee87bb0cbc44c821707ba15b4467c1f30599226632b95730df212821eec2172d4a0b7c0e6935d0ade0f7432b4887910e32f47364887910e3d9c0918f44910f047408b8fa28fcb1f94443488b89f615ba443c1af01620cd4197911f251e22063c8885690e321c48f281aa90e319dc33a903e909727cc4fb86bf13f520264ed88090da21ae44f0480993ee1b5c4ef47e9937a272c23f89c08dd70d0437547e5865e447c3f2821701e91f9619780a90162447c0e781af01c21f94b528d8f1a1a4a3c0888cc91906130c677934b00064d7a3f2c2df07ba4d749a047b986821bbe0ac89608dd709444c341cf8a4e0cc40e746e5939626a41b2898887430e841d789790a5e25ea1d7c53b13d50e864be89f10a6227b20b4c3b702d1073e3f2842b039e02c40d787b90fca0b1437786e501721bac35183a10fd21ad437983ae8fd745cc25086f322561654aa9460587b6529a1d0c3a10a4e181426b87eb015255ba375c3a10c0a02c405481af0fca0b1437786e50a4e1bac26b956f0fd707d428f46eb92221bac3f4c7eb10121fa4424c9710a662712404cb550a6629423f5ca270a662b223f4c3632661073e1d086050c7602c419781cf035e1f9437780b90fd21fac403c0650eb91fae29387eb08ba183c2f2840b0a151fae37d82c5137e2d4c327818306c62b123f4c191065e0e8407a842f1ae918160d783a10fca0b1437786e50c0a02e416f91d3016a02c40ea928f03421f9c49e87e903221bec19a842f1aea529a3f4c92911ca1b043f48461139d1fa616287e903060d8c45447e987da43c437984a10d411f9e32383b92ced1b3636086cd18391f963dc83a10dca0b3430281cd291e1bba3dcc6ef0dca0afc0f987b90a761f86299893e8f7353ac44946ef8dca1bbc15f81f30f72032a0f9c3b50c9207ccb3b47b98dde0afc372852721ae22544a3878f8a622502377c1af11d61bbc3c788ae82d304440b44791876e0f6cac78e668f1f08d4463475d832203d2377c6e50742149c0e682c501960d3429146e58742085c9a083a103920b1c302832f05be0f6c83593588c0b0e8429380b9065e0b7c26f8605058e085c37783db20d61b9453584228ddf18141d082172681181626f83a1017229ac3c984df074218140df82c50196158c1a6806500a518161d0803909be0e843c9878f0c0a10bc0ea81a101961924b1646058742137c0ea81a10f1e06bc37792d90162137c97881d501724a3c08586050a4e143a302c49b1cce1812377c78f09be0e840d780b905be43c432480cb0162178c379928f09421a84377875d18ee357c04781aa8f1f137c3c8878e86e70dcc4b7897f06ca25aa1b9c36906e60d8c52a4793921a14e4446479187420b148e980b914d60f6c29380ed0ac6108c0d096770c9250623c7c3db09be032c386c6490cd70d34b3b43a1865e447c2fd85f7016250ccaac94f90a4e06bc16f866b2cee43c41dc83a10f1e147c3c8870d16ce278c6088c13182a0d8c35b81828e1b1c3449c47918eba060c3c8852d2a411e464a0853915361adc54e478f865e447c2fd955929f2149c163822f0a3e01bc3bbc6e5176e2ecc2978bb48dcb1f8448443a1865e5564a7c852707420b1c160822f00de2ada1d0c0b101520edc085832f223e17ec05a94332ab253e4293851f07b6149c06582c5010e32bc37286ef0bca06ac27183a11d0e045c7a646ef932a14ac4c8466b816a02c419794f92ab202a416f80b9035e50cc88f85f702fe0d3406582c5010e0c2c2fc866b0dde1ddc372c78f0a5614e4372478f95d626541b38aba8eef03843bb943d0f1e17940d5478f89c63a1c70291631de91dde1628527066a1bec2f184a10356138c1d08fd51d0e049431446ef8eba085437785e306691bbe0708191287a5a141f68183070a1ddc37787630a7214b461246ef8306149c377864f12aa1aec55246ef8a5a06b43778fd48eef1ddc3bcc9ed0a5a25f23bbc5272bb614e4848924320f51d763ae836506e625bc29c89b28ebb1d741b1897f0a7227da3aecb6b0a5a2952335c0cb058a19ac0c883ed195e1d74328876986e60d8c5b4475d83060e14389870d12691c4e60d8c190d762fe2386c533111d19ae06582c5066a1bec2f184a1022219ac10a88a88cd74784328c9e7135e0d944c7434d83de186a0d7c32f07660d34328911e8197032c54c8c17035e304230dc1f50ac50d361d9832f05be02c4335834d0c02186c90990f28e17121424189128ddf12142418bd089d3)))) (q (q (ReplayFast.packedGroup 6 0x26644c985ab0a42161406685d486a302e444c88cf09420d44328847f1d321bac7ad4651936a08d44cb44db835e08541c48849016205a43f3836507be09141c480b110a10f7e26f80b902960f7c3288997131626644c38983132a198435b818309b620a4837958711a119460a588db0b46194446b48db829609240d546518bb6194246bc18310ce21a435b886491a70a8c42743df8296137c197863110a209240d585a30dee195a1b2c84901620e2410a87e702d206bc1b2814b07be18c4aac88d703923c5c469898312d60aa44c943df829602e419783df11af26bc4d08235131d0f7ea7c81c907be234e12481ab09f619461238ea687bf265c4c58999130e260c4ca896b0c461adc26d88192b090d96058838905ee06bc05c86511132234c0c883df06a24bdc230836491a70cbca7c81c111a523562ac833091a706bc1c480b1065e03d42b180650dc90d964d989f706ca2652468d1cf1319233e4cd89a706ca260a443c61d0c4627da102c32703be081243ac53b2b09212e2308864909302c487a4351935a0d444ef47e5909227223c8c85f10ca14e442743dd81620f72377c5270a3e50622b5c1912c850f760d782f7076e563a1c4c2f7076e06bc08a958f017205a41c4819107ea1bd41ee811505ee482ca5343dd822a15aa1c4c11505ee0edc0d780b90712563c37783dc8ed31da42408485175d1da65ca848317351c2e385848109062f4a385cbcf090a2fea0d1c1a30c291bbe08a8389065e482c07a469b822a1c2c31544a794e612145464389835e1f9c17b83b707be0e2497b80b9094d182e230894c894f0454ac7843920ca17f4305869b094e238c4898879126203ec24283671ec9129e37784a7129e118448e46ef90ea1406230887c8873247c19a88768713045405c849a866b129c49342f7865e05a41f7967701da06bc0c2818b2b1e064432583f10fce02e43b4833505ee43a4250868918ee0a0c7d288a4866b17dc88f86450c960cd46208ce3048a0da49d581c314e2080467785e720690cd608e82f70c9643a42508689190e31cc141825f06d10bde0a18500842b05a4b2b41f184a20e220e7c185037f0edc0b641b7876a07c4b3b4169866a0cbc0df80b929f246e405480b121ea1bbc0db81cf035e08541f6816905ed085619a832f037e02e4a7c91b9016243d437781b7039e06bc96c821501da0bda10ac335065e06fc05c94f92372108c10a435186ca263219ac5eb065e06fc88f85f7017253e48dc9559015202c487a86ef036e08540e781af05be0cd41f690f101ea01bc032816905ee159c0f7856285ef0d4400682f708710cd619781bf017253e48dc94332ab202c487a81b7042a073c3c8884b0fca0cd41ed94a7084241240068ec4866b06dc05881bf10964b64197911f0bfa0cd40c890650ca5212e19781bf223e17e43f5c3b907091f9642586cb0d6e27d23c8c1bf2ab202c40db8864837f06dc058879125ee1f940df88648fcb02c40db80b910b10aee05480b505760ed42f841bf88c206fc0db80b110b906fe19781b7016208540c8875d100e01bc2b1842f037d1e4619781b7016202a405a821507da03d403780650f221bec00d81bf816a06fc0d0962d0c96216a3c8c32f036e02c410a83ed01ea01940d780a902d20b7c2b181a10fce43c43b4c64b0ca50bde17b8e7e8ddf06bc05480b12b1e0d8e0c281688397003478f41b786c6072c08a8605036e072c0e7888707b602d405486ef0be2359c677811d190517c619796770be25a8416646ef885608520dbc5eb036d181605a808683ab06840ea45018fd614045c18d628a0304a408e8cec836f1da408a8215035e0cbc377863b29f207042ac84fb0a021e4418786010c8e1f94302869f0dfa4b6419a958f251e1fac46780ab036d233e6af81291af11fae189830f18fe2fcc0908c768c0b0cbc3b486ef29f2070431d87910fca180405484fb022a085405c84a10d320fb4302956e8fcb085419788070ac51e4619787690dde53e40e087908f73046c769479183960b341da86e32ced1da60e58115035e02e419782df04322cdc112911f0eba02d42fb84a1010e1e4483146ef83960b7c81a86ef0ace556490f92f7034243c2377c8cf0397045405c81cb032243d424d832f275606bc0e782c503960f6c0c283ed0dde0b0497b87690fd61ee40908c7f0fca3ae23dcc32f1cda1ee45f947eb839e31dc75387e5acee1ee61a685668ed3072c0d781850dde03b412080e10ed204a408f8de5003e45947694769839606bc0c286ef01da09040708769023a37a400f91651dad1da6711801f22ca3c4a377c1152b1d181603280f48397045405c81cb06c643d42b5c49f1ccd0d8e08a81af015204420e5c115035e02a40888115065e55d494781cb06c602e41eec49b1ccd0d8e08a8215039e06bc197875d100e1bd496c958f212e221a10ac1af07ba02c410a83c710ae23c41b188de85ef39643dc8e6c842b085405883dd065e447c0e781af01720bdc2b58191030a0fb4ac78183251e17ac75387eb1ece40a426094568ad70cbc10a81af07ba447c058928f039e0b142f585e50bda3a9c96c8ab52b1e221c42843738ae2520a17bc32f042a0f74162911f058e073c90f81a100260bdc302967685ef1914324856b1acd08561ee86ef016a0b140588087039e06bc10a82f71d4e40a41b985ed25b1) (ReplayFast.packedGroup 6 0x22480a83df085e51fa044c18500d60ea41c481af00d20e2c1c6837f07c602a417a811100c21e1c21082151fbe40fc044898e875301a41c5838d010e0e240d78ebb05ea3a2c85c87871d5d06160858169071206bc034838b071a0e3c24183a9094e01bc0358185010e136c75f8e991d760f8c2c48e7d05ea131c74581ad1519136e1c481af00d20bd426d82672ddd136e12a8fea894f0e240d7806907160e3419780f5016a0bd41f180871f9240541338e98830b01a41c681af0216120c03780a905ea0dfc1b18111071e0614494846188c2245210ac0610429120e0d7806907160e341bf832f03221d74037806b29fa1e1c210842f01520bd44ff83d5059a04440f980cb06ce17c21d4c069071a0e3c0c540b18e1602c2085c389035e01a41c5838d071e042c0c880b505ea021c1d444818c52120426d8ade890312142418ace88ff1204253848308fe25ca240ca7b151a12044bf43a987be062c280410b854205a41c481af00d20e2c1c6837f071e0d5419780f507ee02d405482f500de0e7c1db83b9076a021c08583a9030a14040c58563084210bc2b288d310a5159624281e9123214d448a4563912e0a8c46445019a5e14021d4c3a903160a8421784e9915a22bc441853b02b90ea61ef842f075105a61c481af00d20e2c1c6838f065e0f9c1f280f5016a0bd4037816909d20f7c04383650316140675d825b1d1513a61c5838d010e0bd44ff83de894f129c4ba44db89022b521efc8a7115e1184451416980d20f9c1ec86fb00d20e2c1ef82f50e1a032c04c838d016a021c1c4837f23e605a21efc567206a19aa1eec56f20d615920aec89b1162227c457886d1166220c30c86b702b906164a68895127206142c481ad1ea90e9e1d4889b074e227a1d4c89b115a22c445788b30b56186435c8956871301a41c7838d0172127a1b3cd0d1afa320c677949719910d9612389fe834b0b7cb3b9213034a006a1a6c19126810a4e149921483ab082c0ea41a785ea069c2b1416982d207a689381e91cda04947a241e983d2449a17bc64b087108569748faa83d3046c08f8e7e835f01a41c7838b0b41062e34d862c830b219447580fb10f905a6427885f035a2142096ce9904863a2a066c1910df60fda058c9e7139e11fc4ec406980d207a4197816900d20c2c1f7818503220fc405886e701a610e2058c0b1065e05a4034830b07de062c0c2819107e206bc05c84a1019a55648ae86f72b1e04b410a834d0d360bda1a6c1a10dc50bde17b83671eca03ec437886b055221ea17bc88911d20aa445b4215865e05a4034830b07de06840c581910172128418981af02960d9c2b181b70d3623bc47488b70b56405a096c32f02d201a418583ef035e06140c581910172128405888ed025a18ac10a412d865e05a4034830b019a55640d083f10dee04b444b421585ee03ec43f412d815202d403483131292006c15481b711910336066812d035e23ac197816900d20c2c1f78191035e1184471412d819a0cbc0b4806906160fbc0c880b107e21ad40c2834d090a188c1b3821510661d2c096434387520d0a096c175025a03ec2808878869b0cbc0b4806906160fbc0c889310c16033217bd58f1eb5033605c891b065e05a4034830b07de062c0c880b90942244c058832f02d201a418583ef031606140d780b90906033450a8b5f01f60d9cac78f64819b02c4241832f02d201a418583f10d6a0fbc0c281af0172186406682f70a660d341b3814b040203b4711434d81720d345ad42f78d6a120c30c958510362004470821586ce19fa066c9fd14a60ea407d83670cc240c433f40b1816205a4034832f06160fbc0c581910172085442e40b181620cbc0b4806906160fc41f7818b03ba0c4c0d7955922ba1bdc37881a903420cc40668563036e0bdc46a886710c6214c434885f09d2218217bc56927560bda066c1a10c3502c6293833101620cbc0b4806906160fbc0c587908163149c197816900d20c2c1f7818b29f2070419880b10ac607d421587e48163149c198834d074101a6066852706620334054816900d202c217bc9710dca267c4c482a3029501a6293832f045643e40348063037502c606680b107120bdc3c8435186a21de44f2435186a225dc295897886a314cc29c89e285ef0bdc21580cd0a4e02c41c490d50fc90bde066852701620e241d090d5071202c406683a10a4e0cbc17b911f0bf6147a17bc3890162033453283a1017229ac17b80cd0a4e1f9c0b4832f06a2201c287856286a31bf41fa80ed19f50bde0b482f6819b0cbc066863706a21bc432b435182d2033417bc35105ee02c41c480b910ba118442c435183221bd41fa42f7871202c44ee8389016202e410ac84b10b103363f382f70712033405883b70387034c32940cd819a0f74058838905ee0edc10a87e702d206bc0c8856b07ea1ad437c8853065e02e41cf93ab06a20d944d7896713d2273c4f2888702ba25dc0e1901900de270a1b2c36510c5057616c863f03be0c9cac28819106a1c54a0d815d02c20a3479e4365865e02e41cf93ab06a221a42c285ab0a4220f440585d286a326d44fd89a713a6279c4f989f70cca189c2d586a710762074ac2897f01ea01bc4e540cd87ba21240588389042a1f9c0b481af06ca137c1ef88cf09b60d440c8856b07ea168c35a8651019a16247d28e9c819b)) (q (ReplayFast.packedGroup 6 0xeac2d3941d0f0a506a080c11b023e31aa031c06907b20f9405c806b071e0cbc080818514f6072405a80a902fe59dc114860300c6069a0c2c06906aa0e3c0c880b902c204041bf8b610dda2f9410a875b02162f841c58ad501ee0f6419782af064e14ec07a8055040e07740f096770c922f62080c0f70dda1bec03483d90d6a042c1c5837f071e0cbc0808abd16de2dc40c2836914a90616034838f06fe040419782bb16ad0406376806907b20e3c0c281012cee192c5fa4101862601a41c7838b15da0cbc05a80a902020d9a0c2c0f702c206bc37686fb00d20f6435a819100d60e2c1c68355075619940e78819046a1a9c41c8783283a046c08f8185057259da0c2c63b0c0631ac17a818485730644197831301ea01a417a80a9016a0f640c8806b0c760e2c1c6832f034a06147414235821601a41c785ab0b4e08d41b28b3303e6309211ac069071e0cbc4a182df03e641ac52241cf8f0220d415c40f782c206bc37686fb0d6a02e4085806906fe0e3c1aa82d9046a20643c0883501ee121461682b916d903de5ef8b5d0cca50741a180f7039e284a16ccc29090a2f6a11ac161035e1bec03480b9071e0cbc11a82d9090a29dc15d8b9685b31bec55082bb177d08d6034838f01721bec11a8161035e0f6435a95850a660b64242870d17a90b6637d806907b21ad405c838f06ca2f7211ac61d0c322f720b0c6ed0df601a435a80b902160e2c1c6837f071e0d5419783a706ee264c0b08235134505860348355071a1ad41f283d90df60cbc1c7837f0716042c05c86ed074e0ddc4f8899313ea27cc0b088190c3207cc16c897b0576271a16cc3af2b0905861d5863f05b21e0411a941d134603dc0e7829712d207740f3816112f60c9c38a4377865e01a41aa838f06fe0e341c5810b01721ad437d86ed074e0ddc4ca89971332186433083ab0742206441a86a70a42169c4c181f313210e864ca887512d60aec4c4437786ee0cbc0348355071e0dfc1c6838b021602e435a86fb0dda0e9c1d089fb07522064207897f0576272a1d4c665075620d411a86a7134e169c0f989ee874319842c3867d110e18644e84377865e01a41aa838f06fe0e341c5810b01721ad437d86ed074e20bc418881d10160ddc0fc83a9081e35ac11a89a503e60e841ee440f8df601a41ec86b50172042c1c6838f13ee0d944e943dd855e35ac2c389ed13f2169c2ea43a9932a35ac4cb4377905220d416f832f00d20d541c7837f071a0e2c08580b90d6a0f6437d86ed074e0ea41bb899912d60eaca0d906b0b4e26421d4c97f13f641ac1d586650d4e169c4f74377905220d4197806906aa0e3c1bf838d0716042c05c86b50df61bb41d383a913020ddc1d5941b03e6169c4bc43a9865e01a41c682bb10ad0e9e4c389b1136a26dc4d589b30b0e197c443867d105e20746b5896f057626a21bbc23512d90da6157853b064e0d94410875f10160da457d81f316d6078410380550eb90da629d82af0b56077c2ea824f22d50d9e11a8b34857301a41c78355075619941a1941d0d4e03dc0e782b9144607cc2d38a2086cb01a41c7861d10ea5614299870d1841085633287810686507410a8a16857701bc3ae41af835e01a41f2819107160e3419780f505ea0e240b4812c842b03dc0e741af80d202a405a86ed0df6042c1c5837f071e0d5419781ae83ab102c28841af874e040432588a4821701ac46a810a825b04b4123824d1f91061644e826d0a2504463f5836882030ed40db942881f73a843398e9c80d702e403540cd805e0752058c7690fd101ae05a806907160e34043818500d6103c17a8111035e0e3c05880cd01f606440c540fb9d0239ec2738e74819b06bc088806905ea01ac05a840f07160e3404380b101f606141c7832f05be05d40c5821507ca0f6437c86fb019a59dc07a810126ba07ac3bb4215865e01a41c7837f071a0e2c0d7806b02220bd405a840f030a021c05880fb02ea0b7c8f9821507aa220210ac2151d1239a47598eb71d2e046c12d8673132d085642b811b1cde139c73140fb990e31bc2738c7a816301a41c7838d030a02c40c880b50716021c035840f015204441bf83632b1e085473d8e610886273c50880fb16b1085648a84431cd2395408d815912cd0616035890700d602d4207806905ea04441c481af07160e340438ebb1d5e139c74541698056021a088c06b00d20e3c1c6838b02d206140888191071206bc1bf80a905ea0d8cac78857024a0ddc1339702830b22c442884851145033606683dc82d301ac4838069071e0e2c03588a1042a01ac034838b02d22282088c11100d20e2c1ef8069071a0e3c0c58184842b16244874185822201ac034838f120a243c0b4858908c224e20b4c389035e01a417a96ee822301ac085c6310c8a01a419782df0662195c1f383d901ea59dc044c21326b901ae1c481af00d20e2c1c6837f071e0d54197806b0c62196c32b83310d6a0f9c1f286f90dd2153407a80b505ea107c043808906ca120445488b1113e22cc45588ad0c420eac2d389568113021c0c58e8b1d7642e4757406b80d20e2c197818500d61d741ef406b830a05a4034838b071a0dfc1c7806f00d6021c044848103221e1c210842f0152042c166811103e6032c1b382ba82170cbc1fb839f076e0ee41da958f09d102260c2810b071206bc034838b071e) (q (ReplayFast.packedGroup 6 0xbf432b428183d20c142ee8307053a226c140827f040b053c90541e19b32331404c816f9ed21dac39b90ac821701540dc8307060a0a7417e802f042a57cc2cb810b02de366466296051aca0a3c20e840b03c2077ca8a83ee83c30b8416f88b506ae22da0efc60d0bfe0b8416f8af115ee0d841af8b03092e26720b7c1a9060e0c1414e860d0bfe0bf417082df0bce154c1f8869902de075451b8af115ee2c04581831d0c4a08120eac2e105be075419081e115ea2bec5998b2f06ae187c0ef41e186420b8416f82b9165a2be457981e106b6189417542b985c20b7c367877b03060d6c57741d5946a290c3bd8a4482df05bc15381d51ae60a3c658416f860a18341c282e105be05bc5c88b4317262d3c5c38a5d064e1864102c36103bf0784175416f82de23fc0ef82e105be081459f8b4b063a18941b082ea840b186410286b70ec2208cac2416f85c20b7c5258a4f14b2296c1b0816e821706e410a802f2be6165c26f81a90b7a09dc15c95bb0b7a0b6466a8ccd0216317c2be905c85b316f416c8c8b190a15f49ee90c485b316f40d28da707d2543215cccc51b2a069464042298a3235620f4c78d1ab20a4465541b985720c1c11481f9060a0a742de85ff0372178419d82d903d20bdc3c68343961a2aa458885970a562c2a17bc307060a0a746ac95d519550b6617e8229060e08ac118802f00ce45da0dcc2fd060e08a4118822b005e18442ff82e505b21074033850b0372548a16cc22905720bf4183822b03f20c1414e85bd03d20b640e382f71ab232ac28c8291155d0bde0e3878d11350b662de81f904520bf4183823103d21e1c16c8d591a8a4c146a942d98f0e0d0c17b930505b10d0e3c38307060a0bf41848c331b0a138448342c9a60a32da0f4cd4d1b3207a46624229857207e42de860d0bfe0c1417e85570ac2179c2ee8229043e0b246ac8daf18ae0d0c1f88699015302a46b943439ab20cbc645918b0e561dd43c682b2865f00d413b9522863f0f2c33a8b02859316f415c85570ac2179c2ee8229043e0c1c182829d06120b9402982c90f1a06e444d42c9860e0c2402982e519560a440dc8aa885771adc35d8b1e84530c1c17e82290f0e0c14306838503f20a7418482c9057630cc69b942f1b090aee15d82d905ee139c0f48ca485ef07a465b42d983d23332164cd591a3235146a984e7057724d446085b312790ae62a5910e846b0a3445d4215805e582a103c0492cc907de16f82e5216507ce2bb917c83d301240eec28f2a5d075617082df149a0b8416f835b06d629220e7c4e71af50586a338935115224e4161853302c106fe1e694a4835f137c3c341a7805e581420e9514834b57b43f787f920fa1cb4b5494ca8323137c183830505fa0c241cc84e309c2310c0b48c488317137c66284e309c2329465b8169807a582a0b0c895112214ac447415da736193c3378712825b400c183830505fa0c241cc81fd1885044601a960a821732dc7138ca481ef23641ab88ec81530f2ca52408796f61b3c5fc4069810e0cbc07a806380d20e2c1c6860500d20f8c1c4806302160e2c1c6838f01720bd4054408781da021a05ac05100e9021e03482f5010d02c63f08946810f02e4031806900d6522404383e502160e2c1c6838f0153062c09683de810f01a41c5838d02d101ae03482f500d501be013914b080501ae035863b017202d4043806f0a2210740ea406f80d20dfc1c5806b065e064407b8087071a058405c806f00c60e3c301860f0c12135c26c91f3037e02a41ea90650942069c08840a985be59dc90981f6810f0b7c197806906fe0e3403580a9032202d41c5810b00c601bc05c855501ee06941fb91f3076e0e7c8a980870a4e0e3c1c5837f02ba15541c6838f094202c409641a7831604b20d2c3d511020d8c32382f6832301ac05a80b900de042c31d806907160e3c0c8840b034d0646210806906fe0e34197806b01520e3c1c5863b0216018c03780b9016a06441c5863b071e06942cf850c834b0f5430181a4832312841fb830b076e0ee4ac7819102c206bc03290d5059207a4404818b20a906be18581f283230c2c0c8806503e506462b684d70b3e06ba037c06b065e072403781cf0862018e034838d071e064405c806303b907ce18f801a83bb127c26841cf858e155c1fb830b045506be2058512834f167c40a83f8830b4acc289416184da22741fc4101807a102a07bc3b5057e0fda031c1910172042c034838b06fe1ad41f286ed035e058407b8063090a04040c28649034e28a456b8ad315722b446b583ab0b4e55ac40c41a7890a0dfc1aa8587039e081c8f98ce2830b04040d7816100c6121407b86ed00d20f641f286b5032202e4085838b06fe0d54b3b81dd069a01540d38587039e081c0c28a5316be35ac193853b2259061610a861917c60614a0e8bd70f0607cc41c8521162d0856330867d206e20bc1d5881d17c635ac53e42078236047c73b889d1f31073e15782a514f229f45298a3b0c3207cc2a285a714e9069e5148ad715a62ae46b583270a76197c30c83ab1032208440d88350ebe200435382070b8619f2080c191065e03d4197806907b20b7c83581af02c2018c24280b9122e01a41c6838b015202d419782bb07b206bc0b0806301ee1bb435a819101720dfc1aa810102fe59da080c169090a040448e8b51030b) (ReplayFast.packedGroup 6 0x32da0d3c02b0bca057462480611869058601585eb0bca057408085bd034e06e40b0950d037e34c466692e11909058601585eb05fa443c2ff85ed0caa1794308850d0b7a04040ae81a702c206e6183830505fa0c246ca8d7b073232046d08098834f00ac2f585e5007617fc308850d030b10ac206415d860e0c24140802b0bd600ac308860d0bfe0c1c18282fd221e05746248d7b0bca17b4a04850b1afe0e1432a8d89045e34947fa941903fe0b14138842f0d3206e20aec02b0c2217fc0d381a9030a179418382fd034e06a411780290bfe057432a83050c1a0e148878101005616f40e784e5283232bc9bf842f058a09c40df8dab0d3207fc0dc41cf805258446ca41a7805617940e781a7281202620e7d4091a6106fe2f28c50834f040401585bd0ae243b4a048c4282bb17b40154101805616f430685ff060e0c1417e83090bd617942f68c33070a19546d781cf034e06fc0f082c502ba00bc10a826b228a137c6b986990aee107408086751672163403c91130fde1c1c2518bf482bb0c14184830705fa30cc6cc86110bfe143469b878709c605746c241e1860a0c2418382fd1866366488786110bfe2d942868ff51a6d06fe01585eb039e179430885ff0586085ca7e850d19161e1c0308d84834f073c01585eb05fa17fc1828309060e17946198d990c2210bc0d382c3042e14348578d36834f00ac2f285ed0bd610bc0e78daf05fa17fc32a8d99221e184430694190a1a2d940d3826b058a34446b98699037d073e2168c57005617ac17e830506120c1c2f28c331b3216f417182df039e0b0c11794090aee322c8768d85007a076426f93e6839f00ac2f68daf060a0c2418382fd0bca30cc2f58d990b7a0b8c16f82e5039e07fc69b94091916007c0478d85007a07441358d730aee19d48ba8129292a33720e7c02b0bda36bc2f582fd0bfe1954182860d070a36642f281cf058a28ac51986c11461073e6d783050c1a0e14184830705fa30cc2ff8a57037219bc34c8697289a322c00f81cf04d634dc27195e8839f28ac36d8a308373295c3b186bd0d9e1b5460641a5803e5a0a0c8c02726fd05a627187588223519c0e7410b8d9a1c4a054c4df060e0bf46a684e309c234646a28787046205a2015c5bd037200ac6ac8cab0152354c2b8810b188a064408892cb18e1062e296946e8223137c6a981111a32062c27383a31a8906460158cab021631140208d590152354c2b885bd03d2024c9f48730831731146a983070612353487682811a89042e0f4802b1ab202a465581b90b7a042c6a685e700b2354c2b8818b1a8a06443f7858d09be139c10a8d18832315c43e99228831701246a9878709be49d42b893e8821735647eb8d52815300ac1838305053a18342ff82fd0bba17848878d4d070a016432a81e9032100ae1838305053a18342ff82fd0612042c05485270f1a00ac0c58c330bc20e1432a81911b5d062e08580a90f1a0c1c182829d034900ae2de81b9021602a40c581e10f1a0c1c182829d034a00aa15ac41d1175069628c88c2805715fc2938307060a0a7415a821509be00ac0d28c8a805700ac9059605083a102c16ac0b300f10ad62bf85270c2217fc2868d3703fa138c51f41e18216062c05481b9060e0c1414e878d19aa14645208aaf03fa329410a84df0b2e33347e593890ff9062e08580a90a4e06e41838305053a18342ff82fd031607846668c390bc208041c2865519b607a45238343148610bc3608a3c83c3042c05481b9060e0c1414e81e1040207a444241e18316042c0548527060e0c1414e860d0bfe0bf462b8c51051e17841c2865518b606461a1842f117e231c36088ca8317042c0548527037216f40f0818b056a315c0c88c350ae216343f787f920fa1cb4855800101010ad6100804103ba322c3c690ce8317335461c818b18be462c839909283c3042c05485270afe06e41838305053a18442ff830903c20444285828180a64faa0f0c5270b7a04b40f0828109c634dca4681dc850315fc29385ff0c221434096878d147d078666a8c39082e3292085c3070c221492054c1b90b7a0c1c18282fd0612042c05485e70bc2366466283991b2a0a3c93280412a5e1cc439b812d23da1fc43ba82b523163204088803509be57cc2c9906704ee0d6c6b240a9821606e41838305053a16f417e81e1085e0bac2f782d50aaa106c1f8831d0152315c14782d8815317fc3068699050202a46d742eb860e0c1414e85bd0bfe0bf418485dd1b3233141cc86551b3e07a4020857d117e231c360951085ab078408581b9060e0c1414e85bd0c260c242f785550836157422e9061063a0b5462882811b4d0b561838305053a0b5462b8c5b18920a3c2b882eb2c1a30d4a948c4285ab0c24309845d0502361445282d5279e09dc69b42d585aa322ca2d88368503010414781dd05020ad40fd82f6863b33546668cb70ae25834ab28ca485d715c417595bb2bfa312217bd2650e621cdc8f687f11006462c17b8d3b1a620f3c7bf884319e634a436484cb117d0bde17b857110860c7464891cb02210c7635e962e85ef36ac64283cb006a06ac13b95f285d7310c01291811fd21cac3ba8803056a1af442142d998a2316c30685ff060a0bf462383f10d320c7a140c04110561dba0f0c305060e0a740f488ba8217042c14081e0835f06bc84942b98bfe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x345467293848217010412692d1216901ee021807b083632040858309083a0c1ca34410b883a106c18382fd007a101c117810a80f75654021802b0c22183418383050c260c24645852508ba1acc03d870502e62acc054ca1b143a169c50c407b80860c24309845d060e18442928c8b01664cb401d8c8122ee01ec0294087883e5b4a032c02b0c22183418383050612019467c817119563564359829d0a4a057c0bc4065835a35240548d45005618342ff830505fa184c1848065099e01641c2865708ba115c2218bc9179a1afc5e54065835a062c62280871a3200bc054802b0bfe0bf430983090862108432c845d08ae25740329176835b062c62280871a3200bc01585ff05fa184c18484cb0862117421091771ab2443c6a6865900ce1464540418b810e34640d68d5321de31c4054818b1a9235140438d19007206c20c5c0a91a8a062c67c80871a3206b46a990ef18e2008ca8b94dd195633846a08251023a52ec04041ad810e346401c81ac8317062caeb8c70835b021c68c80a900aa15fc0d68527031631c46a282e1037233e40e78d4926d63384a5484770e46592c19241b9815235140c58c71195648740dc84cb1b2d073e0238023010e346416f9453024a1c9c99e91430e36137c21e963e837335246a281b1a37e0454ad641ad860e0bf411896048317021c68c803500aa069a054c0871a320c1c17e83092b7635340c58c45178e08c46a981b9015209040d6828118e106b66ac85710b7e4f9a0c5c0871a322d8c6a995bb060e0c1414a8d4d0056356488781e90b7e08a45954087810e1cc46ac939f1955021e65587651ab2021c120925c82bb17048c0412d8bfe51ea085c527005618442ff830705fa196428f80ca810f06a4043810b299e092c638889d0295042e18383050c260c2414a81e908ba2aaa043cd53035218442ff824f010e31c487085131a8a139c45440879aa632ac0128577049e07a4413402b810e05740c58d53025a353401582410216346412a825318e2052c01a832f0aae57ca085c15d010e062c0858d528317021c096815d0bba35320aec02b0486062c0ae812d0bba02620c5c02b0492057401582431a6105760ae90ef0bba04b4043802b2a8632020aec02b031601f40ae418b831606b4015824105c60b7c0e78557036207620e7c02b04820b8c16f81d1036300d41248c84835b021c0158241060e0bf411881b8831700ac120802f2be6087c096808700560904aa194fd190104b6015812d048e00ac120818b010e04b4a678d6f0a4e0c1c17e82df1a8a009c6ac81ad046231140e984df08021e6483e9171195506b60c58087025a00ac12094cf1ade351401385bd005e57cca91822903f2137c3f6418b825a021c015818b04aa354a0c5c12d00fa00ac0aec2611ac104b6293815d025a06b4043802b04820c1c17e824918e2062c68c41ad810e00ac120830705fa34c4642818b837253f4118412d82ba04b40438c7121de3462096c15d0b7a04b46458c5f0a32012492792492b1504b629382fd0bfe178432a8305010e00ac1208307052e53f411890ef1a6e34ec096828d0c9e290a0aec15d010e00ac121824b1a8105760ae81ad2aba062a0d6c0870056090c638418b8a4e0bf40ae85e1060a18341c28087005609041838297221e06a411582e105be0fdc1ca859503d20b7c0e781ad036228d20aec0870056042c1218d528217093c01540878056179402180870216093c642410b8056179404381a914d1021e02185eb0bfe17b430685e50056090417082df010e34c464281b9058e09440d583950726054c34b40878bda179430685ff02161a5c08580430bca17ac015824102ba06e416380870056090417082df02a60e4a085c0430bca17ac015824105c20b7c0c581b9058e0e5412a810a837318442ff82e305be07440e9803d0a15062e021802b02bb095463641118222099c1348d20822331b41328c748217094c63a4101804645c439887330f361c6c0c58400810f18342ff85e50bda1a62015c1010056184430685ff060a0bf40ae85eb0bca17b488783850caa021c5b294fd0a1a1e1c0dc81e102222b845728ae30b661b0c55682bf1581021e01585eb221e0bf42ff85ed0caa0c1430683850bca040415e82c5010e33346d58d950a320a445808b310d862cb2043c02b02ba17ac2ff85ed0bca04042de86110c1a07540ef850d0f0e0444043866f0d32164c13887ef218e042c14882c8821733146968c80810f00ac2f581df02ba17942ff86110a1a1e1c08881010bda07840ea82c3058a0bf432a83050c1a0e141838087085e1bbc1754087970a042c04341e19b3e4c146c441df83aa040401582c302ba17ac2ff85ed0bca18340d4802f04d608548a28699083a07840ef82d885d70a4466242d98c1a184c1488cb283c30a4466d41df8cea243a0eac1010ae200ac16182c5057a05742f5910f060a18342f683850bca01542de81e1035200bc1358215228a137c20e840b0b1a1fbc3e98fcb0bfe183434c82fd0caa35940ea81de83c318442ff850d0f0e073c088d467022202620e7c2fd0bfe195451f8aff164e2ca459286c30a66367a0dfc28902c320b48c5415d82c2057401e81a7860e0c24a34415d805617940ae81a7037354340308c84834f00ac2f5815d034e35ec0478c80834f057408085710b7a069c8768c792596) (ReplayFast.packedGroup 6 0x21cc218807900a212cc07091f50c9a566c3e0846c845f15c42df914683ab06e40ea8f468453077c79d81b91e8e010c73095b1042b099c8c542138a861e82108c5bf27c907a67a081d5811e07520efcf49281239840dc8f4703be56ec0478f4083bf3d1428c81b91e8e16fc76681df04820a443ff41df837250247308f4500c23d0401e816b1d9a14647a385bf25ea077c215842d0be5077e12a8ae6837317947a48ecd009206e46ef944f1cc2077c79d826f253a2d8c2ce8f451e82137c013929e83bf06e46ef944f1cc23b347a481df1e8a078698387670f52547a0efc1b91bbe513c7308527265e00347a041b99d9a3d240ef8f3b03723d0495c92cd1cc1077e7668f49253a42147a241b99d9a06e40ea41d98a0e16720eac0431cc1070e9eb92c90f3106e6970800d25a63cf20d9c41b081906c6123957b25c9069e23a943e831719eca62416d866e1be4ae3411387e6556c1d9810e82230bd401c962a82130f04afd40f58212457a079d1310b3d02ee002808480eb109425a945e80e701cc028804f2cc101ce0398075042603ca05bc4bb241d019630683050c260c2403284cb2a2e1174359817308710196029802b1aee01946bf806718923614057c571238d019603295710056014c0c58c790c1a0c141848d5d015e33a408e80b71aee132c0a380f50d6605cc0e140b78056014c0c58c791aba019c624801f256e3612057c12f0e0900ae0578065008600ac05d802300a6044408996cd016e069a089cc7d27ae1e646448c8a822317fc30982df01ea115c63e96190186110c239929081eb0c1418482e109964dac0a38112817700ac088806700a60194183830505fa0c2417080f5015e008c0c58c8518d203940b681b126d62fcc05d834118ea09cc38441b18bfe184c16f845718fa030c08a93a282db0c1c18282fd06120b8416f843d0886030c63e815326d631d45f9834101770bf41828309060e2fcc63482e102da056c4a940af8056019c0328043186900ae0328061060a0c2417081a7007202bc05d802b03c2132c9b596cd02e602dc0ca402b815e019c17e830905be03d4061806700a6019401581d500a610f401581b102f3167c2cd824109be01ba05dc0af034e00e4033805300ca17fc17e861306120b7c23c84570186038407a9571168e009c05d8179025245946584179804e06ca05dcb4700ce311c25a8443025206e2057c1df034e00e405d80af03b2045403385ff060a0bf48df81e10996054c24a84c907e6195c0bc41e180ce01946258cbf1b3634a20efc1a7017602bc21481d980ca17fc17e8613061200342938659294107560d68cfa834f019c0d341b18bfe184c2488456825b15f43dd411180ca010c088411382e60652088c11100ca023c6348067186a07540d882df18be319409693d109be044a0eac065011e17fc029857f0c22142c0338c351902008c86187a30e42317c02090b528de31b40fc9564822306c42bf805300ca18442ff80ab03aa142c64084e1022200e4a914111990217fc029857f0c22142c0338c3500ca00ac18382fd045e31b497d81ff022228b20eac065015606c416f81d9022607520ecc0650156149c0d8857f00a618442ff8513007249ba0d8c06500a618442ff857f0362144c135850b09be0904033808f186a31d40118577080259543d1866f0cf619d43908c7d1922317c0ec933f18d10766264802b060e0c14b6083ed053e08420d8c1b100ce01940ec808f00460904640937f191506c603281b1043255920ecc08f186906c603281b10156075663684e700ce01940558c3500465a7c20041cf8ae21eea0d8c06700ca023c096cc3518da31a40119351216d044e10c81d28207094c0cf84e70aee42dc17690b10f420d84081407b849a0fa2036c291049a1d3a033c07b039e443c30885ff00a6044c2888065036200ac0ec81f900ce04b43bb8cc5013201b41488c6703a901b666280990afa32041488025049a209a033c1d900ce01b48bb41d980f6073c88786110bfe014c08985110362019401582fd0cb2032c6628099001a0a4464095f503ab513c6ca41cf80ca00ac18383050c0e108411281ce822701940158307060a181c08941b180ca00ac18383050c0e06c4089c217022610840e7d1f5053e073a0d8c053031631e40328cb700f600ac18383050c0e349414f81b1084208948fa81cf88620b4437c82b883634c1c3b387a92a3e35ea0d6c5270019062e021806480f7014c03d84210226361466a88371a6e02a46cc407b805601ec02985ff0c2610c426595088227014c0329361042e00bcb02407b80f63442054c7a70f364a8203dd3ad19a9014e032807b00a600c420e9173081610f48bb803f0362062c0548cd5252e3442054c2e505c200ac20e8309060a01ec8b98031081610f48bb803f036205c4089860d0d66184c22e83070c22149405481ad22ae32720d6c41d00f645cc018840b087a45dc01f81b1031606b4a22418b86120c140b8860d0d66184c22e83070c2214940158d071b26062c05441b1805610c425983090c26117418386110a4a07dc07696d3022a051403c8217168e06c40dc932d1b2506e623984890f8e1f443968085004a1c1c2be8d3683633634a228d98835b045409281170e0a45cc675418b82be056c9c18c9680a70c1c1848053169105e63068305070a00ac5bb8cdb18b6)) (q (ReplayFast.packedGroup 6 0xbe693c916c821b058c08f934881a30544a0280a100664da40868ea902e20c9406880d90c7a0be405f44b78d7a1b0c4a641f59f524d1200dc1ef03ea006a253c9370a72251a250c4732459125e9828fc689131c8ca0b448588e64fba241c5bf204112062409051202a171c82b44818902404c2df90168903170c2e6905288ff0c0c8de447184c20a3c013931888db11ccb124461a77243acac6445d8bce177434e443984a2052a20fc02726dd103e751867b1d5d101e0fb85ae86e30914a114365829a0d92035c2732aa1018e031806a86df0dbc1b843f7804e10020c2c41d03090ee61dc965a87e75a948fa43f184a244621f7c0fd1a1d0f160b181b8870f18dc33483870d310a6e1e2829a87530ea4148828d1e090dee391907d0f4a0dea1f2d13b21b10f7e00f916884ff54b413f43dd840208c2140c571050248321ecc02707fe1e8c396924487ab013c22e437782a60dda1e0c4bd1b510ebe061966b017d0eae01c82f504f2051442243a9a01e0a2c79141cb83963c221d3c5191846324a1d1c64f098e2eb21d0c331220e03121cfd4352ce61eba1ccd3f521ca10f426f966909190ce62e1826103ba0a3c00090cc82130ce4084402b80ca00ac0298d02872f0f1c2de82b105550e56a5f87b287170cac1c583ee8727039c034427184e253f21c2c02504c6020211dc261051659b42bb80050002409c11d428189c23f62109c7f7282d0616018840a814b09e42cf406f814a379c08a838500de06146f441d58d160bd413c94ec830b110c1ca40a5822a0e140378de9014a06146f6825503aa37c42678dc90862106c6f784732b4237aa0eacde91bda37bc23985d91efd04260f38108830b029408a838500de37a40948de5188230fc0c285070346064e13c85a2830b00ecad98deb014a04541c2806f1bd204a46f28de1032607546f1822d03fa084c6f896270c9e0612109c68b07ce1bfc381847f066218bc32c839705fe44ba0eac3e3158609cc1678d33032d064e6f0803b2b6637ac0528115070a01bc6f481291bca133c6f896270c9e06146f183e31246034c9bd8192830b0a842e881fd045a2a7a052c03b022a0e140378de90252379405285e50bba17846f18deb1be2589c260864f030a3784116825903fa28c45458597085e10320c2c5dd1bd617846f8864f2c4e17946f192ef04f210bc1238adc814b04541c2806f1bd204a46f281851bc202946f18ded04aa16f46f795bb057a37aa052c06f0bda02920c2cded0b7a04541c2806f1bd206143398df10bce37ac1408dee830b00946f68255007606146f685bd09be368a037c4cb00de43f46f3406f872616f40ea8de109960e646f1825900de5a1433782131bda139cb408592842717742f085990b2a37ac6f88def226213943528ae480df0e4c1cc8de30b7a07546f08025087a01bc6f685dd0bc237ac6f884e503fa193c109840280df10f46f083991bc60964273806e873317940558dec872b35b46e4439389960e4c6f184312d9a114421181ad1bcd0e4e6e481d51bc20b2e012825905950dfe2708c4e83ab07546f2837f1bc6097426590ff1bce0e3eade849a86ff132c87f8de7015637b42f28431253a108a0eacc41187e537c0ea8ded06fe02acb5d8de70d0e494c920437fa9be37b46f1837f0b8637ba1bfcde322c2310461f94df1bda19bc34386ad06fe1fe46f3872d071b009ca654389887a01ba1c2c1b9275a37221bfd24103aa494a1bbc2f51ff60c7a0d1c6850d2244e4283844d03460c7a052cded188230fc1f180ab04d65aec6f384ef014a19a422a869686d3301460386cf16f90d9e26685e90e050d96266956086c7541c5cf436183fa34f21afc5dd0861038e32780e286af14644ac8984869b193c25d8470868702ac0d543378fb244f2197c047082a146496143278482299a192c30305fe05c2190c03b08a238aa18fc2792b010c76239867323610c1680c91f685fb07ec010823085ef09349ab42eb804e1a54aa7859b04824302171c47327f90b868c8940d09150b7e21e9342842315c410842d984c2424c3f787f920fa1cb48558001299504068b8873710061ccc00f80410afa0a44080892b0b6d0b2609d87551d5205c2140c57127c9077e12d81fb03bd029617a803b1ff6031cac0902f0146027c92980a507aa0d1c1c94035806a09140d540358482091c74082431f1a00d4b0341d5814600e40a982f50896031a0dcc28103723cf41238249048a39840ea8f46858f171c10093de85870a2c864428185023d140dc8f3d1d9a55147a442bf8a320a346ab42bd8a320a343ff428185023b3215cc67b27ae110ca284281857a1ccc3d48281286a377a140c2811e760ae40dc8f3d29fa3b348778277057a3d247a38f3f0e621cdc2e18571051a53bc3f887752cf6163a15ec1b9103e3cf215cc2811e76398415c95bb1e810ae601380810e4641f40dc8f3d103e3b3214bc805213d0a061408f48852b464c7b4428183723cf40b78ecc84630104a37872f215508a601d95b283d311cc9408673096e4fec3fa41df8b864f7a0eac89d1e7d06e60dc8f4703be3cec0ea81e91e8a010c7308267011e3d0420e8ddf004a1f8ca8741e983aa06e47a3841b03d107560ef8f3b03723d1c66f82291bbe3b3402480431cc2099c0ea8f410f0e00c42058f4909be10f42b891731e8608bc7a285eb044a) (q (ReplayFast.packedGroup 6 0x1c161e58654891f2a0c24746ff851e3f5a37eca8325ee438c869935a8c7b0ea431e46fb85ea0042369c0290da51be697f951e8def4f8490d46f589c2107a378c7ad10060afa377c2e123da503a376c0252b251bae3cc907d01291b46147857d048e06c441387310da11ba6951951e8dcf1ebc372c73928f105c609d81708dc7008c98046318002116a00cc0190c611b7610791668b5f16bc3aa46dba9721c8c8cc46d9878a0242088c153022105060a087551d52422caee45af807204ec75485ae8daf12f48da46d389ce58849dc44618ae21182304c3150c1105c68c68ea92c0605c2368c00121551b3e07096a68d9b182c73746c780521b1622187108d8758743e34075809220dc250930b00e919fe33f90ac8d83375c2718dcc836b07f427181b48b0b3aa42c2467d8cce19f221bc0d7086e031a1a2c12929d2136a087c167068a043a35fc4bd17551aeea0a931e8d7315c499b44cdac921e9c98f40b5a1aa133405a468784b61a1a35bc3c90f291a9e23984b50cf6121a34fc0e5097a11aa2f8c4730be11a6e14c8b1c89eb011c09383c909ea533234cc5c305291a1e342909283af0cc488381d68d0b1fbc8638f688cff1ce40e7467d8d3e29fc91946778efa46ca33ac0ed0bbd142e137850a8cd709bc0ec46618d4a1982332d2cd0131198625d83688c6f141ca7c43698d6a3024b2091310c6e0da232dc3cf0cab0a3412381b12329194eb4d91292951194626f84950b45191e1fa855516f919160ab87550c5918fe146839689af11cc2e484d6872f15f41cb8f688c7b0a64462463b8d4a17142be8291260e0e5e40285b8841719dc1054385870a42f42d3435d82c608f4a9d8096855744c41b742a98dba0d7415486db0d9230aa154c35d0dba2e343608b888267051c16e80a308960e4c063410f8266043a153c2ab054e0e5c15442a791f60a9c46246378d621aac17f85f90ca918ae0a280ed2059189e3158627128e1b044a5462b926624bc35f892c857f171cb0042bd84920af2121c243057d0d9e869862a834752d40d142bd8b860af215fc5c7057d0c661f6836681370c6404d42a9855222e2318d28b02e5082e09494c480230044a364063805e0c44180820b2926018c935462d878a3b9c0ad8ed48a7714ec31686d30db22532316c8fd0d9623fa315d12521c6074a314d1df2992583c36d894e8c4f1b5c362894e8c3f187c498436f86de189c36c86c7129d189e4a386c3129514ee4a489470d9e23ea1b4c3690a76302c36c8b808a771b4c36886cb16fd12de99084b72c2e23f229bc19521a2066a15dcb2105762c8a253c793120d03de07b84a68a4b243c48686b71221129e0c194c926410dbe47d88fd0d7e24021b5c525094e14ec29b893881ef526c07b835b06d623321aec6dd220a30143618b7c86b30d64558836f16820d745a64359878e0d6455846258516188e020946f0e5e024a083c245020d18860199530864f0c9c8c5461f925a1b2c497461d808242d230dc02d22dd037e016945501bd039e01c82f5028a039ca3546158f5e1ce404b452b828e03b401780a129e23aa4179852a8c2704a487d8611a17a49ea222c129023e3b4a21fc445087d08ae0bf822a8c1f36c40068dd28c1b11d408f94608c1733c4097925f02ce339a304c02d2be10f160af83c48be701242f94607823a5532302c4fb04f2177c00c95808bff47249ae45fb814204bc98945f3aa7e4b3a03fc07f27fe06e22d0c5a1102d17c60928812816302c429d878e8bd3193c56e45259126223c29a889489eb58d438e443981420a84029803d04d60bd4292967f09ea50921cdc11f00dd0d1e1238438862f091c70d42cf803e1c92084c197033604241674045808a185418b83470735177e17a814528d9176e094814a8a4b0d2441f95768347141c0d144dd828a0c7c17a80ed2c99113e07695dc83271a540c943b381ae25721cec1530a490c86228832126890d4e34a815304f20bd41cd839d07660d4a224c4a50ba91046227803d0822137422445d988ea5972008c01129451756a9f93b48ba70f8c9d845b384e651222d7d28b02e116ae8c884868b4f04a43cb45a1a34a1cda1ccc4750731166628c85448b2b4c2438f458d9c0e138c71845898bd24fc22c3c1ab29aa3b6a1fec4e107f9040e77c8f1302063c722c2d4f1246d15be4389042825b048409641b784f24e0200bc017009e06dc0e84525843214922b6c1371db915562aa8059079a052a2b5cf23265e3cc22b4c44d069248aa2b3c67b006e4fd4206843d09be47ec8a445658cf6463a2b1c6430825158614693a68aaf00449ec455587925a1a2a9c1270f71151602485448a9b047c0dc41a384f2068c2d0454b867e0d049b581b880d30c4403494928a8f1d9498341b1a3da1d940d84545852215f49264543848a0a342be92c489b3136493540cd842e09bc2ef84fb27ee0b34066908c87fb110c1fe424b84964972299d2a12cea1e6429895668a5757fc93541078516041a292d6c926364a9a290d59b0fdd147e23b8f52847354fc40f4107868211dc0b1932b0e621cfc3b28239020d144e1468005274d08e6005823886c300a41b045118bb64afa096c57d08ea0d043a2812c8a1b092401a450b8a0e168a274c6730dbd136e094920489b303a40344295851a07ec121829489af15f4146965f245113360f5854721a9) (ReplayFast.packedGroup 6 0x1e419e831106020c2c440445d9c9e05d472c851906c6395401484e5263e1e9c3d5879b0fb2100cb46843d02e2392a229d3ad018d0ef603c80f180a203c4229433d87e60cf4229435b8a320d8a12bc41d006206143c380b52b3a092e9968098845f186c3aa936b034254620d7d26501ca570a099c049045d031e0998163018e06bc774804304963ba47ca828f21de54a47db829904923e842b885c304ae37ec02092650e62419c2d087f106b6163a12bcfa108422c3c2f3845d1f762c4a125c0431f2a3e2417e8dfb241653f412b8241027a092a12bc0431f2a3e247d082572a56092e024819f078a0ef20d7c143018f058c73e8e570266031c0d7954b1d3106beb6a929d1b7e3a2ca1a87a70f561d943ec81af1d7e02dc89e847702ae497c73541af80d6092c75240c79cfa031c74c85111d76157473e8b8f01da3afc6c88e8b0a0206ba2aec4210a2336fc1c9c20324c9031e75d85eb018e106c01d96c108163afcace85c11741031eb6a8dbf0bd63aec2b88c7d18fe3abc0118511043200e4a1a91a90f4e11dc3cd8e6b07fe04bc0508ea90b0a10f4a7880c701820c041c9909505a1144675d8eaf07a23a2a0d7c28f0b8215c491483d10ffa3abc3f881ae82c7058c2884559851a2bf20efcdf91f5e077c7c344618b861182288d0e91c9a0cd602488370f5e1ce49da964f0db1058e0a18133066e051c0b18db1066a396c9918e5f028e132cb668463ab3a0ee219ad5a51caa051c2658571066a39442e1960d1c9e00e40118047286a1e9c3d7879b0e420ffc9d78f6d087a035c231880d173a15745f54335899617ac21896cd083610f4a1a8e552c461e9a0b1c133066e058c19a954b099650d43d587d90a2201642f396b32d9a106c21e8e9700461c42288c4bb227a1fac48f4335828e5b34ace843d0bd645842658837123e1eac3d787c50e7211bc91d829b0669058e41b87ab0f5e1f1439c85111b720a3ca3c815702c61e4a288c147099617acb66843d2b3a4584288846f87da2fbc340819701c2504c237864d0e0114462658dc7077311ec14dc4cb22c20a6c1dc819686331444344855906310cde21084cb028e00b4076922522c236445c59433017d04ce09983371dd252047da44a78b8a48ba19bc1430266395ca408eb8826704cc8748e7f29023932099c143066e04cc72c8407aa963a6a099c337099604cc20395451b625a0c01187f6880f52047284133828e132c01692250266101caa282bd1cb64c8c8738e5f08b2193c491433785421fb42538db11cb2132c19b8e5b0b161fde87f8e54894f1fb425384cb074e17b476287f708461dc23fbc1870be639b2253c7ed074e17b43fb8423094e56da3fbc42b22e51fb6150840686d31a941b447eb82ae035c0b194471cc91bc6378931e894f541c1198549094d1dc625d8904836b07741598009036a1dc23f4c3670fc7171491843ada16e1e843be96d70759109667a82d2866f43a40a39323066e0e9c2f28e9b1ca236e402c85e50a3251743d688030fc6109405b43a7899610c4b66845108450cde0a384cb21d248943f5833721d23a6c64187b8866f0124265814701da06540ab9323249e0e9c3d5833700b10e9e265922501da051c87485e50f722fbcb208649074d1ee60a387b8880f051c26590e9244a1fac3f48e9b1906101a3f5ce5118c6101a3f4c4cb028e03b40ca81570fcf547c3d78739052251e237fceb30dfe3952031c063053d1f8e2de85e10b6a1a9402c4363830a10743c3959d06c51f862708da48fa7440c9f141c58bda07123e0c21f11151eeeb148f1281a305d40a580d102a23b440b589628f73101c91247b7828e03b4912819507b605ca3d9c6d11f2d0dc613d862106e1178e2f193f082130fb49f8966702111e5e853824a8ea7090c7c9459382b6282a179c14705e506d63a981b484cb103c75182650b2511ae221846a84bf394412f8e52827f04fc24e479580923c8a3acc30d2abd10fe21f883a8e1304547548e668dcb085ca8a46638512055c372462b84d618aa320d5350c82209a321c73f0131190600292b48b7700ec059840a8b73137c3ac42adaa523e8a136c241055a09b408a92008b6f0a2c38441079e3a407c0838f6e86e306e41b8889d1f3d15e644e8fd280df045c03742a38546134a152c2a5055e188a269c5bb0af21ec42dc85b70cc6134c3db45bb8c82190c2dd47918f7e1e423c9c7551b6515ee0a682730d2a47e48c380b90af51e46239967d2b351e3e9b58ea92d5d1e3608e806e86870d0c6dd4785825238a23c1c00d1b81046e2bb811a8f03054c6dd474f8e9e391231bc0251c190676278863701ae06723bdd60901251de63278b1e838b0fb40e2477798aa19623b4c695029a127a3b1c11508a24904911849e8d63440c358456588a24e1a08dc11b08ea094c2b2427f84fe43820e0c1c101891d86a96814a8ebf047c23a857d04a20d04b2c475da33e06e23adcc5521291d3e39f8e0c8e9715c4148824f2cc518de01d91b9267618dc063434584d20d123a2cffb2b0115962b283411fa11cfe012963b25c5073e23a81ce8df7051437d472f88e619fa38ec57d09411c5691e872324211c4e8be842506891c3622896848e1700bcaff807088fb11f49dc4709851a3cc237dc0ed0df50e5e3528396840f098410380808c7f1a9431f4207840e1c8a0b4c1fd02d1)))) (q (q (ReplayFast.packedGroup 6 0x1e9c75987f109c616fc13240eb81d600ec224846f09a617ac20d84312d82102c259843d08e614f42a3c473286a02dc3d396491d9114f66e18d711b8d134e6e080af1d8111be024847308de12d423984171f164a6477d8e6e88df4fbc6e140eb80765b54076841d0f0e061407596c12a820c8c05a86392b3a0f6c34b86ab08ce10b49968c2f1d89114e3638eb0889312d42398f8b25323bec73143d18ce60b8a1dec049254a00321d6c041050508c69d9951e836b007c1b941638b8a193c29e40959f0e0bf47c9401980320eb40da847902c6025403d8230812b56947c983bd0e62191404a43bd8a8e3e1a1d6c1b52b4a11e40b1873f05010dee2f5802d212e089421083bc8503149c0068f86836b569423c8163036a0a0496684cb06f6365c90e437baa963f1a18ac441088e134a140c3372b4a1f84ad2833700f63854103c78b215906d626581472b4a149c23c81630bd65b54b669443087a56740069161036a081c99193352262189c9668fe6840f007cae691ed040e08541cf891f01c212ec5f7904c840f3f8cb248449123d06d602484150f561f142378e35226211ea00cc47902c600640da82070502026403d8fac8503081c140806d0ea50a061038792846355547c14207a336081c00f82311f2e47447c142079bfa55146fa409b81361e2401282811f7a081c7cb428181361e240128315263a3e641338280862b3ebc1038f92836b11e40b181b5290219920dac47902c60c542cc847902c606d40f083150bca02647c3951f0f4e1e6c1fb84df09fe0f143f34315a33637f40f08df2836b11e40b181b506f60c542cc92e104223eba1bdd24109be0eb48e8837b1f790eb604c8f8d0ae216fca8f85190f4e3e743f88762836b11e40b181b501360c542cc847902c601843268fae862b01847c341b5a482466c26f8dfd1be619346ff401988f2058c18a911b00324b3400f8099046204047e34019a23600640da83ad07a2090caaa8e2e87a338640368e14875b132c0a3802d01da489416e819526460f1c0ab87e908b259044ae843d07060a3c12c94592282171c2e49048870711ec02c41b581321f842658147005a03b491282dd2a8a4c8c265805908b2590423d4019a236051c00c802507060eb40da82071c7d06d698e81b51c610eb670c8e151c3613941d643838996051c0769225032a0f1c0ab8133051e096404a94590e62170c2e391ed29224112099c13320360f4480541338266168200cd11b0032381c01387108033446c2658147005a03b4912819508a60edc8b08383286647cc00c80be862b132c0a3847902c6446c18787b70c920c5467e801f00c25734373950c862b007c03095cd1fc647b40408fdb07c62b0c0cb80e102ae1faa187c4cb028e510c30a857b005a03b43dc81950bf60c5418781728c931edc88d864900c21a3471747b78996051ca21802d01da1ee456185fb062a1eda324c4cb028e02643fb94db00c2185499187b9053619246188d3e8fef381c69387b88fdb568472347eb803e420a3f4d1252b82030a1bdc57104ce08541bd93e68fc3380caaa8e068f87132c21847939f0655547c347899f060b647c64231a00608c2388ce03040e3832378d2cd1bf91b9e8f682148db34b340998dfe8d1b38c42c6864d84ce56643f790c7260d185626585e519f516d610390448267099c27181328b43082480644538132382caa284528b3300347d640eb8062107417c860301d5162e13480848abb43a40314057804201040fd805685ab3c149828f0a82f7482ca7e841d030a1e1c0e382d482330f240ac811902f6025224bc3c31c35114e24b8fcc850316fc0148280873b1b9ca8f406380c6114c72b4283852242a4838416f8052093cb654063818e05bc03193ad1b620a0c2ae839d1cb115766d88e5101ca080402f87170a031e944c2428385064a74141826f0bca4eb472c83591cbe03cc3f4435984de1a243c4428380c64eb46d880e5050639441ac839dab76154472a43599cb20804938805e85074eb472d857100c636c414195bb1caa008c25e80e5286a1f0cb0f87a7087a392c3cd839d26890a0e9d68e5b00c639642df8db10ae2011c927858b06ae1eac72a86a50fb2397cb4684c90aca392a12fd207185e0d640c1406380c6157421093ad1ca214042ae93ad1cb615c40318e51084205d425e961f1c9605043aa8e5304be0a0c8ee83c9157d0ac65878a3905622bf22c2c4c90d191576031855d1ca21bc472c455d80c6552c288d4811d35025e2cc8e9a80c700bc10b80f10a22179413782d3059a4bd498696410512018c04b8c311cbd018e13782170bca0b3416983b50542019c6418062812f0124a8f87af0e72057c04b451181e2085c2888e591cb614642b885bf06c6395498287e104823f2c2da8289059a17b43528e5e81e3085c01784210bd6425c0788d908a2301240af8415052218520b7c0c702de4eb472793c71b61102620d84f908111176a408098867b370c1e88dbc82df031c19e816f08424eb4728845d0a03177425e85011cbe0f3c2e486a516ea59045e0450189921a245ce959d093111769d68e511cb6393c0b78f1b2b4a39520eecba1085a2e720b7c16f1ca2393c1218e58836b07f42e3825b036a00040ee41b583fa0a3c2e3825b036905bea40809902de3a6a19ec0c702ea0a84033845318c6117421085eb044a) (ReplayFast.packedGroup 6 0x1b406082070219030603180c10d8e1122060ce891d6211cc25a83231d663ac42e3828f0182146426785e117fa448c58e406d845604cc2568133202601b47e44133a0163f1c8048133096a0d3ca8f413382663f1a115c0631d0a1b1c74b421389ee4292086d545013103067588eb703fa547c28c853c815f1fa41d980c080e703ac03986d1015e006407580730056084c08680fb045211cc9668e1b2c961222086c41b1f92380c68e8473096a010400f810d1e9600ec0d9840b2b6615a47e683450295084e3c38185265e2e3c26f843d00b208ac12590150ae2099c2e0821284573f247e684b507a102be07580730da200640758073015e08ac12f8473096a0cf425a834f2a3e50d470c434f88e61e9c3d591ed0fb24404254814b0d461a9402c84cf0bc21a2cb44433d8132380c196c2310a52547c2d883e484bf0124239825f106e12843d785710e42406c30e8e1a84bf0264ad08fcc845701cc057841d0456043c125c5d300b1043e2f096b2815f3f2405780fba59a385a057c35b202501ce031824b04be01cc0578229009242ac89d8473286a19fc6e140af84be08a4031824b04be01cc6dc80af1d3901ce20d8787030a4cbc5c784df087a12d407d832d0b920a3c9978031009211cc352835d09521f543ed91910fba0c743708c85190e39bc0d5810f00e50cb6764825b08e649b207dce9d01f615c4171425f8496018c12f822d065a0bf4116832d23a23a6a196cdb91b8211cc25a828f03fa171c1918dc3065a133c2cc8dc6865b2a2451e85e12242371c3528a8e8647096c271926c84bf092c20e8787030a541cace833d051e10743c39507030a567419e806304be133c19185c9072d0c8e9968ec484bf12d414c88be84570614ace80310f0e107419180ed0f962e2c03c80510456156c19982ff065a119c35980bf041e133c0a2834f0bde0a1c12f433da65a3a6a125c0631d0a092c1c98db6849712d4239841d0f0e061421e959d04964cbc5c78e8f1ae23a4a125d507049507161478163848e0582075c01901d6058c0e281e180921c720e2c1c50a4e00347ef96d5259a38b20e2c1c5073a0784006806d08a5078622981e108ba12d423985e5067a41243528385095240843ef83e30b66198c9d844a781e6558a0f0c1e108a70264229802708861ba41ff4453896a11cc7c592991df63d3a1cec39d00c2114c20c904488bb4b347174453896a114c22e84a72a1a413471885c50c9e07fcb4c44a7896a15c413384e30b7e56649f387f51c6a1fec32786a509d111761fc84cf07da17b422e87d304820b4414481611c6216342df8bf688a712d4239833d2b42546c294433d81da0cf21cec09900c216847f141c588a618dc1de903d094e133c1f696c1084603b4931819b2a3e055c09787ab073a3dbc3ec828908ee12c40e246378bca026431b8fef0c77171432786a5128e50b44a546379fbe009c04c84cf07da5b0421180ed24c6066c41b8157022a1e9c1ce91ed05120214120928c894f40f431d904288a7114c25380ab042240f2253c061207d114e7f580ab1fbd058e075801902c6106c01d966e8413566c3d887ef0f4e1f54acf41638412114c0b185030c3e589c2538099259a18da322c429121518de72185d3898211cc35284a925fa1f52253c5e52a3e1e9c3d791ed0e72129c8c582410ba5129e2f284a72a3e1e9c3b293071c21187e2f284cf07da1f4c2d2c2d10a4b1ddcb5145038a0611548dc4163807614942d2962702c6026496685fa8b53189c898861e82c7547c28c87af0e4216a40b1861d014218e432785c50c8a307a2d4c4a70b51169626783ed08ba1f4c1688241051216940b085fa8b4b16947eb801f0c6d149601d85ed2c4e10ac205840d08aa541c19186ab0d2e56dc292864887a315c41e845fb809217ec71f46499c8602bc82d46458036148a31cc4730fd916a67fc85a188e656820b1c0252a3e14643d387ad0f5e47b438787210c3a0e6c042826702c6391a229c4530bca10740c2959d01da5b04ae0846709660614ace841d0b521a8c2d04453883a0614ace80ed2d825704233878706461aac21685a0841300ec104841b2cdd0826104845288bb133c1f687d327e1114e22e92cd08a5082601d80ed083a1e1c0c296c1016a434cace84670966082435285a9830a567420e8363174e07742d49121160d17ee2b884a08ba7007c3a390a08b4b547c1ce87a702ae47b481c45a1809212845d085a5174d114e0f08e3684cb3f5c71c4209a65a4152075c2a100560064031844901d6099410485a108e6114c95d80b71d6d1686035845322fe3a8c3cb943488a71b1c6de420980c65b54076845308e612d419e82090b331a942944541888613942be83948a5347fca8f420984123ada19ec4b508e6133c9318157253109960758063007656cc1328f8b08e612d47368efb25310996075803b2b661794031826508920cf40ff85292c4e15042e2864f0d4a2a7c3588c2a8a8312d423994d91f16055c92f8e728a7b193c2a0452983fe179403184cf07da1f4c168912318aa12d45448a870a5214bc5428a8b0a06196219ec473096a3e2c94c8efb1b65099601d95b3083a1e1c0c280b52b3a4cb46418f8b07de39b2075c063089203ac132833d0042018c05786c51d65099603184492daa114c25a847325320994237c1570ba50996024951f254a)) (q (ReplayFast.packedGroup 6 0xa0406b84cb04be04bc9b590750696501a097c28102ea02c407a825f025e035e06b9008825f028409784cf26650a060ba806d016203d421182810072051417a843712050a0607a84232d820a02149c01f2b990a060ba80c7106e1e9c07e901f0306132c3b840fd8fe247b413491ad231638d207ac14302ea02c4036829301ea403407695470842364207ac17500da02f407e829302ea01b405882a508e603d414042a59d621bfc74b429381fa05d403680b104ae0a4c82284730df1095e10b802f171e108412b429382ea01b410b862b01fa0a4c2b88175016211cc25a82a52716136a152d5a120410a4e2b881750162256c2504257a12e42642f591ab00a25ae41f940fd82ea02c412b80fd207e543480684cb2d62551a07ec25702ea01b405e817500da02c412f860b01fa14ac6a395451af9097e14984771eb20a3c12f42938cfe0a06ad0900a84af05d40588257207e3604132c4cb0f71095e0ba806d042e18ac12b425f9fae3dc212bc17500da02c412b901f01e2408412f95a084af05d403680b104ae4c3c305812f01420144179911484af05d406386db04ad097e0ba806d005e02c423b82570c1603b4097936b014202fc8b08bef070d095e0ba806d01623dbc07883c31ee1092e553867b063508fe013828f24ca0f740b082a50e621cdc3cd880308020c5491f423d803e0f742da422b84aa0642104c1750c8d073607394e2839300bc37e41c1861218220ccca830fd1032e26f80ca831f47b41934017801e005a07bc5c706c103d62b882d90672170c8be84df03f21bec94340eb89821de2062c443072a1c1c270879927ae1e0a05ec21f2d3902c600c80eb2b7602c405e8b630da24b1c0629481233a404a062c0490e3a385a05ed5bb017a031488d80d6817b56ec0d4802b01ee03d405e801f2902406c6a78d4b052503d6add803d083a1e1c0c287cb233603b48d5959d002a01e432c86750392119c05f84cf031e17bc02c869d0a75035e1c995451c7e1cbc71b40c5883a1e1c0768079038e59c205ec4971c3102c60758019054200ac05e80dd2b6a00f4b3795bb2c4e02c42608429085616a2058c0c12b76589c062801f007a03d497a80d7085e192405890a081af00f40cc959d01ae034c0f181c114d5066625a891e81ef17dc2fe85f90a350316add80c5098217ec32785c501ee2ef40cbc42d175903de21495bb018a171432784c10856301207ac24125950376add84cf07da17b406e8a6b0412441c31785a481bb56ec2848198818b18e472140bdab7600f405e80f714d6102c89c85090332589cb66824b01ea035c069845f018a03749b140f7817a567412b95bb08a2567422a91eb29f619640cb81cd085e167407b41cd832e55fc07ac0f5114a07341f1814529ea18a20e6d481156902f6add80c1007a0904137826b017a29ac2058509039a5b3411f81990d3a03d48b180e12c4e030c11e842f031e14ea0ccc4cf045502f613795bb018200f42288455047e02f419895c10a2a196426783ed0dba066205ed59d017a095e2028902817b1144135826f2b7647ac104869d017a092e21780f781ea19142e285c120a103d6a409054817b02f4162964105820dac3139054817b02f407080b32d5a1faa05ec19b033202f407a949901ed08fe71c83c31c6d08f64ae80d7018908ae1f685ed0a4a4a340e382d0841356ec01e84cf07da17b40cb87010e060824137826b0cf90826b3396a30e021c0c1688667046610420cbc4cf07da17b4b51928c8267099471b410985220f7a07dc473096a0d12075c01901d656ec07d8b63053244e421e850700c65674203951f0f5a1eac3d788030f8a1ce40849265012e12d423482910a6a2c6a084c2bf1b7103ee07580632b76106474e95451d8103aeada806301d60304add84d3078611cc25a85471f164a6426783ed1cde055c097819681d7030420c8dc281831074372407380921282018c4cf0bda042200cc07b00da00c4039801900da00c403d873f1f1203041148f8c818315c425a847319e633dcb24964b238e1f543e38df32a6e136c3c38185078a15a47c2407b80da018c73a807b0d8e39ea03dc06d006201ec1148e8080f701b401880631cea01ec1d68db480f711cc997874b1d0100c60368019045601ec01880c101d6009407d86c51f5903ee012918301f61b147c940fb804a1b14a8f80fb0f4e47b403591011f3d03ae075813281833e242568f8680f71cfc03d409b883a1794218806b09a101ee7c4809908e612d412b832d1be500c611e8031013601ec06080610b423eba018c23d047e00c436c86f0806310743c38185006202d426f959d265a3ef423984b50ae2099c0248208847f3ed41088fb6847b3e2404c85a11f1908ae03680631cea11cc73f822b0a8239ea115ce7f045636d401081ff0522188a115c35b1cfd01ce39f828100e5081e7db82d91f2904ce7da8fab263a3e5207dc3bd0a323ecc2e2854481d70ef47d540c19f5a3ef4221823c80f701847d540738da23e0a036c01901d601cc03d86d100da018c2368e8908e612d4b1c8db7171e348c11f407b803203ac039806d0a4e08ac06080fb026601ec103423d804a15c413384e708f9081e9668e1482673f1c7018d1b1a2e110cae993d681f701b411580c1171e092a060cfc901f62e3c02c86a5097620dc3d587d9047a12bc77d8f5a80db) (q (ReplayFast.packedGroup 6 0xf7c8f680e102c23e7caee954f00fe3eaa015c01700da007c05c803100c20dcc7d74017817201b403e8019006203f4015826f0bca003400b402b80da02e4018802b1bf257f46ff402b81fa02e4036807d003200c40068217054200ac03e8faf1a0a3eb40df8571084217ac7d5829104aa4d7400b8473191209ac93487230e120014908418f859a0b4c1da875a81fb01b4018807d003202e40c7826f0bca005c013852700720a8401592f500d2108ca8f90810f4e10cc3cd954f24ae37ea034c039042e03f200bc2a1005634146fc8217059a0b4c3ac83b5002e0a7c034870a837f37e40788fac831f02e4036803100c20f0c7d740b980da01f400c95b500da01f400c95bb0172007c018948106e63ef20b0c25102c102e6036807d003256d4036807d003256ec01881bf031e11e4036807d003256ec01e82a1005600c410b8787030a10740098d752a0e01e401f80b3017255240e8826b03a61f94686857d01621bdc0dc41d380fa527435080b0831f01b403e80190062063c5b192c71bf5063e036807d003256ec018818f037f37fc1e18dfc831f01b403e80192b7600c48cd8fb707863ed203dc03100f656eca408e7e82bb4f5c3cc907d0e0e11d40dc939d280504e62158429125904be093938481fb0b4c16683b518aa0a7c18984d9292501b6036940903c2018a065c4df01960cc40e940b19d524d72027c41b0076102c22681b309da13f42f58225212e10c403c8e8d2d4a014402783d5087613449ae83f30d5243c48aa80b10cd901b60218019097201b207ac1391d5102c61dd82d080db010c0314045a55649ea018c1e1006215fc0ba80c700fa01b40d4804505b602c407e80f5047e0a44080937107be404c0a580e10c0903d607e80b101ea01140ba80c72aaa385a083d17126e21cc40a58695031d03f6058804502ea031c03e806d0062041c2ee84fb032603f2083c175018e0114aaa8175018e011405880310996051c14c932305224dc41f480590332052c12084bb0d2a53d415d40fd868e0fa2058c0f502ea031c022807d00da02c4018929d01fa028c2f2826f2d7a38dc1b380f30fc638f207ec101001903d60ba80c7008a01f403680b10062035c06280f50c1655548098f5b0afa11dc11840f581ea00c40ba80c700fa01b406b802f008a132c0768147244a0b740ca93232c8211640ab80af087a48fc375838281eb00c40ba80c700fa01b4062c26f0bca085ca7382cd07b64c3c028829e808b05d4063807d00da02c40188045018a0ea407a810701fa38b2083c17500fa01b401884fb0bba02c41d4814703264c8c08380fd1c4238d412e83cb0b924532083c0fd1c2903d60188175018e01f4058806d008a03140ba807d01620ea407a80fd8406436207ac17500fa02c471795451c29031613780a3253a1794b5e903d094e410a051d29d0c2901160ba80c700fa01b40588031018a03b407a8279089e19d417a80e709ba0eac0a282e50146524c06184f30a0a086c22b80450c020d4a07ac0ed01fa03d493f860a81eb03d408340fd81da01946a390090a5603d62658147032a4c8c077d1670a6d035e5c784210bba13ec10f91ab111642742cd40c5805e09bc2f29361042e095c2f192f529ce03cc98792211afa30c46c5407388420d7a018c143006203bcaaa80d7006201cc06280f52576386a07ac03100c203be01880d7018a01cc95d8dc281af00c40ba8073018e55540308e252029031601880d7095a01cc06b847902ea01b401883fb0189035e06b807302ea01b401880c72aaa019480a8d55099620dc3d3879b01da051c2959225247e06541db843d2c0605ca06bc07302ea01b401883fb00c2031c23c80c59f161b32039c0312bfa00c403980c501ae110c2b88473096a566c39d93fd0f32200c33786730cf60ff49eb8dc71b7637046dc84cf0bce0f9c077884281af00c40ba95fd018d031603980310ae205d403680ab018e110c06285eb0432489c25a959b05c61e6433d93d7068503160ba80310156031c039857108e60312039c41902ea01b405e8175018e01cc0368031045605d4063847100ca404c6a8852b106e3d743d384772c9101ce018857102ea02ac03980c68063050c0ba80b1006203d471888370be61ebc7b98739273a497a018c0d7006205d405880f5025d00c620c80d702ea01b401882190bd6489c2b880b101ea08f400f81bf01fa407c821856f04d2057207ec5eb0996097c07e81830b8212ec496425f8f4e50d20dfc3ed0b120b4412081be847b05d4058806d0bd608649138e2d1c42132c41b87a72c9203f423b83ed1bce051c3c740d782ea15c405880f5018e471c6de40318ae205d405880f501ae00c411e812f836a04ba11ecdbd1d2e11cc9e99264825f1b4470a403181ae11e40ba806d025e0f8c1358031028a5aec17a84ef0cd21a5c31a86330e8900c61358030825f04bc06b8175016203d425a823d036a38d471085a722f246b211ec473099e17b44968345090504be06b857102ea01b40588eb108e612d42df812f04d600c475b8673047900c61508065028a00c2097c5bf02ea02c425a847308f215c42078ea3025e3adc11ec6a50c9e1b7c3d88840825f11cc2b884cf07da17b45be959b0fde1f1c2c7836d0915035e0ba80b101ea031c14080d7099604bc1b285ef2312198471a823d00b104be07a81750162) (ReplayFast.packedGroup 6 0x1b6100862480d34c5480b405f82760284754885123460e2ca36828680af110c369403588b2034c16e403187021972015c6af096d00762bb84e10052093c0cf85332419006601d841b036641dc2054017a75a078406386d10062005c9d682910032542c7cb401980624eb400b81e1018e01f400c801d1f2a0a442be85dd09f6064c0a5883704a2152c8ea87a6803b4eb40f080c700fa006400e8017006200d4015955504763eba015c031002e4eb40f0802b018d00d601a87872336137c10340359bea37fc14782d909be56ec92087870265007601a801d00ae01f40e180c680af00d400b803100be015c00e8e7700d2041c7ca40698386007202bc03500ae017e00e828f2c72058c0634057806a007400b80311f3215c402b807d02ba031a02bc01d006200d400b8f9900460dcc73b40358dc6007602b8031003a005c01a8f9324ca1cc43b280691cf60dc4018801d002e00d404a40578062007400b80351f26499439887f100d239ec06380551f5e077c55395291f3d00d602b803500be0bf487780372b66043201ac06d2b76017c93287310fe21ce402b8069003a031c018807b058e44fc01a81cf037101ee1568aa71f7901b602f92650e621fc402b8069003a031c01882fd1f1a2a9ca968f8480bf015c00e80170062017c03690ef1f0501b601b95b323a23e5a02fc031002e00747cc83ad1f06015c03480c7227e54a43ae814a80af0074034807a803b039400e805f00fe499439a919700da015c99c827b01e20394ae8952701d1015e036807f24ca1cd48cb80e500ae017c00e806901723f7ca93857880db01fc93287330e364cfc00287370eea1cc43b2805f003a024c07a828f2a52025c036940481eb024c03f92650e661c6c99f80050e6a465c398876500be549ca9485610355024e03f92650e661c6c99f80050e621d940728057003a15847f1407f803a01a400b807f0aba402203fc05f003a039402080172ba201fc7ac8621012609ec7e3405f803a0394034801700c63a5c261828f24ca1cc439987650e364cfc02f8005053222fc45d909f085e0abc31e40f1913a18840a8901f02323dba074c89d0c423d8a04bd03f2ca6407a049c62104820ea49cb407f802e0074806807f01ca130c3a88f592c6203a203fc01d0082005c1418fc6803b039403f801d2d2a024c0d7805721de0262049c07f003a43bc00b807f003a5a5403480b90126404c8e88fc88127005c44e80e8803b01fc072806900c6024c0d7926500ae1ccc39a871b232e4cfca93801d2b66026464181a31d4d024e03f8069002e0df400e95b30a2101fe00b807f012656ec87480f1051e06bc93287370eea025c240905123b254a48144097a4ca1ccc38d933f000a039402f8735232e1cc43b2809681e303c4add90e9002e520480940f1802e54a4074c12f0295024e03f80e500d202e4049926500ae1cc439987350eca1c6c8cb933f00be001404b85611fd5025e136909e8127005c04b80410125025e00b812f0ec101fe034807f2b76025c0d792651d821cc439987650e36144c99f409780fe56ec03480171d3a3a6c2df809680ff015400b803101ca01fc14781af00ae026420d88471176529c815829c80ff01a400b807e817311e42ae4093a02a0a0c7e4407f80823a141418e9c80db090484f4069802e00c4034806d038a3e4a036c07d0032005c01895bb29021eca015c0931f31005ea4080b901e203a4015806d002e38bc1f480930482336471f85e52a9d005e05c80f101d201fc015806d002e00c494e80931c624dc4a4b81ab028237b205cd48100fe56ec074802b017256d471f40f1a90201b4015807f01d203c405c800d1c5e4a7471840f1a90203a403f802b00da005cadd8e37024a130c049939f1c7e1cc489c85e50a1646447b040e980da01a400b407f80da005c03f806981ca0422015c055005601fa01fd0732b3100ae0368017005e02e401580e9024a019ca4080690842425c6c8803f01c24d4a074c02b017201b4033948100d203c4006903e80d3018482240678542019c13785e500d100ae05c821700da005cadd8787083a2d8c284807900261454015857d0522466c8288641048240bc55a40b980da024e148837304aa0014000877a80ff01b4a4080b9012601fc00680fc80ff01b400b94810172024c03f86430bd6130c092857d052203a43a784f92b66102400e843d27fe209c3948241217648d42d140e985220dcc12a80052b0654d203fc07f1c11024e036801702b2049426181010bd60894210807901c203a401293ff0e461ca483e919703020f1c1688289012600fc8fe40e982b200c4036801702c20404210822500f203842f584310986049407480f509d60904a9a8729232e057c0be40f580da00347f140e98842089403c85eb2d4a3a34150806700da005c03e857f0ae24944016935d01d2063c14280f52bfa3d3a0b0c04f0c85056603680310e7e0264027800d1fbd013e1508067009d02e60ac837b290201b400b95a5001a02e20acd48102030264036807f002d03f639f8e068173381c17b815702b21d546f3407f82be0bda015c41d0a4e2234a428362802f01b403e8031003202e4015800d1f5a005c94e8fae802f01b40da8016805701b400b807d003202e4018802b04de1794080807e81974cf492181f90a4e137c97680ca80ff007c8b882910e62))))) (q (q (q (ReplayFast.packedGroup 6 0x5c03d8dc51c66009c02480a30d8a38ea03dc01d0286005c049808308f201fc305809b1ed646fc03d409b802e3e2c73840838092024c00e80d70072005c04180691b0e3614820852b0be63dd2034c01d01da012400b802700d2132c0a3932319fe02ba049c01d018a0122041c01d01da050c02480171d7a323c26581470f724c8c0ca8e9f1d960a64145937b09762c6203dd54d201d01d62289241028e1da40ce404980ea005c0418ec700f639140208049003a50d42f987a70f5e3e040c391ed0e72415c86c84a1046e462a041c049010656ec20d8093013603c4ad2803b081610f4ace80f501fb56c48f340f5803a005c80b80f5096a133c5ce40f5802e3f3c02c9017042a42f418e40f18bd602e2041c09300f6020c07a80f1106d03d600b823b1c39020e0498049013603d401d82e9002e007c00e9053106e17cc1cf80b90f563dec07085ed0f8a423c041905881eb0124049807b0136007400f84cb074e1c342de866f0185026e024807b003a005c41b87a7223649cc71d4093802e0074024911b1d7a01ec00b8dc5003a11cc25a94d90a3e055c92f8e70810710f4071407bacf20126024807582860072024c049002e020c08690408093020c03d866f002e012403a90568093012408080838092005c0418093209638cc00f801d0996051c39282928127389400e408380f6007400b80832096026c8078147066e00b40498035208e1734490409b803a005c0418d8704c9020e04180488127132c07a4083803a132c0a380ed2d9a065421e815706ea48fa024c01700923af475a8ec7191a020a024c0171d8e3ad403d801d0996024c74f80491b8a026c07ad225066e1bcc2f74049802e00749e78e91028e00e400b8049106e17cc3d387af1ce21e6c39090da8137005c00e84cb0862108441b8ec30f4e13843cd95ef2d99024e00b8eb5002e00742658c8f106e1e9c3cd87b92d9a534c6e2407b81ea01ec04980fd2a1a005c04d8108821b007400b84b508e63e2c94c8efb1ee9026e00b85ed0bd6413c823864f0136410433984c11816152486e855f18022fec2968a8c8137005c823904f1b0e0074b4287b92b82108c04d40fd812603d400b8027025e024c07a80fd020300740558017021a0e3413092190e460b5c7f687a5020202f4a1a8e3a821b00740558027002e1b1480b4093802e3ad46468ec7021a3af4041c049002e020c049410d802e03d408c801c821308ec807407b81ea04ac086801720960424820879500f5043600b8027021a04be09786c520ad04be00e801720ea17cc7c0410d80c204bc09980612b920432099c01d20ea04cc0a895b10719054600b85f31ebd04ce00b85f31bdd04be0138431084204bc3628017020104be12a9696825703d400b8eb51d8e04ac75e812f22fe3712097c017086210847618d0b07f904ae00e8017023341d42f98e7082131f3400e410783b60732080d0172b72414a07ec01d2b965a1207ac01d002e03d426584cf085e040407e8061021103d600e8017099e132c0808107021203d2086c0171c76042e80b92d50f5e20da084c0270d8a005c0344107802e018408380b91c65041e00b801d00c2413c82584292da6550489990468203005c75e8eb51d8e3b2c339807481fb4104a869691209d03d68079041209634e482740f1859e1e9a074c6770f9d030e2bb8255230102e602094350f4e1ebc8f687210e72462c8c290d904824f0204dc4bb2411025e88090bd09b50256327892e8127110c00e817508e61b1403a845b09423e2c41b80030cf619e4338812b0ae61e9c21a87490f7901fe0768039028a039c17a85df2b5a030c1d78015013a18d438583d72bf24ec202dc14505e1007600b93ad003a016c03f8e8325723e6c0498e0121de569c7c74093802e4eb400e805b00fe3a0c95c8f9b083a061414c828b2b3a2c1a03fc05b003a4eb400b807f1c0201040498f9b048e462c393871b0452530c7df4093a75a005c03f8e0100b600742f282291f7e19ac0858f8e80ff4eb419a801700b600743c38b63265e137c7c78fbf00fe4c9c7cd407f96c63e3c0c2843d1f72026c3098fa680b7005c9d68fb1003a4eb419a80171f72016c74190ef0d8e3e3a02dc027275a0cd400b86c51f71007600b93ad003a380404a8fc0803b4eb400b801d1f7e016c7d895bb066a013c03f827f1d0501fe9d680171f8200747df805b1f6256ec7c78335009e3e6c0c2843d0f0e34446898fb9004a532c391861301f23e9c2b481b880b74eb419a80171f723f04221807f1d06016c700802327ae1e7c3d190bb0e42010c7cd946f279e491c0fc8f8f01c208343538fa680b7005c9d6807f1d060cd47dc920b022a012422d401da75a005c7e0801d1c02024c02d8f9a8127010c04b401d803a005c9d680971f820cd47dc841d0126482ca7e8f9b022a0904a96913f0b9a3e9c0dc867b0731007604b93ad002e3f047d893ad002e00741618f9a803b502400e8f8e812f4eb400b8fc11d0601fc7d8809704763e6a04bc017275a024c7008095a75a0cd400b82e91f71024e00b93ad066a3ee43c3841d030a024c2f690dd1f861304327819681274eb400b8049087a0cd47dc8431096656742398837094207743d385810b5501fe9d68335002e3ee40308fe11f35016e02082010516173428682b30ede1dcc83e871b2d52016a03dc5770941) (ReplayFast.packedGroup 6 0xc0c2fe865708c9022e03981030b7a10c400885bd0f86171c2e185c909923ccc79b8ef10116018ca7e920b044e0e4414c85550ab1022e00884c9265e3c943e18ef101160454249849501525a4c76f408b802213249978f250f863bc4045849f0d2a060c1fa8555024626e2045c43d092205e2039c011020601cc045919b1e09022e00885bd0f863b8c008808b0b7a043c26480590b821a947858133093e166c2cf811509be090420f8e51044e0342099c011099212548988695241627340a581231ca1043e2de8430811716f421884c90922567402c8ba50d4a1b2c5d3942d174501ce008807300b21324099808b1e122e3c2f386bf1dc5022e0088585029653cc72884c9021e3b8c25e81230022149c28c836317563c142f0808a821f0044293810f1e16146412a836305a904ce008807300b21324768847702663c240ac810f099a3c2a0acc0111da23b8c0b584bd0b2504ce0088ed1171e179c50f8ee281173c2c12a808a80e7004425d86a50d6a04cc3aa8ed108ee12a43ea87d70f524c7c78481591dc6132c03996491e1505660ad8a09101e283a099c6a50d6a52649bd8ba6820700440858f07002204340998f1d0206395c006806100ce3be495081518f321e9498f41338266004420e8f27027b5b4c02741338a4e0d6a081c0112812513c13881031e5104ae1238297057d046625f83688217043408c810b00220a8414c828d02563c9c09987f1217e0ad478e41338ffa0afa097c5e7161d04ae210828d0542564208cc10d021604bc00881191e52004479382a102561784796829904863be4099827904f63c4c3828e5682670a3444d412f8022043408c8f290bba04ae1508299051a231208cc0110b8e0a847938421053208d2086c0111ba9042e0088241021653f41238e5682170904a8182471b7d03be0778194821315c42df835682031f1c3f7853f05be0c7207cc76d24b500e601d80391e1d03d6295860a81e3054c34a849e81c315c42df832e819706b430a40c5aa0e08cc53240b98bca16ca018c255006102be0088f2e815312f4a1887230f7e578a04dc4c3023500fe012803e81271eac3ec9536812304a40c5403f84ce138c01f808480f745248bc8aa680db11dc8d44069aa4e1d349eb406588ea5892002c00524d101263428aa6808b110c30940418b862a9caf096288073113420540318aee4ef200ec13d2415005e092854c80230124008803104520074020801f008a005c80192de802f011400b801d009200441148039203a3f3c30e8ead0e2d01160248011003a00e4018801f002e01949739139087a356c0d185db0089019602480110452007401c92c7002e00c400f901700da414a01cc031007200760188017003a019403480911c1d01a6b3c801080cb007402480110062005c5b192c718b238ec70e81a30f0a553200ec0112cf2007400880490452179403280171c7612d42398f8b25323bec6f74065a3360e9a018c01d0286005c01880651d3e01a4ad38e9080d300740a18017009200440188c8f04523b0c0328e9f0402140c020850725de068c75582990516091446088852a5e14d4a1588c680cb00c400b801d0286012400882291d86140c01d806500aa179433588370c3e3e2c3d58ecb1ce21f141a686cf01c50196008801d002e050c88d8ebc80630044024801d002e050c1148dc5083a0614087959d2b823b0c13a8eca8023004400b8065201e00c403483a902c501960188069007301242f280b88063007400b8065002300440348d0b27ad004603480310126004401c8017201e569c7f240398082005c01c901725d63fb201cc01d09964444a1a4011812600c4024801d002e004482083a9201e132c0a3829901524c8c7ba80390bba13ec0c98607204900e6827807b208d004604980690062005c085801d0092132c05481470072007c01a815125ba1c64398924728de03840fc8201048e026c8a085dd09f610f495f801125ee2572054c14701422044999409b8b6e4362049c06900aa012400e80170bca024c82084cb0c2a1f0c8d783192b3a54e48274093812600c403480550092007400b800d0a4e4b8430a8fec8127007402485e500d200c402a801704de028c94e90412d7a414c82c80f306ce0dbc313803903120f8c065925f1ed501960a18eb48063024c034801d002e00c40a18e912b4e3a7a018c0930092007400b82a10bca01940a18ebd191e132c187857b2d9a051c755844b2b3a510c991916105365b6c9888ecb0d060aa425d821300622d12049c06900aa012400e801721de3af405182391d3d01ee0cc864f118d01a600b80691c6601ec71d801d0286005c2568dc4810719bc617407b803a050c00b80691b8a38cc03d8e0f0092020c048c2cb1c39020e0d6830e80d301ec00e8017010601a4049809b1fca403c3ca86930e4641f4048815724be03e47ba409b812612b40344093812601a600e80ed002e01a482084cb028e06540ab85d480d3026c041807b002e01a480b82cb1fd901a604d8083005a007419b8068813700b400e80ed00f6050c02480171d7a3ad474884cb028e0cdc01493231d8602bc272843d1a16100a041c01d00f60124b6a830f0106024c256810c812701ec00e8143002e3ad43638e90810701ec00b8fed2082414c054883680f700740a1801700f638cc6e28083262a3872041c01d0286)) (q (ReplayFast.packedGroup 6 0x17602e85c3003a03d40a1807a81eb050c140826d037e00dc0d981fb004216e203dcf1b037d0176a9495bb00ba050c10a405d8022007455387ef0fe61e74a8e82c127ae0aca026d5df04310046874807d018e017408181af00220134add855103310046081807d018e039402182d30b8601740d791f10e3e1dd4a94801080bb010c03e81a900f6149c06390e900ba0b4a05fc0bf041901ee03d8043003a01f402680f5027a5694101413d8d3256940f040f580fa013403d8043020606641698021006e06cc2e181fb09be35a203dc04300f63c6c169407b8ae23c6c85b879902de0164264963305da19bc09f9377056901961e082c0803b010c00e807b083a439426f93f5087a482c08a94fd048201542b8806500e6052c33d85910fea42ec239848c80cb01ec09e841d21ca137c9fa843d24160454a7e824100fa424c3fa90bb01e9007603d920b29fa015413b801d02920554138813d020609d40dc8065037d04de2df85c103a501ee02a90e90206482c08a8143029e04dc021815f088601ec10a81b904ea11d4125415f84320b04a0581e080f7130c2b8844302be0ad403d82c282bf11d49e4413d80aa04f420e90e509be4fd421e920b022a53f4120857102c2057c849416180861074a7e82410986159c3b040f5a4f6031a02ec2bd01d6026402e825b02c2400c07a4161a1ca137c9fa843d03b604f49059093022a057e9c787f4827b43a408140f58542015497940eb857a03ac07a841b0d3204862a8828a81eb03ac2e180992006096c010828d0b2a0872075c0eb050a076c78d841b040503ae20e842100bb074478d8098809b012c874823a8097099402682cf005e08d402e804b08e608dcadd84cd04bd00be132805d027a057c12f802f046e2d8c0908256805f0134167802f2576095a017c15f04be05842f0824f00ba0724017804d059e04f412285c70a320a6414680f5085e03aa0b0c04d059e110c0af825f07f604f412285c70a320a3414c8b151656088c28e415f827a091402682cf00ba56ec2ee82370532110c146815f04ae087c21087c101ae0bf426182b1160a05b4584415f80ba013416795bb257608da09ec05d0bca04f43358236827b0174026806704ae4aec16741219bee091207ac24500ba0a342a18299053a2c3413c92f4809b11e402640b79746034c6ce81e280c7116422f85fd0606196202ec2650242097c07a8237039a018c28c8363096a11cc12b841703fe017405b823501ca093c2f082fd0a06133c30f8245045a171c544412181ea08dc20d826500c611e4090825702be04f4122415f81ea08dc0908257265e08d420d916d09be09940318473039a096c936412184ca018c23980f5046e106c0e68047286a02dc3d587af049e1f14390812105fa565c34f4121ad82533412240f584ca012e0258062809b018c132404b888612d4239816106120d4c00383ff01ea000417e8415200e1eac0bb87c508d5001e22184b508e61e643cf87a50f7e1f1485d8415082654dc254846908d6121c003804b009a0ec432f86190652566c3da82fb09aa17d207ad17f04ae110c25a835308e611e41fd83ff0052073407a807f057e048414e40f587f6057c11f925f01ea055c0e684ab00524f543ea435388e618c4a1f434f8a32150a074c67301d21312008c0110f750d3600886c08697004422243478022183a1a2c0110ad50d0e008856c867b00442c343398022154a0e5c01103950cd60088378865f0044a38432d80223252193c01119310c8e0088cce8637004466543198022333218ac01119a10c3e0088cba8613004463042fd8022393217bc0111dbd0bce0088dd885e300446ed42e580223ca2171c0111dad0b7e0088cac85bb004479042d980223c2a16ac0111dd90b4e0088f0685a300446e742cf8022395a165c01119710b1e0088cb6858b004478c42c380223b4a160c0111da90afe0088e4a8577004476e42b580223b42159c0111b910ab60088ece8553004476c42a580223c2214fc01119910a760088e5285370044789429780223bca149c0111ba10a460088c3a851f004461e428b80223bda143c0111de90a160088dcc8507004465342818022372a13fc0111de109d60088ee284db004477342658022397212fc0111cb1095e0088db0849f004472f42458022394211fc01118c508f60088eda84770044793423980223cb211bc0111ca908d60088e5a84630044786422b80223ce2113c0111ddd08960088f2a8437004478a421980223c4210ac0111dc9084e0088ee8841b0044792420780223c8a101c0111ba507860088f0483bf004479a41dd80223cc20edc0111bad074e0088f3283a3004478f41cf80223baa0e6c0111c9d07160088efe8387004477e41bf80223b820dac0111e0106be0088ef8833f004479b419d802237720ccc0111e39065e0088ca883270044663418f802230e20c5c011198106260088c9e830f004466b4181802232820bec011193505e60088cb482d3004466141638022328a0b0c01118b9057e0088c5e82bb0044662415b802233520acc011193904ce0088c36817f172431f405f8276017c42a40158b9a05a2007c015001e02fa087c085096a11cc39187290f7e566c85d9537095215cc2ba927b0a9e122c1d8843f283502ee3a187410ed61ca405d943681a31194ace8ba08153117c06984592b3a) (q (ReplayFast.packedGroup 6 0x29607a804b01460a0409295bb050a099c01280850e5242ecacb8d34814703d4025802f0262106cb6082f100ba067203ec08f009501160478202805f011414282f100fa043423980c7005e0a04092857d279203e4101407d808a01f405183590509028e03e8045014609bc14240a380fa1794aa78293033a00bc140807d0bca011406382850246094433584c7040606b41b381db0146193c20f86511329028e1b385e903b501f6017828105a201f405183cf0339028e07a804b05a201f409981550caa0bc203ec13305a201142f080a3040601f428392be80fb03d46db80991c1e171c03e40a38226028c05241138bc203aa052c6890992127407a878081471a242648499087a127408a80f507b2012a017c02f0406031c01380a505260bc4051819d256e04340a3932281470bc435a802f0406031c01380a50526011414292b7021a028c17882d1026605541a781da814b537c0228285022604340528691226205b40b0811305a2179491383e327ee0cec08581db0bae0bc20b6c1130339029608980a50bca04341688161833a135c1784113808a0754142404582c20114089813282c308a402241138a4e03d41a3404582c2011408682d108da0bc2022c15f004a044c2f08045052609cc1f084df049a0bc49f6808103f21cacad7876b1fe1044e07a804b008a0a4c178811304e617940ed819d0b8a06a43278425049a439c574416185e2011414993a90227076c12182d0808b057c1318025008a0a0409182f11fe6076a022c11303b6057c131802f04061394022810d099e1a241c496848227076c0af819d05e20e140868113050200bc10180f70c2a0b42089c15f033a0e14086810b06aa05d409183cd02c20b249b5813b06060efc08989ba82c30e94159415f81ea012a0aac1551c86171c72441558b92174472040eb89921a24075413385a204cc14085dd02aa08a41014155818e4db408684bd26ea0acc3aa813b26f6216c1758123052504ce0178203018e04cc1488007021a132c17894df05260974b4b8689028e5b34231819c800b11cc2be8005256d0546100814bac6e4f5a0a4c1d121be07242a4828b03fa2a1a09ed2bd051504d603082dc82630bcc0558202825f009c00f8202825706c43d3412784c24a148c0402380464aa2090d2712405042e0ce86a505e1040625a94408013009c0e9810107ee48fc95084df087a06d41bb818304a207d417b811d07e2021400495f70e4504060a881d281eb03d400e82f081ff56ec04640f5806e0bca049c443040500be01782f101260434265813520ea501c99191312b3a11ec0ce4093896a0bc4017822924be076c0ab8093263d00be159802f0526031c07a810d0ebe0bc207ac28f031e01d2017c02f01ea0b449d4810c81eb0bc4239802f05a2031c13985e5073612d417087a7263e08a40ed402fa9be043401b802f05e20e6c07a828501f356ec89c81db087a4c9207ac037005e4af417840eb81fe03a61209696818f00dc12b408daa5a00cc0219010800f001c92c407d8a320a342be812b0012493203dd30309510176239964b020101362b8847323c60a4c13490870909012626f87870699010602181e0806f00dc020820700924ae444e814321de08c41628227038a049c27a83a505e20d0c90540418082012601b90e90449010601b889d02860b14113812700820bc490583c10685010623993c4806f010ca818143006e015402090e90216012413d846d037d0126a958041006e0154874810b04fa09ec23682870efe0ab2020c27d048201040a54037853209ec13e8037037e0a5c143828507920a3445c8305110a400cb4a8120806f09f401b814b05263da4121876704361c6cb4a90a3043100de01b8241008343a4a9582d3025a0ad201bc29904fa00dc0fc81fd03f6076c2ee828d054e11fc22f88bc806f0a3414c827b04fa01f4442830511720f242be8f6901f2031a00ec0410092170c14a8037008206a402480eb003a013426f84e721ca080a026c0410d0e0126020801d00860b440109365006d010601b8011003a0104026804900ba01ec1459647055901ee02e801d009a01240208037002250240f096470569017600e804d0092010401b801100ba5024b1881e10296049c26182b880bb01ec026d52b00ba004400e804d0526502c159404d80ba013401b801106720234b2282c2811b00dc0348010809b01742e18041006e0134160405daa5201742e182a1008200dc008801d01d60a2c14282ad01d206d414c828d279604bc04c405d8b860a84020803700220074b1880eb05160a1414c8249051a4f2c04c812f036a40ecaf08f7e808300dc008804100ba170ca9480eb21ca137caf68c890fdd01760219529052d0106020805d00f7010c14b405da812052ca0495bb054a16fc01b80110ae2094c8bd404985a250241424041806e004400e804900820a4a024c0370022092402082872b764f6c10d40378022007402e807b006e04c41408049037e5024add963104ea073c10a8aa70a021fba024c01d00ba01ec01b813105020124046869904e9012602e807b006e04c407a805d00f600dc09882150092004203dc14304da010c13a807b0286010c13a80112a52085455396510fdd017602e814301eb010c13a405d81ea017409e413fa79609b209ec14300220074140847523c6073a07ac1430371) (ReplayFast.packedGroup 6 0x4db422f80e710b6045c091823d01e20b0a073cc5305c501c60f58051005a01c40f7906c814f073c62982a8803700b40f580510096006c90580a700e1039601681eb03de014403880e5009641b490540e5819e061402881eb23d209b40f7861b18a60b0206ec23b032605a400381d0819f07ac0f78051005a4a2403840b784ea3f7413640a380a210848db804b04ea3f8413640638842018a044c1030449018e185830706260222015d0e700c655b4a16854929fe2de401586d50d92309a015cb7918021af460140198a4e002401b804b0032193c0518231005612ec05b82270996033c0e4806321ba07142728be6819f10ac5d640b7806e012c00c8527263a07140e4842b085a0e8a015c5270012028c11885d10c9e12ec015822709962fac0318c04805712ec11885d1006e012c00c852702ea4dd498e82bb038a05040b8936b04120fd4ae084910055028e29380090c9e00dc02580190bca028c25d80a526ea033c15d84ff005a434c21480b6819f12f40ba85270012193c01b804b0bca033c00c9375057605c41e9959d17d9033e29385190b8a2ff48ac8c04801300dc02580090455028e01b804b004e179426580a30f4e132c98f81870f710296293822704fe4c7c35287a7014a1e6c95081be81971a2426480e92619031e11485e50016007c00a80c323a201d433581be8187575c0e740bb893210142cd40b988f6074a052c26f06ce03cc2eb40a3a3da1e6c1fb923f09be10f42ce941109350256265809503a604dc35284bb0cc210ac5d840958ae2132c2f595a30836083403685c109760b045f5959d280d024e87482e481070694169407b803e01d64c29293043901be2b881268067002c8ce80148043003413640158032012c01b81df007a08940c3815b0016010c0a180330462089c26180e500de01d4a928015038a00849e7820700f606cc21e84df0ad257ac15d87cf2bcd01d611380e5046208940ef86b7058901be0a18227008608c401b81df022a0d0c0a78475058a19ec1e487c8802b006402580430462002c0ee803703be54940e28021002900f600c802fa1d2012a00cc00b003e00649b28226803300bc1128019046200f403780cb040d01be0c3815b00e900f6017822509960064118806121fe081a017c00b005e0ba40ef402f803208c4005802f058a04a42f2801f08e612d4a1a86ef0f4d00be00c82310bca002c00f8273005e081c00693d70886149c3d1872d2802089cb5e83e325f603cc11590e301065b62017c019046200bc95881dc805f006411882730bca002c293802f01720f8c97d81e708e612d4a6c943502ae1e9c0ec82e128965a3a017d367044d006600c81df007a089c01782c50016061c0378207034608a40e281dd04b24b5a01ed5d7001500be01e84b3005e12f4113403d84ba002c01e82270792531c0918729232e469a01ec00b003e00bc26784cb04560894239820a805f002c017820700de0b1412e914105ae10f41128147007a501c11582bb0976047442e402f801600f4115802f09760b1404981df04520774b13809481270f2c12e85cf15461c4c0ee95a5044900be0378207005e03f40ef406f828a007c06481c501fa077c13c9317019d00f6005801903be1784017820701d63f84112402fa86a1ebc390822923ae077200cc0fd001700bc179803d05a2002c2e182f0801700bc005810d00de0a4c17980f503e6012a005c06f052603d4025802f05e600f4168826100324d14159878d08ee0d0405180bb020a04bc00590890b1501be00c806f0502024c08684cb029a126a049c02f05e600f416880a5033a15dc07a804b04c211cc93b87f52176028c049831c814b00bc03782810032522c08680a508e60bcc01e82d12aee028c142805704050296239802f05e603d4025839b014604bc38a40a3807a0b4407a804b005e0bcc00c807b2372076c26f803080df029410180a3021a05d4190806e814b028c08680f5007a012c168802f05e600640138049033a173c32980c3242e0aca051c0f5007a00bc179857700960b4499b91cc80631734018407b88365652026c47302010126264948880330064024804d02bd00660af80a30406043401782f100f60e6c094828f031e0a4c23983490032076c98f87a72c920bca03dc2f1021a028c101807b087a00bc052927b0f8e1f443d2872d0dda3834add931f1c7d029605282f081470bc401782f3014602962b8810d087a4fca051c10d08e601ec2e1843d08c203d4147818f00960a14013826129ca04941cd926d05260a0405084df09c2039c412810703b501ee01e82d0809b10f48a0803d005e095418b404988a2080a01ec02f007a0bca022c267004a043a01ec0a3040601140ed80f500960bc42b885bf007a4f94142403d807a01ec0c784bd01ba0a0201ec07b0bda01140ed80c705e216fc0268519021a13245fe95070466143c5fb8a89009214e401e8a6b03ae3012026c473008a076c17885bf018e03d4025825500f617b402685190062012401e826b25ea2b9a03dc19d00f60434339804503b6172c07a804b0aee1484356407b833a0294159847709760bc4085857100f501be15980f500960a0403783a4818f028c10140a581460c8410140a381ea012c0178060808b0294051810d2b4a03d4022804a814b149c07a841b068d028e052820301ea012c051936d0501)))) (q (q (ReplayFast.packedGroup 6 0x50421b82c1022e216a00ec0010332054c016832f05ea050421b862d02d621da00dc001002e012c00995b90332098415081750432048c1e4805f00a1005e001800121d20222009c003001600b400082e505ba43a400082e500964c7401381c3048e02048a0872b0e4e1ca421e87750f3a465c1fb84df002e07e4088804b01021ca48cb800105ca0a840d58e7902460f241739557067e4dac0094017887a000417282b7033e132402493870356004e36b823c80070a8400091c10e3247b400182dd0026012c0799490802700040494003a3821c643cd91ed23ce430c02590e903310006000804b0286004c293801b0006002c00e8017008209b42e684c323821c648c887f124aa0864a94832f2bd90076009801b0006002c000804b0286010c16c82d502a20b72001c01b0002012c0a18205241654ac08a801d05aa0b7411e8475276e4f0c3e3800320f20cf200ec0010096482c08a952b040a006c0098143003a0114014867b05890116136821901360b02014c4e1096a0bba00dc001009600cc0bd808c802700040258013015e005c07f82dc802f0004025814300260b5402182d9002e070ca9481ab003601a4005401b802600040258017038654a40d594fd03be54ac120812d0479005e22180010096050c00982d50986010c16c8029002e002c067952b034e08f200bc1fb0295004e000804b003a050c0198227040a482c26182c502360d0a000c033002e0004009801b0aee02ac25a84732b36109c3e387d909b654dc23782188037000407680172daa00b4009841d030a030425a96c1087a567417c96270c06119c1f78057026e10b40684013802e000409a803b0066021c20e81850f0e02bcace80b5265a077a000c03300260b540928001002e11e40c2843d009e077c99280ae8027000401d801708f200cc20e8787096a013c05a8013044e073c28c85bf175210b45dc4013800200cc3c380170076107423c804f016a061422a844d087a0a84029812500260be430180450035015e0e282bb004a099c306404588b2037c11082ff0cb2418499281c519a6011200dc1dd0ae24fca009c7870076107423c804f016a061422a84b50542014c10b801300f251f42dd85150fca0a7c10d80b102360aa2000c01b04da049400b81350aee11cc25080010e29006e0308017820a005c02e8085006600b412a805701da006c18782c7059605e40f0828b08e612d404b8219028a027408f82c10142209402d943902fe49aa04ec0250dda1ae4087405b828a03b401680a124be083c412943902ca2b6c935401b80ae095400d809100b60b7c0cb800681230a0c0b1800680b7110c076802d08f2139c9dc80ad0f42045409480e70efa56b4050925f19e2083c940816702ca0274b3b8adb24d6066c02d84cf0305015e136827500ae06fa042c105002e017412a808505ae09b2042c01708f2021403f8032810b005c02e825508f2021430580bd020e03741a584750dea086425a80910d861762042c01700ba09540978085088603ec10c4085810a04a48a08218810b1844042410788f2182c05e80dd06961bd4160405d802e0b74221803181e6450200bc105002e0b54018800b083a06143c380ed00f25674079805d038e2b1202ec0170062002c20e818501e6041416a80ed00f207e401d8107033e1e1c26f843d096a0b6418a83190386009430981df0c1a06ac2e486bb047a15a4057403180aa00ca00bc033002e061421e8787083a00c402e82308063137c13081e8802f1e1c26f801700b20984239926d0455005e0c2841d007604140838275007610740c28107096a11cc123818102b21e1c26f8185087a11e4a578335002e15a401881ce820f03b45c784cf00f22e2cace83a108cd04169b680f32a6a1c8c08282dd0aee566a082c0f3020a06149b3800a820b10f42f8410385b209640e140a580860292080d18b001503e611582070ca60aea07bd5b905a503d60e782d5027e09d2067c115024a033a009c1bd002503ce12a824705b103a693d87c70f7e12d423993f30f2212a42d68bf1085a2fa2067d20b0095004601b822500220b92065c6272262590429d40b7ab72012a052c0610095023e21084c90bce10c2039c05500e608c2038c17d0312001c136406580b208ac07b81b480a309b403282188037018c03880a3011e09d4123801b004e01441858301060e0c4c18881cf292256e498e872705aa06fc3ce95ff222e068411783f7051206e426f831f03e20852047c07101460fec0478135001a536c06580a48147132c028830b0622051c07691e9032a079430d817280e3028c03883fb00a2186c06781e503da110c16b824123d202dca6d82cc814701c41fd80510c3603a40f291e903ca073c84c80a280e301c407480f181ce46fa074c30b060e0c4c188823b084217fa038c071019e039e08f832d064e001a067c02d00a20c2c18383130622084c07692c10e160b4c98e81ae80e30144185830706260c4499e91bf09ca084c0d780ed0e15006e072801b00a207bc30d80cf00c607ac28b91e9014e01c40dc80e70426104c3d391ed0f3650c495083f7290e04740df84df05aa0ddc10a40e7831205f4003407181d201440f7861b01ca006c038936d0622117c073885b022e048c15a82c329b636b403040e980c6033c02881ef0c36039400d81eb23d201c405383112b72) (q (ReplayFast.packedGroup 6 0x4c00c80090a3217140628bb8802310a400980170022006c00080cb0011004600880008037005c00983fb000200dc025801b084603ac247401b802e000421884c907a5005e216801b002e00042f0842b093a1264aa080b32b3a119a00dc01b000217842f2869507ea55b489880130c52002200dc017005a00042f085e5028e03b491287cd0d2a03bc29b832b041d005e0008037009600f400b81470026002c2f091af22c2365cace91310f4e261405c40178026002c00080370096365c3d389850185004e0008013002e006c920917308a24b1c2789379085e126200dc001002e17842f280370096074410381e1041a14640d2802b0c9e002c00d8bbb085e12ec00f40178026000400b81d1040e00a42658147263e1eac3e2849b264610f4071820c8053004c00b826d0026005c0e882070a32000401b804b2bae12f49ba800b0582006c3aa937b173e10a48654017800200dc025919b0052132c26480c70642589c018801707ea0aac0174031a55a0002017c01707ea14ea014d173000202ec00086890d2a589c2b290ff0196005e17b827f0782060a009c017002600a40008037009600bc1128089034a0b4c8e8866b035d00be01d8033083a0614ace8363174214c42978a6128422e8a014c0170026000410381990066006c0148067051612d40008037009611cc98f87a70f5647b43ec910109520864352806b041900a6103851903c2171c49f4017802600042f285e1002e081c0cc800f041a146432784c10036007c21795411775007e000801b0bca07842f08ba902922ffa00dc0e50a45005e00085e5006e012c00b841d001600cc0418014802f00042f0962700764bbc20695070b2e00042f085e5006e012c00b82310456071432782591599005e00085e10bca00dc025851921022eec327805904b206d2009c001006e012c11d81d102ba0a7c0ee80330f0e10740c28b632a0e00e421e80992b3a184c074821b023e0d241544011806e03ac025400f800200dc025800b0066020a001c63b04710006001800f0002466cad2800b003e005400b801100ea030a008c0170022000c000919b002a002c8b995a5039e004c2df8109094604e200bc00322360002009c0030002466c00a80110ae246a40054011800600048cd800f002a002c00f95a5015e01d488d82d480030004044800105ca08942b88055001e062c001943500da1e9c17191ed23ce0404a0b82d304d206bc21c829a801f0004025802f0021000e009802f001e004c0018001002e072c1bd842100e5005e00b800f0026002c030801b003b575c13a401b80c20b64265800b004e011ca1a92a90f4e10f48f6879b270e0fdc15a806d0b06462a00bc00f0026000c16e81d1008207841bd804b0016005c2658147040e5b342b8959d235202548b0891f094a128c43b86812826249a00bc1d106f6002caeb826c801f004c0178003001e07440098001048e005c347800a802f0a8402a8337084209b4103808f0116196c106400f8542004c00180170036132c0a3833701da028c912829f0f9a00a41999433001e47a200dc0170006004c017801b003a00d401881df044e08ac07c85cf008500c601a801d0036015401782a10002022c021803105aa08f4329819e8063006c00e8031006a0a8402a80010116010c259802f007e018c02492f7008a00b4aec95cf00ee155c626800e80930fcc022c21f1e360ab49ba81be80871d540b880db174100fe0e7865b03a500d62148031803a006c2188421015e073c0ee81d3026e046200ec08f099200bc01380af03ba170c037401b805e091c01385bd003613242f380af03ba0e342b8872323024ddc33791db0551006e21682a10bde1084a48872b0efa2414b4b84bd0cde089ca3182d4802f000c009802f0016091c8c5872b0efa1c8c8a08441088e10f41f58015002e006c265814701920074b42866f28c60c6c191968b0479007626582a1280e10f4018401b804e0b540c682470ae2170c391914123024ddc21e866f2d2606e200bc02f0016009c9b240138002066417280130016005c169801b0096050c10993cf097a06bca94829b2a561cf4171401b80020b9400b80fd05a5005e021807c8027000402a8088800700040018013002e0b9410981430096018407b40178026000c00b802d21d2012c0138061003a132c0a380ed006a489400d87cd0cde55cc4ae843d07fe1e843cc87570f4a00fc18a8029082a070c081909a807f009c2e6826106fd00a62659225028e03b40ca83b703ee00b4295916702e60704909809f0376035200dd0e900350076874804b00c20b5413a90e9016d005e00980030a4e002c05280f5002e051c0a1804b014a0b642658247071d005e0a1804b2d8e002a009c0030002066416e826d0026002c0a1804b0a4e108c8f781e12d82081c070820c8027132c18787b903c20af410340038006004c00b801b8096018416c8255032208c200bc0030002010c87482d28027000c020804b02ea004c10c812300a20b7400081990a4e1d54050813b05923aa4103908b064a036401f828b0b5e0354994850f0662185c1a840138006010402582dd000206640a9817500260b04316816b022e2132009c141040e08441454003802e012c00995b90b9a000c00581750a4e006c00e8001033200b425e802907f2241c49b842f125100a60a9817505ea) (ReplayFast.packedGroup 4 0x49409e8001000608a400581e10012149c1a28037009613ec10f83a9036e091c00282188017000400182290012149c1a285dd006e012c06696b106f65b54145819909a2009403592b70431002600080030452149c01b804b001600240068033002a0664aeb80210996051cb6693232b3a0ee410640098016000400185dd045200dc0258033002a00240f081992bae09b42658147264608341d484bb0b921a6a004c009000200dc0258047001e007420a84cb2221003e000803700964b4c16d80470006149c2bf8415004604843d387ad088e11048f6879b1006462c1fb82af05450026000803700960b4c095943480070004004801100061794009800f0029004e0008013001200dc025802707f60154044801b003201fc30580168033002402a80190111006e00080370096004c00880030bc21794032844324b21e7c3e280e2802f0d2c0264003800600cc00080370096005c009800301e20b5c00483fb0c1609340484003802e0044004801307f608940448055001e5af400140178012005c00cc01307f6000401b804b26da01c200bc2130022002400080370096089403d80888023002400983fb000200dc06e804a8013005c23c8013000200dc02580110862132c00480c303ba0034053800b0116010a004c017002210c426480010036))) (q (ReplayFast.packedGroup 2 0x15423c837b0116000c0048421005a00042ee8ba10c96117c06980a91a560c0c18680d1257e156ca3240058002000c114800b03c200242938345000a035c5c780bf0515001600080030012002c2938345084201542ee80050112022c04780a9124100160008003045209b40058037009600240f08527068a) (q (ReplayFast.packedGroup 1 0x8943e18227022608ac07c83cf0eaa4dec192913516e5002e004805500160224003c001006e012c00282db24b2001c3cc87a50ac5002e00180090842) (ReplayFast.packedGroup 0 0x30012108400085dd0452149c01b804b000a002c00680070462)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34964 : (runProg 6 (evenMask 217) (s34964,get4 s34964 0) p34964).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1.H3 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 50] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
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
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [58] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6107 := (m.poolC false [6, 12] [58] 0 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [58] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [58] 0 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [58] 0 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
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
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 63] [24] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 29] [58] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 29] [58] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6397 := (m.poolC false [17, 63] [24] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [58] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 51] [58] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6699 := (m.poolC false [51, 63] [58] 0 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6709 := (m.poolC false [54, 63] [24] 0 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h35 h36 h38 h44 h47 h72 h74 h85 h102 h103 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u99 := (R u35 Z1765 35)
  have u37 := Z1871
  have u101 := Z1872
  have u97 := (R u103 (R u101 Z1894 101) 103)
  have u109 := (R u103 (R u101 Z1895 101) 103)
  have u117 := (R u103 (R u101 Z1896 101) 103)
  have u69 := (R u103 (R u101 Z1897 101) 103)
  have u39 := (R u103 Z1958 103)
  have u111 := (R u104 (R u103 (R u101 Z1986 101) 103) 104)
  have u119 := (R u104 (R u103 (R u101 Z1987 101) 103) 104)
  have u71 := (R u104 (R u103 (R u101 Z1988 101) 103) 104)
  have u40 := (R u104 Z2011 104)
  have u43 := (R u47 (R u44 (R u35 Z2175 35) 44) 47)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u33 := (R u37 (R u35 (R u1 Z1672 1) 35) 37)
  have good : Claims4 f s34964 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3823,Z7639,(R u1 Z3 1)⟩,⟨Z1008,Z5230,Z1008,Z1008⟩,⟨(R (R (R Z1735 u33 33) u36 36) u38 38),Z5845,(R (R (R Z1735 u33 33) u36 36) u38 38),(R (R (R Z1735 u33 33) u36 36) u38 38)⟩,⟨(R u121 Z2935 121),(R Z6791 u119 119),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R (R Z4783 u8 8) u72 72),(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R Z1144 u85 85),(R Z5392 u43 43),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z2342,Z6086,Z2342,Z2342⟩,⟨Z3187,Z6943,Z3187,Z3187⟩⟩,⟨⟨(R Z640 u5 5),(R (R Z4858 u8 8) u72 72),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u91 Z1380 91),Z5537,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2583,Z6308,Z2583,Z2583⟩,⟨Z3315,(R Z7094 u71 71),Z3315,Z3315⟩⟩,⟨⟨(R Z803 u8 8),Z5087,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1528,Z5736,Z1528,Z1528⟩,⟨Z2755,Z6560,Z2755,Z2755⟩,⟨Z3589,(R Z7395 u119 119),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3862,Z7693,(R u1 Z38 1)⟩,⟨Z1032,Z5305,Z1032,Z1032⟩,⟨(R u104 Z1863 104),Z5864,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u57 Z2951 57),Z6829,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R (R (R Z4803 u8 8) u36 36) u72 72),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1201,Z5413,Z1201,Z1201⟩,⟨(R Z2381 u102 102),(R Z6112 u71 71),(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3210,Z6981,Z3210,Z3210⟩⟩,⟨⟨Z681,(R (R (R Z4879 u8 8) u43 43) u72 72),Z681,Z681⟩,⟨(R u27 Z1399 27),Z5570,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2644 u99 99),Z6358,(R Z2644 u99 99),(R Z2644 u99 99)⟩,⟨Z3359,(R Z7134 u71 71),Z3359,Z3359⟩⟩,⟨⟨(R u65 Z859 65),Z5109,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1554 27),(R (R Z5764 u36 36) u43 43),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R (R Z2804 u102 102) u117 117),Z6699,(R (R Z2804 u102 102) u117 117),(R (R Z2804 u102 102) u117 117)⟩,⟨Z3639,Z7438,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3888,(R Z7757 u119 119),(R u1 Z89 1)⟩,⟨Z1095,Z5335,Z1095,Z1095⟩,⟨(R u44 Z2119 44),Z5968,(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z6879 u119 119),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u74 Z507 74),(R (R Z4820 u8 8) u72 72),(R u74 Z507 74),(R u74 Z507 74)⟩,⟨Z1238,Z5458,Z1238,Z1238⟩,⟨(R u44 Z2447 44),(R Z6148 u71 71),(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3270,Z7031,Z3270,Z3270⟩⟩,⟨⟨Z707,(R (R Z4895 u8 8) u72 72),Z707,Z707⟩,⟨(R u21 Z1455 21),Z5606,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R Z2672 u36 36),Z6450,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3446,Z7297,Z3446,Z3446⟩⟩,⟨⟨Z918,(R Z5150 u36 36),Z918,Z918⟩,⟨(R u91 Z1596 91),(R Z5785 u36 36),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2861,Z6727,Z2861,Z2861⟩,⟨Z3725,(R Z7486 u119 119),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R (R Z4763 u8 8) u72 72),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1111,(R (R Z5374 u36 36) u43 43),Z1111,Z1111⟩,⟨(R u44 Z2235 44),(R Z6031 u71 71),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u57 Z3112 57),Z6917,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z565,(R (R Z4840 u8 8) u72 72),Z565,Z565⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5494,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2553,Z6246,Z2553,Z2553⟩,⟨Z3288,(R Z7068 u71 71),Z3288,Z3288⟩⟩,⟨⟨(R u47 Z737 47),Z5061,(R u47 Z737 47),(R u47 Z737 47)⟩,⟨Z1507,Z5678,Z1507,Z1507⟩,⟨Z2692,Z6510,Z2692,Z2692⟩,⟨Z3515,Z7342,Z3515,Z3515⟩⟩,⟨⟨(R u27 Z945 27),Z5177,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1643,Z5814,Z1643,Z1643⟩,⟨(R u104 Z2899 104),Z6765,(R u104 Z2899 104),(R u104 Z2899 104)⟩,⟨Z3763,Z7527,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3828,Z7646,(R u1 Z10 1)⟩,⟨Z1016,(R (R Z5269 u36 36) u43 43),Z1016,Z1016⟩,⟨(R (R Z1759 u97 97) u102 102),Z5849,(R (R Z1759 u97 97) u102 102),(R (R Z1759 u97 97) u102 102)⟩,⟨(R u121 Z2939 121),Z6800,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R (R Z4787 u8 8) u72 72),(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨Z1148,Z5399,Z1148,Z1148⟩,⟨(R Z2351 u38 38),(R Z6093 u119 119),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3198,Z6949,Z3198,Z3198⟩⟩,⟨⟨Z647,(R (R (R Z4863 u8 8) u36 36) u72 72),Z647,Z647⟩,⟨(R u91 Z1385 91),(R Z5544 u36 36),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2587,Z6328,Z2587,Z2587⟩,⟨Z3321,(R Z7114 u71 71),Z3321,Z3321⟩⟩,⟨⟨Z813,(R Z5092 u36 36),Z813,Z813⟩,⟨Z1535,Z5747,Z1535,Z1535⟩,⟨Z2771,Z6566,Z2771,Z2771⟩,⟨Z3602,Z7405,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3873,Z7719,(R u1 Z45 1)⟩,⟨Z1036,Z5318,Z1036,Z1036⟩,⟨(R u104 (R u103 Z2042 103) 104),Z5869,(R u104 (R u103 Z2042 103) 104),(R u104 (R u103 Z2042 103) 104)⟩,⟨(R u57 Z2955 57),(R Z6837 u119 119),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u74 Z488 74),(R (R Z4807 u8 8) u72 72),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1208,(R Z5421 u36 36),Z1208,Z1208⟩,⟨(R u47 (R (R Z2403 u39 39) u43 43) 47),(R Z6121 u71 71),(R u47 (R (R Z2403 u39 39) u43 43) 47),(R u47 (R (R Z2403 u39 39) u43 43) 47)⟩,⟨Z3241,Z6989,Z3241,Z3241⟩⟩,⟨⟨Z691,(R (R Z4883 u8 8) u72 72),Z691,Z691⟩,⟨(R u27 Z1404 27),Z5576,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2648,Z6378,Z2648,Z2648⟩,⟨Z3376,(R Z7160 u71 71),Z3376,Z3376⟩⟩,⟨⟨Z883,(R Z5128 u36 36),Z883,Z883⟩,⟨(R u27 Z1565 27),(R Z5769 u36 36),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2813,(R Z6704 u119 119),Z2813,Z2813⟩,⟨Z3645,Z7443,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),(R (R Z4749 u8 8) u72 72),Z7765,(R u35 (R u1 Z101 1) 35)⟩,⟨(R u21 Z1099 21),Z5340,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z2148,Z5990,Z2148,Z2148⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z6883 u119 119),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u74 Z511 74),(R (R Z4824 u8 8) u72 72),(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R Z1248 u72 72),(R Z5468 u36 36),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u104 Z2475 104),(R Z6156 u71 71),(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3274,Z7035,Z3274,Z3274⟩⟩,⟨⟨Z711,(R (R Z4899 u8 8) u72 72),Z711,Z711⟩,⟨Z1483,Z5656,Z1483,Z1483⟩,⟨Z2678,Z6470,Z2678,Z2678⟩,⟨Z3456,(R Z7305 u119 119),Z3456,Z3456⟩⟩,⟨⟨Z924,(R Z5154 u36 36),Z924,Z924⟩,⟨Z1620,(R Z5792 u43 43),Z1620,Z1620⟩,⟨Z2868,(R Z6732 u71 71),Z2868,Z2868⟩,⟨Z3743,Z7506,Z3743,Z3743⟩⟩⟩,⟨⟨⟨Z181,(R (R Z4767 u8 8) u72 72),Z181,Z181⟩,⟨Z1115,(R Z5378 u36 36),Z1115,Z1115⟩,⟨(R u44 (R (R Z2244 u36 36) u43 43) 44),Z6042,(R u44 (R (R Z2244 u36 36) u43 43) 44),(R u44 (R (R Z2244 u36 36) u43 43) 44)⟩,⟨(R u121 Z3138 121),Z6922,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u74 Z593 74),(R (R Z4845 u8 8) u72 72),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R Z1328 u10 10),Z5503,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨Z2563,Z6254,Z2563,Z2563⟩,⟨Z3297,(R Z7076 u71 71),Z3297,Z3297⟩⟩,⟨⟨(R Z771 u71 71),Z5069,(R Z771 u71 71),(R Z771 u71 71)⟩,⟨Z1511,Z5696,Z1511,Z1511⟩,⟨Z2696,Z6521,Z2696,Z2696⟩,⟨Z3522,Z7350,Z3522,Z3522⟩⟩,⟨⟨(R u91 Z970 91),Z5182,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1649,(R Z5818 u43 43),Z1649,Z1649⟩,⟨Z2903,Z6773,Z2903,Z2903⟩,⟨Z3786,Z7553,Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3839,Z7651,(R u65 Z21 65)⟩,⟨Z1022,Z5279,Z1022,Z1022⟩,⟨(R (R Z1763 u97 97) u102 102),Z5854,(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,⟨(R u121 Z2943 121),Z6805,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),(R (R Z4794 u8 8) u72 72),(R (R (R Z322 u5 5) u8 8) u39 39),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨(R u21 Z1164 21),Z5403,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2367,Z6098,Z2367,Z2367⟩,⟨Z3202,(R Z6957 u119 119),Z3202,Z3202⟩⟩,⟨⟨(R (R Z669 u69 69) u109 109),(R (R (R Z4867 u8 8) u36 36) u72 72),(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨(R u91 Z1390 91),(R Z5548 u36 36),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2591,(R Z6342 u119 119),Z2591,Z2591⟩,⟨Z3327,(R Z7118 u71 71),Z3327,Z3327⟩⟩,⟨⟨Z822,Z5097,Z822,Z822⟩,⟨Z1540,Z5751,Z1540,Z1540⟩,⟨(R Z2778 u38 38),(R Z6665 u119 119),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3615,Z7423,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3877,Z7727,(R u65 Z65 65)⟩,⟨Z1040,Z5324,Z1040,Z1040⟩,⟨(R u104 (R (R Z2063 u72 72) u102 102) 104),(R Z5882 u71 71),(R u104 (R (R Z2063 u72 72) u102 102) 104),(R u104 (R (R Z2063 u72 72) u102 102) 104)⟩,⟨(R u121 Z2976 121),Z6845,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u74 Z497 74),(R (R Z4811 u8 8) u72 72),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1219,Z5431,Z1219,Z1219⟩,⟨(R u47 (R (R Z2408 u39 39) u43 43) 47),(R Z6126 u71 71),(R u47 (R (R Z2408 u39 39) u43 43) 47),(R u47 (R (R Z2408 u39 39) u43 43) 47)⟩,⟨(R (R Z3262 u111 111) u119 119),Z6997,(R (R Z3262 u111 111) u119 119),(R (R Z3262 u111 111) u119 119)⟩⟩,⟨⟨Z699,(R (R Z4887 u8 8) u72 72),Z699,Z699⟩,⟨(R u91 Z1424 91),Z5580,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2654,Z6390,Z2654,Z2654⟩,⟨Z3384,(R (R Z7168 u71 71) u119 119),Z3384,Z3384⟩⟩,⟨⟨Z901,Z5134,Z901,Z901⟩,⟨(R u27 Z1572 27),(R Z5773 u36 36),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2821,(R Z6713 u71 71),Z2821,Z2821⟩,⟨Z3661,(R Z7451 u119 119),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4753 u8 8) u72 72),Z7837,(R u65 Z117 65)⟩,⟨(R u21 Z1103 21),(R Z5353 u36 36),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u74 Z2161 74),Z6018,(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨Z3074,(R Z6889 u71 71),Z3074,Z3074⟩⟩,⟨⟨(R u91 Z544 91),(R (R Z4832 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1252 u72 72),Z5476,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R (R Z2484 u108 108) u111 111),(R Z6160 u71 71),(R (R Z2484 u108 108) u111 111),(R (R Z2484 u108 108) u111 111)⟩,⟨Z3278,(R Z7056 u71 71),Z3278,Z3278⟩⟩,⟨⟨(R u74 Z715 74),(R (R Z4903 u8 8) u72 72),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R Z1498 u85 85),(R Z5663 u36 36),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2683,Z6480,Z2683,Z2683⟩,⟨Z3472,Z7314,Z3472,Z3472⟩⟩,⟨⟨Z930,Z5162,Z930,Z930⟩,⟨Z1628,Z5797,Z1628,Z1628⟩,⟨Z2877,(R Z6737 u71 71),Z2877,Z2877⟩,⟨Z3749,Z7511,Z3749,Z3749⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z4773 u8 8) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1135,(R Z5382 u43 43),Z1135,Z1135⟩,⟨(R u44 (R (R Z2248 u36 36) u43 43) 44),Z6054,(R u44 (R (R Z2248 u36 36) u43 43) 44),(R u44 (R (R Z2248 u36 36) u43 43) 44)⟩,⟨Z3166,(R Z6930 u119 119),Z3166,Z3166⟩⟩,⟨⟨(R u74 Z605 74),(R (R (R Z4849 u8 8) u36 36) u72 72),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u74 Z1345 74),Z5510,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨Z2573,(R Z6285 u119 119),Z2573,Z2573⟩,⟨Z3303,(R Z7081 u71 71),Z3303,Z3303⟩⟩,⟨⟨(R (R Z775 u71 71) u111 111),(R Z5078 u36 36),(R (R Z775 u71 71) u111 111),(R (R Z775 u71 71) u111 111)⟩,⟨Z1518,Z5707,Z1518,Z1518⟩,⟨(R u37 Z2703 37),(R Z6525 u119 119),(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3546,Z7358,Z3546,Z3546⟩⟩,⟨⟨(R u91 Z979 91),Z5187,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1654,(R Z5828 u43 43),Z1654,Z1654⟩,⟨(R u57 Z2915 57),Z6778,(R u57 Z2915 57),(R u57 Z2915 57)⟩,⟨Z3811,Z7561,Z3811,Z3811⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3858,Z7677,(R u65 Z31 65)⟩,⟨Z1028,(R Z5287 u43 43),Z1028,Z1028⟩,⟨(R (R (R u35 (R Z1789 u33 33) 35) u36 36) u43 43),Z5860,(R (R (R u35 (R Z1789 u33 33) 35) u36 36) u43 43),(R (R (R u35 (R Z1789 u33 33) 35) u36 36) u43 43)⟩,⟨(R u57 Z2947 57),Z6825,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z406,(R (R Z4798 u8 8) u72 72),Z406,Z406⟩,⟨(R (R (R Z1197 u71 71) u85 85) u119 119),Z5409,(R (R (R Z1197 u71 71) u85 85) u119 119),(R (R (R Z1197 u71 71) u85 85) u119 119)⟩,⟨(R (R Z2376 u102 102) u109 109),(R Z6107 u71 71),(R (R Z2376 u102 102) u109 109),(R (R Z2376 u102 102) u109 109)⟩,⟨Z3206,Z6976,Z3206,Z3206⟩⟩,⟨⟨Z674,(R (R Z4872 u8 8) u72 72),Z674,Z674⟩,⟨Z1394,(R Z5559 u43 43),Z1394,Z1394⟩,⟨(R u35 Z2600 35),Z6354,(R u35 Z2600 35),(R u35 Z2600 35)⟩,⟨Z3352,(R (R Z7126 u71 71) u119 119),Z3352,Z3352⟩⟩,⟨⟨(R Z828 u72 72),Z5101,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1550,(R Z5758 u36 36),Z1550,Z1550⟩,⟨Z2794,(R Z6694 u119 119),Z2794,Z2794⟩,⟨Z3632,Z7431,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3882,Z7731,(R u74 (R u65 Z69 65) 74)⟩,⟨(R u21 (R Z1063 u5 5) 21),(R Z5330 u36 36),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u121 Z2106 121),(R Z5958 u71 71),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2980 121),Z6871,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u74 Z501 74),(R (R Z4815 u8 8) u72 72),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1228,Z5445,Z1228,Z1228⟩,⟨(R u47 Z2439 47),(R Z6131 u71 71),(R u47 Z2439 47),(R u47 Z2439 47)⟩,⟨Z3266,Z7023,Z3266,Z3266⟩⟩,⟨⟨(R u74 Z703 74),(R (R Z4891 u8 8) u72 72),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u91 Z1428 91),Z5591,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2662,Z6397,Z2662,Z2662⟩,⟨Z3390,(R (R Z7172 u71 71) u119 119),Z3390,Z3390⟩⟩,⟨⟨Z910,(R Z5138 u36 36),Z910,Z910⟩,⟨(R u91 Z1586 91),(R Z5779 u36 36),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2830 u39 39),Z6719,(R Z2830 u39 39),(R Z2830 u39 39)⟩,⟨Z3668,(R Z7477 u119 119),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R (R Z4759 u8 8) u72 72),(R Z7842 u119 119),(R (R Z163 u8 8) u36 36)⟩,⟨Z1107,Z5370,Z1107,Z1107⟩,⟨(R (R (R Z2217 u99 99) u108 108) u111 111),(R Z6024 u119 119),(R (R (R Z2217 u99 99) u108 108) u111 111),(R (R (R Z2217 u99 99) u108 108) u111 111)⟩,⟨(R Z3102 u108 108),(R Z6897 u71 71),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u91 Z555 91),(R (R Z4836 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5481 u43 43),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u121 Z2523 121),(R Z6165 u71 71),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3282,(R Z7064 u71 71),Z3282,Z3282⟩⟩,⟨⟨Z726,(R Z5017 u36 36),Z726,Z726⟩,⟨Z1502,Z5674,Z1502,Z1502⟩,⟨Z2687,(R Z6486 u119 119),Z2687,Z2687⟩,⟨Z3496,Z7333,Z3496,Z3496⟩⟩,⟨⟨Z934,Z5172,Z934,Z934⟩,⟨Z1636,Z5809,Z1636,Z1636⟩,⟨(R Z2884 u40 40),(R Z6745 u71 71),(R Z2884 u40 40),(R Z2884 u40 40)⟩,⟨Z3754,Z7519,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R Z192 u72 72),(R (R Z4777 u8 8) u72 72),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1139,Z5387,Z1139,Z1139⟩,⟨Z2329,Z6062,Z2329,Z2329⟩,⟨Z3175,Z6935,Z3175,Z3175⟩⟩,⟨⟨Z619,(R (R Z4854 u8 8) u72 72),Z619,Z619⟩,⟨Z1355,Z5529,Z1355,Z1355⟩,⟨Z2579,Z6302,Z2579,Z2579⟩,⟨Z3309,(R Z7089 u71 71),Z3309,Z3309⟩⟩,⟨⟨Z783,Z5083,Z783,Z783⟩,⟨Z1524,(R Z5727 u43 43),Z1524,Z1524⟩,⟨(R u37 Z2712 37),Z6548,(R u37 Z2712 37),(R u37 Z2712 37)⟩,⟨Z3566,Z7385,Z3566,Z3566⟩⟩,⟨⟨Z989,Z5191,Z989,Z989⟩,⟨Z1658,Z5840,Z1658,Z1658⟩,⟨(R u121 Z2931 121),Z6783,(R u121 Z2931 121),(R u121 Z2931 121)⟩,⟨Z3817,Z7565,Z3817,Z3817⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3824,Z7640,(R u1 Z5 1)⟩,⟨Z1011,Z5231,Z1011,Z1011⟩,⟨(R (R Z1737 u33 33) u38 38),Z5846,(R (R Z1737 u33 33) u38 38),(R (R Z1737 u33 33) u38 38)⟩,⟨(R u121 Z2936 121),Z6794,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R (R Z4784 u8 8) u72 72),(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R Z1145 u85 85),(R Z5394 u43 43),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z2345,Z6088,Z2345,Z2345⟩,⟨Z3192,(R Z6944 u119 119),Z3192,Z3192⟩⟩,⟨⟨(R Z642 u5 5),(R (R (R (R Z4860 u8 8) u36 36) u43 43) u72 72),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u91 Z1381 91),Z5540,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2584,Z6310,Z2584,Z2584⟩,⟨Z3316,(R Z7107 u71 71),Z3316,Z3316⟩⟩,⟨⟨Z807,Z5088,Z807,Z807⟩,⟨Z1530,Z5737,Z1530,Z1530⟩,⟨Z2760,(R Z6561 u119 119),Z2760,Z2760⟩,⟨Z3591,Z7399,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3864,Z7694,(R u1 Z39 1)⟩,⟨Z1033,Z5308,Z1033,Z1033⟩,⟨(R (R Z1868 u99 99) u108 108),Z5865,(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨(R u57 Z2952 57),Z6833,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R (R Z4804 u8 8) u72 72),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1202,Z5415,Z1202,Z1202⟩,⟨(R u47 Z2385 47),(R Z6113 u71 71),(R u47 Z2385 47),(R u47 Z2385 47)⟩,⟨Z3211,Z6982,Z3211,Z3211⟩⟩,⟨⟨Z685,(R (R (R Z4880 u8 8) u43 43) u72 72),Z685,Z685⟩,⟨(R u27 Z1401 27),Z5571,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R (R Z2645 u99 99) u119 119),Z6359,(R (R Z2645 u99 99) u119 119),(R (R Z2645 u99 99) u119 119)⟩,⟨Z3372,(R (R Z7135 u71 71) u119 119),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z866 65),Z5111,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u27 Z1558 27),(R (R Z5765 u36 36) u43 43),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2805 u102 102),Z6700,(R Z2805 u102 102),(R Z2805 u102 102)⟩,⟨Z3641,Z7440,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3890,Z7758,(R u1 Z90 1)⟩,⟨(R u21 Z1096 21),Z5337,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u44 Z2128 44),Z5974,(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6880,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u74 Z508 74),(R (R Z4821 u8 8) u72 72),(R u74 Z508 74),(R u74 Z508 74)⟩,⟨Z1240,Z5462,Z1240,Z1240⟩,⟨(R u44 Z2448 44),(R Z6153 u71 71),(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3271,(R Z7032 u119 119),Z3271,Z3271⟩⟩,⟨⟨(R u74 Z708 74),(R (R Z4896 u8 8) u72 72),(R u74 Z708 74),(R u74 Z708 74)⟩,⟨Z1470,Z5607,Z1470,Z1470⟩,⟨(R Z2673 u36 36),Z6452,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3447,Z7301,Z3447,Z3447⟩⟩,⟨⟨Z920,(R Z5151 u36 36),Z920,Z920⟩,⟨(R u91 Z1597 91),(R Z5786 u36 36),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2863,Z6728,Z2863,Z2863⟩,⟨Z3726,(R Z7488 u119 119),Z3726,Z3726⟩⟩⟩,⟨⟨⟨Z175,(R (R Z4764 u8 8) u72 72),Z175,Z175⟩,⟨Z1112,(R Z5375 u36 36),Z1112,Z1112⟩,⟨(R u44 Z2236 44),(R Z6032 u71 71),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u57 Z3117 57),Z6918,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z570,(R (R Z4842 u8 8) u72 72),Z570,Z570⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5496,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2554,Z6248,Z2554,Z2554⟩,⟨Z3291,(R Z7070 u71 71),Z3291,Z3291⟩⟩,⟨⟨(R u47 Z739 47),(R Z5063 u36 36),(R u47 Z739 47),(R u47 Z739 47)⟩,⟨Z1508,(R Z5680 u43 43),Z1508,Z1508⟩,⟨Z2693,Z6512,Z2693,Z2693⟩,⟨Z3517,Z7343,Z3517,Z3517⟩⟩,⟨⟨(R u27 Z954 27),Z5178,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1646,Z5815,Z1646,Z1646⟩,⟨Z2900,Z6767,Z2900,Z2900⟩,⟨Z3776,Z7528,Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3829,Z7648,(R u1 Z15 1)⟩,⟨Z1018,(R Z5270 u36 36),Z1018,Z1018⟩,⟨(R (R Z1760 u97 97) u102 102),Z5850,(R (R Z1760 u97 97) u102 102),(R (R Z1760 u97 97) u102 102)⟩,⟨(R u121 Z2940 121),Z6802,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R (R Z4788 u8 8) u72 72),(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R u21 Z1151 21),Z5400,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R Z2353 u38 38),(R Z6094 u119 119),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3199,Z6953,Z3199,Z3199⟩⟩,⟨⟨(R Z665 u69 69),(R (R (R Z4864 u8 8) u36 36) u72 72),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1387 91),(R Z5545 u36 36),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2588,Z6334,Z2588,Z2588⟩,⟨Z3322,(R Z7115 u71 71),Z3322,Z3322⟩⟩,⟨⟨Z815,Z5093,Z815,Z815⟩,⟨Z1537,Z5748,Z1537,Z1537⟩,⟨(R Z2774 u38 38),Z6568,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3603,Z7407,Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3874,Z7720,(R u65 Z62 65)⟩,⟨Z1037,Z5320,Z1037,Z1037⟩,⟨(R u104 (R u103 Z2043 103) 104),Z5870,(R u104 (R u103 Z2043 103) 104),(R u104 (R u103 Z2043 103) 104)⟩,⟨(R u121 Z2973 121),Z6838,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u74 Z489 74),(R (R Z4808 u8 8) u72 72),(R u74 Z489 74),(R u74 Z489 74)⟩,⟨Z1210,(R Z5423 u43 43),Z1210,Z1210⟩,⟨(R u47 (R (R Z2404 u39 39) u43 43) 47),(R Z6122 u71 71),(R u47 (R (R Z2404 u39 39) u43 43) 47),(R u47 (R (R Z2404 u39 39) u43 43) 47)⟩,⟨(R (R Z3258 u111 111) u119 119),(R Z6990 u119 119),(R (R Z3258 u111 111) u119 119),(R (R Z3258 u111 111) u119 119)⟩⟩,⟨⟨(R Z692 u10 10),(R (R Z4884 u8 8) u72 72),(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u91 Z1421 91),Z5577,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2649,Z6385,Z2649,Z2649⟩,⟨Z3378,(R (R Z7161 u71 71) u119 119),Z3378,Z3378⟩⟩,⟨⟨Z890,Z5129,Z890,Z890⟩,⟨(R u27 Z1566 27),(R Z5770 u36 36),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2815,Z6706,Z2815,Z2815⟩,⟨Z3647,Z7447,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z103 1) 35),(R (R Z4750 u8 8) u72 72),(R Z7766 u119 119),(R u35 (R u1 Z103 1) 35)⟩,⟨(R u21 Z1100 21),Z5341,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u74 Z2150 74),Z6006,(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z6885 u71 71),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z512,(R (R Z4825 u8 8) u72 72),Z512,Z512⟩,⟨Z1249,(R Z5469 u36 36),Z1249,Z1249⟩,⟨(R u104 Z2476 104),(R Z6157 u71 71),(R u104 Z2476 104),(R u104 Z2476 104)⟩,⟨Z3275,(R Z7036 u119 119),Z3275,Z3275⟩⟩,⟨⟨Z712,(R (R Z4900 u8 8) u72 72),Z712,Z712⟩,⟨(R Z1494 u85 85),Z5660,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2680,Z6477,Z2680,Z2680⟩,⟨Z3458,Z7308,Z3458,Z3458⟩⟩,⟨⟨Z926,(R Z5155 u36 36),Z926,Z926⟩,⟨Z1621,(R Z5793 u43 43),Z1621,Z1621⟩,⟨Z2870,(R Z6733 u71 71),Z2870,Z2870⟩,⟨Z3745,Z7508,Z3745,Z3745⟩⟩⟩,⟨⟨⟨Z182,(R (R Z4768 u8 8) u72 72),Z182,Z182⟩,⟨Z1132,(R Z5379 u36 36),Z1132,Z1132⟩,⟨(R u44 (R (R Z2245 u36 36) u43 43) 44),Z6044,(R u44 (R (R Z2245 u36 36) u43 43) 44),(R u44 (R (R Z2245 u36 36) u43 43) 44)⟩,⟨(R u121 Z3144 121),Z6926,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z596,(R (R Z4846 u8 8) u72 72),Z596,Z596⟩,⟨Z1329,Z5506,Z1329,Z1329⟩,⟨Z2568,Z6270,Z2568,Z2568⟩,⟨Z3299,(R Z7078 u71 71),Z3299,Z3299⟩⟩,⟨⟨(R (R Z772 u71 71) u111 111),Z5073,(R (R Z772 u71 71) u111 111),(R (R Z772 u71 71) u111 111)⟩,⟨Z1513,Z5700,Z1513,Z1513⟩,⟨Z2697,Z6522,Z2697,Z2697⟩,⟨Z3524,(R Z7351 u119 119),Z3524,Z3524⟩⟩,⟨⟨(R u91 Z971 91),Z5183,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1650,(R Z5819 u43 43),Z1650,Z1650⟩,⟨(R u104 Z2904 104),Z6775,(R u104 Z2904 104),(R u104 Z2904 104)⟩,⟨Z3787,Z7554,Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3840,Z7674,(R u65 Z22 65)⟩,⟨Z1025,Z5281,Z1025,Z1025⟩,⟨(R (R (R (R u35 (R Z1786 u33 33) 35) u36 36) u39 39) u43 43),Z5855,(R (R (R (R u35 (R Z1786 u33 33) 35) u36 36) u39 39) u43 43),(R (R (R (R u35 (R Z1786 u33 33) 35) u36 36) u39 39) u43 43)⟩,⟨(R u121 Z2944 121),Z6818,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),(R (R Z4795 u8 8) u72 72),(R (R (R Z323 u5 5) u8 8) u39 39),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨Z1167,Z5404,Z1167,Z1167⟩,⟨Z2368,Z6100,Z2368,Z2368⟩,⟨Z3203,Z6958,Z3203,Z3203⟩⟩,⟨⟨(R (R Z670 u69 69) u109 109),(R (R Z4869 u8 8) u72 72),(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨(R u91 Z1391 91),(R Z5549 u36 36),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2592,(R Z6344 u119 119),Z2592,Z2592⟩,⟨Z3339,(R Z7122 u71 71),Z3339,Z3339⟩⟩,⟨⟨(R Z824 u72 72),Z5098,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1547,Z5752,Z1547,Z1547⟩,⟨(R Z2779 u38 38),(R Z6666 u119 119),(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3616,Z7424,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3879,(R Z7728 u119 119),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1041,Z5326,Z1041,Z1041⟩,⟨(R u57 Z2074 57),(R Z5946 u119 119),(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u121 Z2977 121),(R Z6846 u119 119),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u74 Z498 74),(R (R Z4812 u8 8) u72 72),(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R Z1224 u8 8),Z5432,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2435,(R Z6128 u71 71),Z2435,Z2435⟩,⟨(R (R Z3263 u111 111) u119 119),Z6998,(R (R Z3263 u111 111) u119 119),(R (R Z3263 u111 111) u119 119)⟩⟩,⟨⟨Z700,(R (R Z4888 u8 8) u72 72),Z700,Z700⟩,⟨(R u91 Z1425 91),Z5584,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2656,Z6392,Z2656,Z2656⟩,⟨Z3385,(R Z7169 u71 71),Z3385,Z3385⟩⟩,⟨⟨Z904,Z5135,Z904,Z904⟩,⟨(R u91 Z1580 91),(R Z5774 u36 36),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2824,Z6715,Z2824,Z2824⟩,⟨Z3663,Z7452,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R (R Z139 u71 71) u99 99),(R (R Z4754 u8 8) u72 72),(R Z7838 u119 119),(R (R Z139 u71 71) u99 99)⟩,⟨(R u21 Z1104 21),Z5354,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u74 Z2162 74),Z6020,(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R Z3099 u108 108),(R Z6890 u71 71),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u91 Z548 91),(R (R Z4833 u8 8) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1253 u72 72),Z5478,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u57 Z2490 57),(R (R Z6161 u71 71) u119 119),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3279,(R Z7057 u71 71),Z3279,Z3279⟩⟩,⟨⟨(R u74 Z716 74),Z4925,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R Z1499 u85 85),(R (R Z5664 u36 36) u43 43),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2684,Z6482,Z2684,Z2684⟩,⟨Z3489,Z7316,Z3489,Z3489⟩⟩,⟨⟨Z931,Z5163,Z931,Z931⟩,⟨Z1631,Z5805,Z1631,Z1631⟩,⟨(R Z2880 u40 40),(R Z6738 u71 71),(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3750,Z7512,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R (R Z4774 u8 8) u36 36) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1136,Z5383,Z1136,Z1136⟩,⟨(R u47 (R u37 Z2278 37) 47),Z6056,(R u47 (R u37 Z2278 37) 47),(R u47 (R u37 Z2278 37) 47)⟩,⟨Z3172,Z6931,Z3172,Z3172⟩⟩,⟨⟨Z608,(R (R (R Z4851 u8 8) u43 43) u72 72),Z608,Z608⟩,⟨(R u74 Z1347 74),Z5518,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2574,Z6294,Z2574,Z2574⟩,⟨Z3305,(R Z7083 u71 71),Z3305,Z3305⟩⟩,⟨⟨(R (R Z776 u71 71) u111 111),Z5079,(R (R Z776 u71 71) u111 111),(R (R Z776 u71 71) u111 111)⟩,⟨Z1520,(R (R Z5709 u36 36) u43 43),Z1520,Z1520⟩,⟨(R u37 Z2706 37),(R Z6526 u119 119),(R u37 Z2706 37),(R u37 Z2706 37)⟩,⟨Z3547,Z7359,Z3547,Z3547⟩⟩,⟨⟨(R u91 Z980 91),Z5188,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1655,(R Z5829 u43 43),Z1655,Z1655⟩,⟨(R u57 Z2916 57),Z6779,(R u57 Z2916 57),(R u57 Z2916 57)⟩,⟨Z3813,(R Z7562 u119 119),Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3859,Z7682,(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z1029,(R Z5288 u43 43),Z1029,Z1029⟩,⟨(R u104 Z1856 104),Z5861,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u57 Z2948 57),Z6826,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u1 Z417 1),(R (R Z4799 u8 8) u72 72),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R (R (R Z1198 u71 71) u85 85) u119 119),Z5410,(R (R (R Z1198 u71 71) u85 85) u119 119),(R (R (R Z1198 u71 71) u85 85) u119 119)⟩,⟨(R (R Z2377 u102 102) u109 109),(R Z6109 u71 71),(R (R Z2377 u102 102) u109 109),(R (R Z2377 u102 102) u109 109)⟩,⟨Z3207,Z6978,Z3207,Z3207⟩⟩,⟨⟨Z675,(R (R Z4874 u8 8) u72 72),Z675,Z675⟩,⟨(R u27 Z1395 27),(R Z5560 u43 43),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2616,Z6355,Z2616,Z2616⟩,⟨Z3353,(R Z7127 u71 71),Z3353,Z3353⟩⟩,⟨⟨(R Z829 u72 72),Z5103,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1551,(R Z5759 u36 36),Z1551,Z1551⟩,⟨(R (R Z2800 u102 102) u117 117),(R Z6696 u119 119),(R (R Z2800 u102 102) u117 117),(R (R Z2800 u102 102) u117 117)⟩,⟨Z3633,(R Z7432 u119 119),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3883,(R Z7732 u119 119),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z5331,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R (R Z2112 u97 97) u109 109),(R Z5959 u71 71),(R (R Z2112 u97 97) u109 109),(R (R Z2112 u97 97) u109 109)⟩,⟨(R u121 Z2981 121),(R Z6872 u119 119),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u74 Z503 74),(R (R (R Z4816 u8 8) u36 36) u72 72),(R u74 Z503 74),(R u74 Z503 74)⟩,⟨Z1229,Z5451,Z1229,Z1229⟩,⟨(R u47 (R u44 Z2441 44) 47),(R Z6132 u71 71),(R u47 (R u44 Z2441 44) 47),(R u47 (R u44 Z2441 44) 47)⟩,⟨Z3267,Z7024,Z3267,Z3267⟩⟩,⟨⟨(R u74 Z704 74),(R (R Z4892 u8 8) u72 72),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u91 Z1429 91),Z5596,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2665,Z6398,Z2665,Z2665⟩,⟨Z3401,Z7293,Z3401,Z3401⟩⟩,⟨⟨Z911,Z5147,Z911,Z911⟩,⟨(R u91 Z1590 91),(R Z5780 u36 36),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2831 u39 39),Z6720,(R Z2831 u39 39),(R Z2831 u39 39)⟩,⟨Z3670,Z7478,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R (R (R Z4760 u8 8) u43 43) u72 72),Z7850,(R (R Z164 u8 8) u36 36)⟩,⟨Z1108,Z5371,Z1108,Z1108⟩,⟨(R (R Z2219 u108 108) u111 111),Z6026,(R (R Z2219 u108 108) u111 111),(R (R Z2219 u108 108) u111 111)⟩,⟨(R Z3103 u108 108),(R Z6898 u71 71),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u91 Z557 91),(R (R Z4837 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5487 u43 43),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u121 Z2529 121),(R Z6166 u71 71),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3283,(R Z7065 u71 71),Z3283,Z3283⟩⟩,⟨⟨(R u47 Z728 47),(R Z5021 u43 43),(R u47 Z728 47),(R u47 Z728 47)⟩,⟨Z1504,Z5675,Z1504,Z1504⟩,⟨Z2688,(R Z6488 u119 119),Z2688,Z2688⟩,⟨Z3508,Z7337,Z3508,Z3508⟩⟩,⟨⟨Z935,Z5174,Z935,Z935⟩,⟨Z1640,Z5811,Z1640,Z1640⟩,⟨Z2896,(R (R Z6746 u71 71) u119 119),Z2896,Z2896⟩,⟨Z3755,(R Z7520 u119 119),Z3755,Z3755⟩⟩⟩,⟨⟨⟨(R Z193 u72 72),(R (R Z4780 u8 8) u72 72),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1140,Z5388,Z1140,Z1140⟩,⟨Z2336,Z6064,Z2336,Z2336⟩,⟨Z3178,Z6936,Z3178,Z3178⟩⟩,⟨⟨Z621,(R (R Z4855 u8 8) u72 72),Z621,Z621⟩,⟨(R u27 Z1377 27),Z5530,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2580,Z6305,Z2580,Z2580⟩,⟨Z3310,(R Z7091 u71 71),Z3310,Z3310⟩⟩,⟨⟨(R Z798 u8 8),Z5084,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1525,Z5732,Z1525,Z1525⟩,⟨(R u37 Z2714 37),Z6554,(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3568,(R Z7386 u119 119),Z3568,Z3568⟩⟩,⟨⟨Z1001,Z5192,Z1001,Z1001⟩,⟨Z1712,Z5841,Z1712,Z1712⟩,⟨(R u121 Z2932 121),Z6787,(R u121 Z2932 121),(R u121 Z2932 121)⟩,⟨Z3818,(R Z7566 u119 119),Z3818,Z3818⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3825,(R Z7641 u119 119),(R u1 Z6 1)⟩,⟨Z1013,Z5233,Z1013,Z1013⟩,⟨Z1752,Z5847,Z1752,Z1752⟩,⟨(R u121 Z2937 121),Z6795,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),(R (R Z4785 u8 8) u72 72),(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R Z1146 u85 85),Z5397,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z2348,Z6090,Z2348,Z2348⟩,⟨Z3193,Z6947,Z3193,Z3193⟩⟩,⟨⟨(R Z643 u5 5),(R (R (R Z4861 u8 8) u36 36) u72 72),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u91 Z1383 91),(R Z5542 u36 36),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2585,Z6312,Z2585,Z2585⟩,⟨Z3317,(R Z7108 u71 71),Z3317,Z3317⟩⟩,⟨⟨Z809,Z5089,Z809,Z809⟩,⟨Z1531,Z5741,Z1531,Z1531⟩,⟨Z2764,(R Z6562 u119 119),Z2764,Z2764⟩,⟨Z3596,Z7400,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3866,(R Z7695 u119 119),(R u1 Z41 1)⟩,⟨Z1034,Z5312,Z1034,Z1034⟩,⟨(R u37 Z1885 37),Z5866,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u57 Z2953 57),Z6835,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u65 Z443 65),(R (R (R Z4805 u8 8) u43 43) u72 72),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1205,Z5416,Z1205,Z1205⟩,⟨(R u47 Z2386 47),(R Z6114 u71 71),(R u47 Z2386 47),(R u47 Z2386 47)⟩,⟨(R u47 Z3219 47),Z6986,(R u47 Z3219 47),(R u47 Z3219 47)⟩⟩,⟨⟨Z686,(R (R (R Z4881 u8 8) u43 43) u72 72),Z686,Z686⟩,⟨(R u27 Z1402 27),Z5572,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R (R Z2646 u99 99) u119 119),Z6362,(R (R Z2646 u99 99) u119 119),(R (R Z2646 u99 99) u119 119)⟩,⟨Z3373,(R Z7136 u71 71),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z872 65),Z5112,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u27 Z1560 27),(R (R Z5766 u36 36) u43 43),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2808,(R Z6701 u119 119),Z2808,Z2808⟩,⟨Z3642,Z7441,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3891,Z7763,(R u1 Z91 1)⟩,⟨(R u21 Z1097 21),Z5338,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u44 Z2129 44),Z5982,(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z6881 u119 119),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u74 Z509 74),(R (R Z4822 u8 8) u72 72),(R u74 Z509 74),(R u74 Z509 74)⟩,⟨Z1242,(R (R Z5465 u36 36) u43 43),Z1242,Z1242⟩,⟨Z2451,(R Z6154 u71 71),Z2451,Z2451⟩,⟨Z3272,Z7033,Z3272,Z3272⟩⟩,⟨⟨(R u74 Z709 74),(R (R Z4897 u8 8) u72 72),(R u74 Z709 74),(R u74 Z709 74)⟩,⟨Z1476,(R Z5625 u43 43),Z1476,Z1476⟩,⟨Z2675,Z6454,Z2675,Z2675⟩,⟨Z3449,Z7303,Z3449,Z3449⟩⟩,⟨⟨Z921,(R Z5152 u36 36),Z921,Z921⟩,⟨(R u91 Z1598 91),(R Z5787 u36 36),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2864,(R Z6729 u119 119),Z2864,Z2864⟩,⟨Z3729,Z7501,Z3729,Z3729⟩⟩⟩,⟨⟨⟨Z176,(R (R Z4765 u8 8) u72 72),Z176,Z176⟩,⟨Z1113,(R Z5376 u36 36),Z1113,Z1113⟩,⟨(R u44 Z2239 44),Z6038,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u57 Z3118 57),Z6920,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u44 Z583 44),(R (R Z4843 u8 8) u72 72),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5498,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2557,Z6250,Z2557,Z2557⟩,⟨Z3293,(R Z7071 u71 71),Z3293,Z3293⟩⟩,⟨⟨Z751,(R Z5065 u43 43),Z751,Z751⟩,⟨Z1509,Z5691,Z1509,Z1509⟩,⟨Z2694,Z6518,Z2694,Z2694⟩,⟨Z3519,Z7347,Z3519,Z3519⟩⟩,⟨⟨(R u91 Z964 91),Z5180,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1647,Z5816,Z1647,Z1647⟩,⟨(R u104 Z2901 104),Z6768,(R u104 Z2901 104),(R u104 Z2901 104)⟩,⟨Z3780,(R Z7529 u119 119),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3830,Z7649,(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z1019,(R Z5272 u36 36),Z1019,Z1019⟩,⟨(R (R Z1761 u97 97) u102 102),Z5851,(R (R Z1761 u97 97) u102 102),(R (R Z1761 u97 97) u102 102)⟩,⟨(R u121 Z2941 121),Z6803,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z4789 u8 8) u36 36) u72 72),(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R u21 Z1152 21),Z5401,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R Z2354 u38 38),(R Z6095 u119 119),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3200,Z6955,Z3200,Z3200⟩⟩,⟨⟨(R (R Z666 u69 69) u109 109),(R (R (R Z4865 u8 8) u36 36) u72 72),(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨(R u91 Z1388 91),(R Z5546 u36 36),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2589,Z6336,Z2589,Z2589⟩,⟨Z3325,(R (R Z7116 u71 71) u119 119),Z3325,Z3325⟩⟩,⟨⟨Z816,Z5095,Z816,Z816⟩,⟨Z1538,Z5749,Z1538,Z1538⟩,⟨(R Z2776 u38 38),Z6658,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3613,Z7408,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3875,(R Z7721 u119 119),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1038,Z5321,Z1038,Z1038⟩,⟨(R u104 (R u103 Z2045 103) 104),Z5871,(R u104 (R u103 Z2045 103) 104),(R u104 (R u103 Z2045 103) 104)⟩,⟨(R u121 Z2974 121),Z6842,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u74 Z491 74),(R (R Z4809 u8 8) u72 72),(R u74 Z491 74),(R u74 Z491 74)⟩,⟨Z1212,Z5425,Z1212,Z1212⟩,⟨(R u47 (R Z2406 u39 39) 47),(R Z6123 u71 71),(R u47 (R Z2406 u39 39) 47),(R u47 (R Z2406 u39 39) 47)⟩,⟨(R Z3259 u119 119),Z6991,(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨(R Z694 u10 10),(R (R Z4885 u8 8) u72 72),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u91 Z1422 91),Z5578,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2651,Z6386,Z2651,Z2651⟩,⟨Z3380,(R Z7162 u71 71),Z3380,Z3380⟩⟩,⟨⟨Z896,Z5131,Z896,Z896⟩,⟨(R u27 Z1570 27),(R Z5771 u36 36),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2817,(R Z6709 u119 119),Z2817,Z2817⟩,⟨Z3649,Z7449,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z104 1) 35),(R (R Z4751 u8 8) u72 72),Z7767,(R u35 (R u1 Z104 1) 35)⟩,⟨(R u21 Z1101 21),Z5350,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u74 Z2152 74),Z6014,(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨Z3052,(R Z6886 u71 71),Z3052,Z3052⟩⟩,⟨⟨(R u27 Z518 27),(R (R Z4826 u8 8) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1250 u72 72),(R Z5470 u36 36),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2477,(R Z6158 u71 71),Z2477,Z2477⟩,⟨Z3276,(R Z7053 u71 71),Z3276,Z3276⟩⟩,⟨⟨Z713,(R (R Z4901 u8 8) u72 72),Z713,Z713⟩,⟨(R Z1495 u85 85),Z5661,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2681,Z6478,Z2681,Z2681⟩,⟨Z3469,Z7309,Z3469,Z3469⟩⟩,⟨⟨Z927,(R Z5156 u36 36),Z927,Z927⟩,⟨Z1622,(R Z5795 u43 43),Z1622,Z1622⟩,⟨Z2872,(R Z6734 u71 71),Z2872,Z2872⟩,⟨Z3746,Z7509,Z3746,Z3746⟩⟩⟩,⟨⟨⟨Z183,(R (R Z4769 u8 8) u72 72),Z183,Z183⟩,⟨Z1133,(R Z5380 u36 36),Z1133,Z1133⟩,⟨(R u44 (R Z2246 u43 43) 44),Z6046,(R u44 (R Z2246 u43 43) 44),(R u44 (R Z2246 u43 43) 44)⟩,⟨(R (R Z3155 u109 109) u117 117),Z6928,(R (R Z3155 u109 109) u117 117),(R (R Z3155 u109 109) u117 117)⟩⟩,⟨⟨(R u74 Z602 74),(R (R Z4847 u8 8) u72 72),(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R Z1330 u10 10),Z5508,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2570,Z6272,Z2570,Z2570⟩,⟨Z3300,(R Z7079 u71 71),Z3300,Z3300⟩⟩,⟨⟨(R Z773 u111 111),Z5074,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1514,Z5703,Z1514,Z1514⟩,⟨Z2698,Z6523,Z2698,Z2698⟩,⟨Z3525,Z7352,Z3525,Z3525⟩⟩,⟨⟨(R u91 Z973 91),Z5184,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1652,(R Z5820 u43 43),Z1652,Z1652⟩,⟨(R u104 Z2905 104),Z6776,(R u104 Z2905 104),(R u104 Z2905 104)⟩,⟨Z3799,(R Z7555 u119 119),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3841,Z7675,(R u65 Z25 65)⟩,⟨Z1026,Z5282,Z1026,Z1026⟩,⟨(R (R (R (R u35 (R Z1787 u33 33) 35) u36 36) u39 39) u43 43),Z5856,(R (R (R (R u35 (R Z1787 u33 33) 35) u36 36) u39 39) u43 43),(R (R (R (R u35 (R Z1787 u33 33) 35) u36 36) u39 39) u43 43)⟩,⟨(R u121 Z2945 121),Z6819,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),(R (R Z4796 u8 8) u72 72),(R (R (R Z324 u5 5) u8 8) u39 39),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨(R (R Z1195 u71 71) u85 85),Z5405,(R (R Z1195 u71 71) u85 85),(R (R Z1195 u71 71) u85 85)⟩,⟨Z2371,(R Z6105 u71 71),Z2371,Z2371⟩,⟨Z3204,Z6971,Z3204,Z3204⟩⟩,⟨⟨Z671,(R (R Z4870 u8 8) u72 72),Z671,Z671⟩,⟨(R u91 Z1392 91),Z5555,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2593,Z6346,Z2593,Z2593⟩,⟨Z3341,(R Z7124 u71 71),Z3341,Z3341⟩⟩,⟨⟨(R Z825 u72 72),Z5099,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1548,(R Z5754 u36 36),Z1548,Z1548⟩,⟨Z2790,Z6690,Z2790,Z2790⟩,⟨Z3619,Z7428,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3880,Z7729,(R u65 Z67 65)⟩,⟨(R u21 Z1044 21),Z5327,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R (R Z2086 u33 33) u43 43),Z5954,(R (R Z2086 u33 33) u43 43),(R (R Z2086 u33 33) u43 43)⟩,⟨(R u121 Z2978 121),Z6847,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u74 Z499 74),(R (R Z4813 u8 8) u72 72),(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R Z1225 u8 8),Z5441,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u47 (R u44 Z2436 44) 47),(R Z6129 u71 71),(R u47 (R u44 Z2436 44) 47),(R u47 (R u44 Z2436 44) 47)⟩,⟨Z3264,(R Z6999 u119 119),Z3264,Z3264⟩⟩,⟨⟨Z701,(R (R Z4889 u8 8) u72 72),Z701,Z701⟩,⟨(R u91 Z1426 91),Z5586,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2658,(R Z6393 u119 119),Z2658,Z2658⟩,⟨Z3386,(R (R Z7170 u71 71) u119 119),Z3386,Z3386⟩⟩,⟨⟨Z906,Z5136,Z906,Z906⟩,⟨(R u91 Z1584 91),(R Z5775 u36 36),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2827 u39 39),Z6716,(R Z2827 u39 39),(R Z2827 u39 39)⟩,⟨Z3665,Z7475,Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4757 u8 8) u72 72),Z7839,Z141⟩,⟨(R u21 Z1105 21),Z5361,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u74 Z2163 74),(R Z6021 u119 119),(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨Z3100,(R Z6891 u71 71),Z3100,Z3100⟩⟩,⟨⟨(R u91 Z550 91),(R (R Z4834 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1254,Z5479,Z1254,Z1254⟩,⟨(R u57 Z2499 57),(R (R Z6162 u71 71) u119 119),(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3280,(R Z7058 u71 71),Z3280,Z3280⟩⟩,⟨⟨Z717,Z4945,Z717,Z717⟩,⟨Z1500,(R Z5667 u36 36),Z1500,Z1500⟩,⟨Z2685,Z6484,Z2685,Z2685⟩,⟨Z3491,Z7317,Z3491,Z3491⟩⟩,⟨⟨Z932,(R Z5165 u43 43),Z932,Z932⟩,⟨Z1634,Z5807,Z1634,Z1634⟩,⟨Z2881,(R Z6742 u71 71),Z2881,Z2881⟩,⟨Z3752,Z7516,Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R Z4775 u8 8) u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1137,Z5385,Z1137,Z1137⟩,⟨(R u37 Z2285 37),Z6058,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3173,Z6932,Z3173,Z3173⟩⟩,⟨⟨(R Z616 u108 108),(R (R Z4852 u8 8) u72 72),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u74 Z1350 74),Z5519,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2577,Z6295,Z2577,Z2577⟩,⟨Z3306,(R Z7084 u71 71),Z3306,Z3306⟩⟩,⟨⟨Z777,Z5081,Z777,Z777⟩,⟨Z1521,(R Z5713 u36 36),Z1521,Z1521⟩,⟨(R u37 Z2708 37),Z6532,(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3550,(R Z7360 u119 119),Z3550,Z3550⟩⟩,⟨⟨(R u91 Z982 91),Z5189,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1656,(R Z5837 u43 43),Z1656,Z1656⟩,⟨(R u57 Z2929 57),Z6781,(R u57 Z2929 57),(R u57 Z2929 57)⟩,⟨Z3814,Z7563,Z3814,Z3814⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3860,(R Z7683 u119 119),Z35⟩,⟨Z1030,(R Z5291 u43 43),Z1030,Z1030⟩,⟨(R u104 Z1857 104),Z5862,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u57 Z2949 57),(R Z6827 u119 119),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z429 u10 10),(R (R Z4800 u8 8) u72 72),(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R (R Z1199 u71 71) u119 119),Z5411,(R (R Z1199 u71 71) u119 119),(R (R Z1199 u71 71) u119 119)⟩,⟨(R (R Z2379 u102 102) u109 109),(R Z6110 u71 71),(R (R Z2379 u102 102) u109 109),(R (R Z2379 u102 102) u109 109)⟩,⟨Z3208,Z6979,Z3208,Z3208⟩⟩,⟨⟨Z679,(R (R Z4875 u8 8) u72 72),Z679,Z679⟩,⟨(R u27 Z1396 27),Z5568,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R (R Z2641 u99 99) u119 119),Z6356,(R (R Z2641 u99 99) u119 119),(R (R Z2641 u99 99) u119 119)⟩,⟨Z3355,(R Z7131 u71 71),Z3355,Z3355⟩⟩,⟨⟨Z830,Z5104,Z830,Z830⟩,⟨Z1552,(R (R Z5761 u36 36) u43 43),Z1552,Z1552⟩,⟨(R (R Z2802 u102 102) u117 117),Z6697,(R (R Z2802 u102 102) u117 117),(R (R Z2802 u102 102) u117 117)⟩,⟨Z3635,Z7433,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3884,Z7755,(R u65 Z71 65)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z5333,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨Z2117,(R Z5960 u71 71),Z2117,Z2117⟩,⟨(R u121 Z2982 121),Z6873,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u74 Z504 74),(R (R (R Z4818 u8 8) u43 43) u72 72),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1231,Z5452,Z1231,Z1231⟩,⟨(R u47 (R u44 Z2442 44) 47),(R Z6145 u71 71),(R u47 (R u44 Z2442 44) 47),(R u47 (R u44 Z2442 44) 47)⟩,⟨Z3268,(R Z7025 u119 119),Z3268,Z3268⟩⟩,⟨⟨Z705,(R (R Z4893 u8 8) u72 72),Z705,Z705⟩,⟨(R u91 Z1430 91),Z5601,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2668 u36 36),Z6399,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3441,Z7295,Z3441,Z3441⟩⟩,⟨⟨Z913,(R Z5148 u36 36),Z913,Z913⟩,⟨(R u91 Z1591 91),(R Z5783 u36 36),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2859,Z6721,Z2859,Z2859⟩,⟨Z3697,Z7483,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z4761 u8 8) u72 72),(R Z7851 u119 119),(R Z165 u36 36)⟩,⟨Z1109,Z5372,Z1109,Z1109⟩,⟨(R (R Z2220 u99 99) u108 108),(R Z6029 u71 71),(R (R Z2220 u99 99) u108 108),(R (R Z2220 u99 99) u108 108)⟩,⟨Z3105,(R (R Z6899 u71 71) u119 119),Z3105,Z3105⟩⟩,⟨⟨(R u91 Z558 91),(R (R Z4838 u8 8) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5491,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R (R Z2537 u97 97) u117 117),Z6234,(R (R Z2537 u97 97) u117 117),(R (R Z2537 u97 97) u117 117)⟩,⟨Z3284,(R (R Z7066 u71 71) u119 119),Z3284,Z3284⟩⟩,⟨⟨(R u47 Z731 47),(R Z5029 u43 43),(R u47 Z731 47),(R u47 Z731 47)⟩,⟨Z1505,Z5676,Z1505,Z1505⟩,⟨Z2690,Z6494,Z2690,Z2690⟩,⟨Z3510,Z7339,Z3510,Z3510⟩⟩,⟨⟨Z936,Z5175,Z936,Z936⟩,⟨Z1641,Z5812,Z1641,Z1641⟩,⟨(R u104 Z2897 104),(R Z6747 u71 71),(R u104 Z2897 104),(R u104 Z2897 104)⟩,⟨Z3756,Z7521,Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z247,(R (R Z4781 u8 8) u72 72),Z247,Z247⟩,⟨Z1141,Z5389,Z1141,Z1141⟩,⟨Z2339,Z6078,Z2339,Z2339⟩,⟨Z3180,Z6940,Z3180,Z3180⟩⟩,⟨⟨Z622,(R (R Z4856 u8 8) u72 72),Z622,Z622⟩,⟨(R u91 Z1378 91),(R Z5532 u36 36),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2581,Z6306,Z2581,Z2581⟩,⟨Z3311,(R Z7092 u71 71),Z3311,Z3311⟩⟩,⟨⟨(R Z799 u8 8),Z5085,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1526,Z5734,Z1526,Z1526⟩,⟨(R u37 (R u21 Z2716 21) 37),Z6556,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨Z3572,Z7392,Z3572,Z3572⟩⟩,⟨⟨Z1002,Z5199,Z1002,Z1002⟩,⟨(R (R (R Z1733 u33 33) u36 36) u38 38),Z5843,(R (R (R Z1733 u33 33) u36 36) u38 38),(R (R (R Z1733 u33 33) u36 36) u38 38)⟩,⟨(R u121 Z2933 121),Z6789,(R u121 Z2933 121),(R u121 Z2933 121)⟩,⟨Z3820,Z7633,Z3820,Z3820⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3826,Z7642,(R u1 Z9 1)⟩,⟨Z1014,Z5234,Z1014,Z1014⟩,⟨Z1754,Z5848,Z1754,Z1754⟩,⟨(R u121 Z2938 121),Z6796,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z4786 u8 8) u72 72),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1147,Z5398,Z1147,Z1147⟩,⟨(R Z2350 u38 38),Z6092,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3194,Z6948,Z3194,Z3194⟩⟩,⟨⟨(R Z644 u5 5),(R (R (R Z4862 u8 8) u36 36) u72 72),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u91 Z1384 91),(R (R Z5543 u36 36) u43 43),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2586,Z6326,Z2586,Z2586⟩,⟨Z3319,(R Z7112 u71 71),Z3319,Z3319⟩⟩,⟨⟨Z810,Z5090,Z810,Z810⟩,⟨Z1533,Z5746,Z1533,Z1533⟩,⟨Z2768,(R Z6564 u119 119),Z2768,Z2768⟩,⟨Z3598,Z7401,Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3868,Z7696,(R u1 Z42 1)⟩,⟨Z1035,(R Z5317 u36 36),Z1035,Z1035⟩,⟨(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u39 39),Z5868,(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u39 39),(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u39 39)⟩,⟨(R u57 Z2954 57),Z6836,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u74 Z486 74),(R (R Z4806 u8 8) u72 72),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1206,Z5417,Z1206,Z1206⟩,⟨(R u47 Z2392 47),(R Z6115 u71 71),(R u47 Z2392 47),(R u47 Z2392 47)⟩,⟨Z3233,Z6988,Z3233,Z3233⟩⟩,⟨⟨Z687,(R (R (R Z4882 u8 8) u43 43) u72 72),Z687,Z687⟩,⟨(R u27 Z1403 27),Z5574,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2647,Z6364,Z2647,Z2647⟩,⟨Z3375,(R Z7159 u71 71),Z3375,Z3375⟩⟩,⟨⟨(R Z878 u85 85),Z5113,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u27 Z1564 27),(R (R Z5767 u36 36) u43 43),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2811,(R Z6702 u119 119),Z2811,Z2811⟩,⟨Z3644,(R Z7442 u119 119),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z92 1) 35),(R (R (R Z4741 u8 8) u36 36) u72 72),(R Z7764 u119 119),(R u35 (R u1 Z92 1) 35)⟩,⟨(R u21 Z1098 21),Z5339,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u44 Z2131 44),Z5986,(R u44 Z2131 44),(R u44 Z2131 44)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6882,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u74 Z510 74),(R (R Z4823 u8 8) u72 72),(R u74 Z510 74),(R u74 Z510 74)⟩,⟨Z1245,(R Z5467 u36 36),Z1245,Z1245⟩,⟨(R u44 Z2454 44),(R Z6155 u71 71),(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3273,(R Z7034 u119 119),Z3273,Z3273⟩⟩,⟨⟨(R u74 Z710 74),(R (R Z4898 u8 8) u72 72),(R u74 Z710 74),(R u74 Z710 74)⟩,⟨Z1477,Z5636,Z1477,Z1477⟩,⟨Z2677,Z6456,Z2677,Z2677⟩,⟨Z3451,Z7304,Z3451,Z3451⟩⟩,⟨⟨Z922,(R Z5153 u36 36),Z922,Z922⟩,⟨Z1606,(R Z5789 u43 43),Z1606,Z1606⟩,⟨Z2866,Z6730,Z2866,Z2866⟩,⟨Z3742,Z7502,Z3742,Z3742⟩⟩⟩,⟨⟨⟨Z177,(R (R Z4766 u8 8) u72 72),Z177,Z177⟩,⟨Z1114,(R Z5377 u36 36),Z1114,Z1114⟩,⟨(R u44 Z2242 44),Z6040,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z3132 121),Z6921,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u74 Z592 74),(R (R Z4844 u8 8) u72 72),(R u74 Z592 74),(R u74 Z592 74)⟩,⟨Z1307,Z5499,Z1307,Z1307⟩,⟨Z2560,Z6252,Z2560,Z2560⟩,⟨Z3294,(R Z7072 u71 71),Z3294,Z3294⟩⟩,⟨⟨Z753,Z5067,Z753,Z753⟩,⟨Z1510,Z5693,Z1510,Z1510⟩,⟨Z2695,Z6520,Z2695,Z2695⟩,⟨Z3521,Z7349,Z3521,Z3521⟩⟩,⟨⟨(R u91 Z967 91),Z5181,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1648,(R Z5817 u43 43),Z1648,Z1648⟩,⟨(R u104 Z2902 104),Z6769,(R u104 Z2902 104),(R u104 Z2902 104)⟩,⟨Z3784,Z7530,Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3837,(R Z7650 u119 119),(R u65 Z19 65)⟩,⟨Z1021,(R Z5276 u36 36),Z1021,Z1021⟩,⟨(R Z1762 u97 97),Z5853,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u121 Z2942 121),(R Z6804 u119 119),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),(R (R Z4793 u8 8) u72 72),(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z1158,Z5402,Z1158,Z1158⟩,⟨(R Z2355 u38 38),(R Z6096 u119 119),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3201,Z6956,Z3201,Z3201⟩⟩,⟨⟨(R (R Z668 u69 69) u109 109),(R (R (R Z4866 u8 8) u36 36) u72 72),(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨(R u91 Z1389 91),(R Z5547 u36 36),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2590,(R Z6341 u119 119),Z2590,Z2590⟩,⟨Z3326,(R Z7117 u71 71),Z3326,Z3326⟩⟩,⟨⟨Z819,Z5096,Z819,Z819⟩,⟨Z1539,Z5750,Z1539,Z1539⟩,⟨(R Z2777 u38 38),Z6660,(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3614,(R Z7409 u119 119),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3876,Z7722,(R u65 Z64 65)⟩,⟨Z1039,Z5322,Z1039,Z1039⟩,⟨(R u104 Z2054 104),Z5872,(R u104 Z2054 104),(R u104 Z2054 104)⟩,⟨(R u121 Z2975 121),Z6844,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u74 Z496 74),(R (R Z4810 u8 8) u72 72),(R u74 Z496 74),(R u74 Z496 74)⟩,⟨Z1214,Z5426,Z1214,Z1214⟩,⟨(R u47 (R (R Z2407 u39 39) u43 43) 47),(R Z6125 u71 71),(R u47 (R (R Z2407 u39 39) u43 43) 47),(R u47 (R (R Z2407 u39 39) u43 43) 47)⟩,⟨(R Z3260 u111 111),Z6995,(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R u74 Z698 74),(R (R Z4886 u8 8) u72 72),(R u74 Z698 74),(R u74 Z698 74)⟩,⟨(R u91 Z1423 91),Z5579,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2652,Z6387,Z2652,Z2652⟩,⟨Z3382,(R Z7167 u71 71),Z3382,Z3382⟩⟩,⟨⟨Z898,Z5132,Z898,Z898⟩,⟨(R u27 Z1571 27),(R Z5772 u36 36),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2819,(R Z6710 u119 119),Z2819,Z2819⟩,⟨Z3651,Z7450,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4752 u8 8) u72 72),(R Z7768 u119 119),(R u65 Z116 65)⟩,⟨(R u21 Z1102 21),Z5352,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z2160,Z6016,Z2160,Z2160⟩,⟨(R u44 Z3069 44),(R Z6887 u71 71),(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨(R u27 Z524 27),(R (R Z4827 u8 8) u72 72),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R Z1251 u72 72),Z5474,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u104 Z2481 104),(R Z6159 u71 71),(R u104 Z2481 104),(R u104 Z2481 104)⟩,⟨Z3277,(R Z7054 u71 71),Z3277,Z3277⟩⟩,⟨⟨(R u74 Z714 74),(R (R Z4902 u8 8) u72 72),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1496,Z5662,Z1496,Z1496⟩,⟨Z2682,Z6479,Z2682,Z2682⟩,⟨Z3470,Z7310,Z3470,Z3470⟩⟩,⟨⟨Z929,Z5159,Z929,Z929⟩,⟨Z1626,Z5796,Z1626,Z1626⟩,⟨Z2874,(R Z6736 u71 71),Z2874,Z2874⟩,⟨Z3747,(R Z7510 u119 119),Z3747,Z3747⟩⟩⟩,⟨⟨⟨Z187,(R (R Z4770 u8 8) u72 72),Z187,Z187⟩,⟨Z1134,(R Z5381 u36 36),Z1134,Z1134⟩,⟨(R u44 (R (R Z2247 u36 36) u43 43) 44),Z6048,(R u44 (R (R Z2247 u36 36) u43 43) 44),(R u44 (R (R Z2247 u36 36) u43 43) 44)⟩,⟨Z3158,Z6929,Z3158,Z3158⟩⟩,⟨⟨(R u74 Z603 74),(R (R Z4848 u8 8) u72 72),(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R Z1331 u10 10),Z5509,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨Z2571,Z6280,Z2571,Z2571⟩,⟨Z3302,(R (R Z7080 u71 71) u119 119),Z3302,Z3302⟩⟩,⟨⟨(R (R Z774 u71 71) u111 111),Z5076,(R (R Z774 u71 71) u111 111),(R (R Z774 u71 71) u111 111)⟩,⟨Z1515,Z5705,Z1515,Z1515⟩,⟨Z2699,Z6524,Z2699,Z2699⟩,⟨Z3545,Z7356,Z3545,Z3545⟩⟩,⟨⟨(R u91 Z977 91),Z5185,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1653,(R Z5822 u43 43),Z1653,Z1653⟩,⟨(R Z2907 u119 119),(R Z6777 u119 119),(R Z2907 u119 119),(R Z2907 u119 119)⟩,⟨Z3810,Z7556,Z3810,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3854,(R Z7676 u119 119),(R u65 Z26 65)⟩,⟨Z1027,Z5283,Z1027,Z1027⟩,⟨(R (R (R u35 (R Z1788 u33 33) 35) u36 36) u39 39),Z5857,(R (R (R u35 (R Z1788 u33 33) 35) u36 36) u39 39),(R (R (R u35 (R Z1788 u33 33) 35) u36 36) u39 39)⟩,⟨Z2946,Z6823,Z2946,Z2946⟩⟩,⟨⟨(R (R Z326 u5 5) u39 39),(R (R Z4797 u8 8) u72 72),(R (R Z326 u5 5) u39 39),(R (R Z326 u5 5) u39 39)⟩,⟨(R (R Z1196 u85 85) u119 119),Z5408,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨Z2374,(R Z6106 u71 71),Z2374,Z2374⟩,⟨Z3205,Z6972,Z3205,Z3205⟩⟩,⟨⟨Z673,(R (R Z4871 u8 8) u72 72),Z673,Z673⟩,⟨(R u91 Z1393 91),Z5556,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2594,Z6353,Z2594,Z2594⟩,⟨Z3351,(R Z7125 u71 71),Z3351,Z3351⟩⟩,⟨⟨(R Z827 u72 72),Z5100,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1549,(R Z5757 u36 36),Z1549,Z1549⟩,⟨Z2792,(R Z6693 u119 119),Z2792,Z2792⟩,⟨Z3620,Z7430,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3881,(R Z7730 u119 119),(R u65 Z68 65)⟩,⟨(R u21 Z1046 21),Z5329,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R u121 Z2093 121),(R Z5957 u71 71),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2979 121),Z6870,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u74 Z500 74),(R (R Z4814 u8 8) u72 72),(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R Z1227 u8 8),Z5443,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u47 Z2438 47),(R Z6130 u71 71),(R u47 Z2438 47),(R u47 Z2438 47)⟩,⟨Z3265,Z7000,Z3265,Z3265⟩⟩,⟨⟨(R u74 Z702 74),(R (R Z4890 u8 8) u72 72),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u91 Z1427 91),Z5587,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2660,(R Z6394 u119 119),Z2660,Z2660⟩,⟨Z3388,(R Z7171 u71 71),Z3388,Z3388⟩⟩,⟨⟨Z908,Z5137,Z908,Z908⟩,⟨(R u91 Z1585 91),(R Z5776 u36 36),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2829 u39 39),Z6717,(R Z2829 u39 39),(R Z2829 u39 39)⟩,⟨Z3666,Z7476,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R (R Z4758 u8 8) u36 36) u72 72),(R Z7840 u119 119),(R Z162 u8 8)⟩,⟨Z1106,Z5366,Z1106,Z1106⟩,⟨(R Z2164 u108 108),(R Z6022 u119 119),(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R Z3101 u108 108),(R Z6895 u71 71),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u91 Z554 91),(R (R Z4835 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5480,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u121 Z2516 121),(R (R Z6164 u71 71) u119 119),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3281,(R Z7062 u71 71),Z3281,Z3281⟩⟩,⟨⟨Z724,(R (R Z5013 u36 36) u43 43),Z724,Z724⟩,⟨Z1501,(R Z5670 u36 36),Z1501,Z1501⟩,⟨Z2686,(R Z6485 u119 119),Z2686,Z2686⟩,⟨Z3495,Z7332,Z3495,Z3495⟩⟩,⟨⟨Z933,(R Z5171 u43 43),Z933,Z933⟩,⟨Z1635,Z5808,Z1635,Z1635⟩,⟨(R Z2882 u40 40),(R Z6744 u71 71),(R Z2882 u40 40),(R Z2882 u40 40)⟩,⟨Z3753,Z7518,Z3753,Z3753⟩⟩⟩,⟨⟨⟨Z191,(R (R (R Z4776 u8 8) u43 43) u72 72),Z191,Z191⟩,⟨Z1138,Z5386,Z1138,Z1138⟩,⟨(R u47 (R u37 Z2291 37) 47),Z6060,(R u47 (R u37 Z2291 37) 47),(R u47 (R u37 Z2291 37) 47)⟩,⟨Z3174,Z6934,Z3174,Z3174⟩⟩,⟨⟨Z618,(R (R Z4853 u8 8) u72 72),Z618,Z618⟩,⟨(R u74 Z1353 74),Z5521,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2578,Z6296,Z2578,Z2578⟩,⟨Z3308,(R Z7085 u71 71),Z3308,Z3308⟩⟩,⟨⟨Z778,Z5082,Z778,Z778⟩,⟨Z1522,(R Z5716 u36 36),Z1522,Z1522⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6546,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨Z3564,Z7384,Z3564,Z3564⟩⟩,⟨⟨Z985,Z5190,Z985,Z985⟩,⟨Z1657,Z5839,Z1657,Z1657⟩,⟨(R u121 Z2930 121),Z6782,(R u121 Z2930 121),(R u121 Z2930 121)⟩,⟨Z3816,(R Z7564 u119 119),Z3816,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3861,Z7691,(R u1 Z36 1)⟩,⟨Z1031,Z5294,Z1031,Z1031⟩,⟨Z1860,Z5863,Z1860,Z1860⟩,⟨(R u57 Z2950 57),Z6828,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R (R Z4801 u8 8) u72 72),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R (R (R Z1200 u71 71) u85 85) u119 119),Z5412,(R (R (R Z1200 u71 71) u85 85) u119 119),(R (R (R Z1200 u71 71) u85 85) u119 119)⟩,⟨(R (R Z2380 u102 102) u109 109),(R Z6111 u71 71),(R (R Z2380 u102 102) u109 109),(R (R Z2380 u102 102) u109 109)⟩,⟨Z3209,(R Z6980 u119 119),Z3209,Z3209⟩⟩,⟨⟨Z680,(R (R (R Z4876 u8 8) u43 43) u72 72),Z680,Z680⟩,⟨(R u27 Z1398 27),Z5569,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2642 u119 119),Z6357,(R Z2642 u119 119),(R Z2642 u119 119)⟩,⟨Z3357,(R Z7133 u71 71),Z3357,Z3357⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z5105 u36 36),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1553,(R (R Z5763 u36 36) u43 43),Z1553,Z1553⟩,⟨(R (R Z2803 u102 102) u117 117),Z6698,(R (R Z2803 u102 102) u117 117),(R (R Z2803 u102 102) u117 117)⟩,⟨Z3637,Z7434,Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z88,Z3886,Z7756,Z88⟩,⟨(R u21 (R Z1067 u5 5) 21),Z5334,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u44 Z2118 44),Z5966,(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6878,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u74 Z506 74),(R (R Z4819 u8 8) u72 72),(R u74 Z506 74),(R u74 Z506 74)⟩,⟨Z1236,(R Z5454 u36 36),Z1236,Z1236⟩,⟨(R u47 Z2445 47),(R Z6146 u71 71),(R u47 Z2445 47),(R u47 Z2445 47)⟩,⟨Z3269,Z7026,Z3269,Z3269⟩⟩,⟨⟨Z706,(R (R Z4894 u8 8) u72 72),Z706,Z706⟩,⟨Z1447,Z5605,Z1447,Z1447⟩,⟨(R Z2670 u36 36),Z6400,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3443,Z7296,Z3443,Z3443⟩⟩,⟨⟨Z914,(R (R Z5149 u36 36) u43 43),Z914,Z914⟩,⟨(R u91 Z1592 91),(R Z5784 u36 36),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2860,Z6725,Z2860,Z2860⟩,⟨Z3699,(R Z7484 u119 119),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R (R Z4762 u8 8) u72 72),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨Z1110,(R Z5373 u36 36),Z1110,Z1110⟩,⟨(R (R (R Z2221 u99 99) u108 108) u111 111),(R Z6030 u71 71),(R (R (R Z2221 u99 99) u108 108) u111 111),(R (R (R Z2221 u99 99) u108 108) u111 111)⟩,⟨(R u57 Z3106 57),(R Z6900 u71 71),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z560,(R (R (R Z4839 u8 8) u36 36) u72 72),Z560,Z560⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5492,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2541,Z6236,Z2541,Z2541⟩,⟨Z3285,(R Z7067 u71 71),Z3285,Z3285⟩⟩,⟨⟨(R u47 Z733 47),(R Z5033 u43 43),(R u47 Z733 47),(R u47 Z733 47)⟩,⟨Z1506,Z5677,Z1506,Z1506⟩,⟨Z2691,Z6496,Z2691,Z2691⟩,⟨Z3512,(R Z7341 u119 119),Z3512,Z3512⟩⟩,⟨⟨(R u27 Z941 27),Z5176,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1642,Z5813,Z1642,Z1642⟩,⟨Z2898,Z6764,Z2898,Z2898⟩,⟨Z3757,Z7525,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R (R Z4782 u8 8) u72 72),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R Z1143 u85 85),(R Z5390 u43 43),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z2341,Z6080,Z2341,Z2341⟩,⟨Z3181,Z6942,Z3181,Z3181⟩⟩,⟨⟨(R Z639 u5 5),(R (R Z4857 u8 8) u72 72),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u91 Z1379 91),Z5536,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2582,Z6307,Z2582,Z2582⟩,⟨Z3314,(R (R Z7093 u71 71) u119 119),Z3314,Z3314⟩⟩,⟨⟨(R Z801 u8 8),Z5086,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1527,Z5735,Z1527,Z1527⟩,⟨Z2753,Z6558,Z2753,Z2753⟩,⟨Z3579,(R Z7393 u119 119),Z3579,Z3579⟩⟩,⟨⟨Z1005,(R Z5214 u43 43),Z1005,Z1005⟩,⟨(R (R (R Z1734 u33 33) u36 36) u38 38),Z5844,(R (R (R Z1734 u33 33) u36 36) u38 38),(R (R (R Z1734 u33 33) u36 36) u38 38)⟩,⟨(R u121 Z2934 121),Z6790,(R u121 Z2934 121),(R u121 Z2934 121)⟩,⟨Z3821,Z7637,Z3821,Z3821⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34964 ok34964)
