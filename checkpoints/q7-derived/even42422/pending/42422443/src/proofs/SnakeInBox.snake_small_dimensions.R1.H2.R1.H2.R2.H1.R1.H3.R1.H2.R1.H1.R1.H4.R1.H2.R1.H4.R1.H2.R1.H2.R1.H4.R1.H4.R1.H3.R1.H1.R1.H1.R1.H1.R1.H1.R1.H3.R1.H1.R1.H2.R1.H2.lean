import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s25572 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178845) (lf 57349) (lf 57349)) (node (lf 31339370061833) (lf 94568469331996) (lf 31339370061833) (lf 31339370061833)) (node (lf 40136939708425) (lf 8707800029585975410702) (lf 40136939708425) (lf 40136939708425)) (lf 17114718443)) (node (node (lf 7379454317793297612932) (lf 13087522846) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 35737416622121) (lf 6862963500321660567580) (lf 35737416622121) (lf 35737416622121)) (node (lf 134705007206597) (lf 96767761055776) (lf 134705007206597) (lf 134705007206597)) (lf 8523849851)) (node (node (lf 10671546515) (lf 864777999202385950) (lf 10671546515) (lf 10671546515)) (node (lf 16778756283) (lf 8191237149027105013768) (lf 16778756283) (lf 16778756283)) (node (lf 69825364451415) (lf 1818718) (lf 69825364451415) (lf 69825364451415)) (lf 70926889590881)) (node (node (lf 990895282853224596) (lf 1116999922454822970) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 12819226783) (lf 8117450174931155845132) (lf 12819226783) (lf 12819226783)) (node (lf 130307497681093) (lf 140750776959046) (lf 130307497681093) (lf 130307497681093)) (lf 3326241))) (node (node (node (lf 1138823) (lf 3359079) (lf 1138823) (lf 1138823)) (node (lf 1342130966965370924) (lf 98967589650476) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 745551) (lf 96766955749396) (lf 745551) (lf 745551)) (lf 1941713)) (node (node (lf 1216014782356905990) (lf 14228676692) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 11363716799950966136852) (lf 9298023798844391161900) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 122060220809414) (lf 114359947362336) (lf 122060220809414) (lf 122060220809414)) (lf 70926889492573)) (node (node (lf 101715631349897) (lf 878307491728326696) (lf 101715631349897) (lf 101715631349897)) (node (lf 35738221912093) (lf 129751499767816) (lf 35738221912093) (lf 35738221912093)) (node (lf 1008928926708973726) (lf 107763951239216) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 17249050817)) (node (node (lf 122608365609119) (lf 963880284506996808) (lf 122608365609119) (lf 122608365609119)) (node (lf 141300197744801) (lf 122055186694156) (lf 141300197744801) (lf 141300197744801)) (node (lf 1892581) (lf 8191345275000580702288) (lf 1892581) (lf 1892581)) (lf 3391797))) (node (node (node (lf 9463472261) (lf 3309935) (lf 9463472261) (lf 9463472261)) (node (lf 130304007577741) (lf 123157382692916) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449731143) (lf 7305757411287486660628) (lf 7449731143) (lf 7449731143)) (lf 2056419)) (node (node (lf 29139004497941) (lf 711652313336627224) (lf 29139004497941) (lf 29139004497941)) (node (lf 1564839) (lf 76974940848136) (lf 1564839) (lf 1564839)) (node (lf 14832853203) (lf 1441840) (lf 14832853203) (lf 14832853203)) (lf 141304224522429)) (node (node (lf 2214830101) (lf 1008913530458210348) (lf 2214830101) (lf 2214830101)) (node (lf 106115557138605) (lf 81373255860236) (lf 106115557138605) (lf 106115557138605)) (node (lf 12987084341976450695200) (lf 8191246184813662093372) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3326217)) (node (node (lf 53330676293657) (lf 1117010368419266646) (lf 53330676293657) (lf 53330676293657)) (node (lf 565315) (lf 7674566188674247294990) (lf 565315) (lf 565315)) (node (lf 8255299691) (lf 130857722298476) (lf 8255299691) (lf 8255299691)) (lf 3522881))) (node (node (node (lf 13355786375) (lf 3187075) (lf 13355786375) (lf 13355786375)) (node (lf 7449468943) (lf 138551887888456) (lf 7449468943) (lf 7449468943)) (node (lf 14430150867) (lf 8707800032884510294036) (lf 14430150867) (lf 14430150867)) (lf 16712114405)) (node (node (lf 117110136348821) (lf 878296495806578716) (lf 117110136348821) (lf 117110136348821)) (node (lf 12416622761) (lf 108860778528776) (lf 12416622761) (lf 12416622761)) (node (lf 123709890977949) (lf 129755526299716) (lf 123709890977949) (lf 123709890977949)) (lf 141304358985951)) (node (node (lf 33537050976269) (lf 1144021519413788718) (lf 33537050976269) (lf 33537050976269)) (node (lf 4362592315) (lf 1146892) (lf 4362592315) (lf 4362592315)) (node (lf 1153045214430625952) (lf 9445669822222513602628) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3375385)) (node (node (lf 1008911880453079196) (lf 1144040762276560998) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1026930679425286276) (lf 8707655914397899292686) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 16980484331) (lf 3342667)))) (node (node (node (node (lf 155655) (lf 3293533) (lf 155655) (lf 155655)) (node (lf 10920724719606218145800) (lf 109961632350236) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 114912455614661) (lf 122055320911886) (lf 114912455614661) (lf 114912455614661)) (lf 17114718383)) (node (node (lf 1171595) (lf 11678081070) (lf 1171595) (lf 1171595)) (node (lf 1369129474381430828) (lf 6862999529118679597084) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1098999269653364932) (lf 8781496943784004911136) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 8523833403)) (node (node (lf 14429642887) (lf 1008893187278503966) (lf 14429642887) (lf 14429642887)) (node (lf 35738222026797) (lf 8117459179931387346952) (lf 35738222026797) (lf 35738222026797)) (node (lf 69825364353055) (lf 122060555403356) (lf 69825364353055) (lf 69825364353055)) (lf 14167680482238421270592)) (node (node (lf 1302559) (lf 954870336271843392) (lf 1302559) (lf 1302559)) (node (lf 35738356260913) (lf 8117459182130410602508) (lf 35738356260913) (lf 35738356260913)) (node (lf 1099008066820260036) (lf 9445723866517553774662) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3522857))) (node (node (node (lf 1335435) (lf 3506535) (lf 1335435) (lf 1335435)) (node (lf 4094042157) (lf 117659287601196) (lf 4094042157) (lf 4094042157)) (node (lf 876635) (lf 114359142055956) (lf 876635) (lf 876635)) (lf 2105553)) (node (node (lf 96217938911367) (lf 15033983072) (lf 96217938911367) (lf 96217938911367)) (node (lf 134702859460757) (lf 7084387492795500675124) (lf 134702859460757) (lf 134702859460757)) (node (lf 999917328870719638) (lf 8781587015776552484896) (lf 999917328870719638) (lf 999917328870719638)) (lf 68726792364093)) (node (node (lf 828746454143238280) (lf 1008913530189774888) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 68723570810925) (lf 8781713103371979554824) (lf 68723570810925) (lf 68723570810925)) (node (lf 1843297) (lf 114361021104176) (lf 1843297) (lf 1843297)) (lf 3162371)) (node (node (lf 999887088878010510) (lf 1117002671837872200) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 141300197728417) (lf 8191345237617185357836) (lf 141300197728417) (lf 141300197728417)) (node (lf 1892521) (lf 8781650092559614853200) (lf 1892521) (lf 1892521)) (lf 3359031))) (node (node (node (lf 13221601413) (lf 3391859) (lf 13221601413) (lf 13221601413)) (node (lf 129754184654988) (lf 138550948364346) (lf 129754184654988) (lf 129754184654988)) (node (lf 7449731087) (lf 8117450179329202356244) (lf 7449731087) (lf 7449731087)) (lf 2007157)) (node (node (lf 83417800140907063963435012) (lf 878300893584719896) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1515577) (lf 78074452492296) (lf 1515577) (lf 1515577)) (node (lf 1126021967399051474) (lf 130853695766576) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 139104127525053)) (node (node (lf 1946329101) (lf 1135014320024813612) (lf 1946329101) (lf 1946329101)) (node (lf 139101174472877) (lf 87970325725196) (lf 139101174472877) (lf 139101174472877)) (node (lf 123710025212065) (lf 114361826410556) (lf 123710025212065) (lf 123710025212065)) (lf 3260685)) (node (node (lf 10625756967207516225560) (lf 1035951072684589152) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 1614019) (lf 103363622961166) (lf 1614019) (lf 1614019)) (node (lf 16846266603) (lf 9445804952201567518828) (lf 16846266603) (lf 16846266603)) (lf 3227973))) (node (node (node (lf 13355901063) (lf 3539325) (lf 13355901063) (lf 13355901063)) (node (lf 105015240155279) (lf 136354475212896) (lf 105015240155279) (lf 105015240155279)) (node (lf 14430134419) (lf 129752305074196) (lf 14430134419) (lf 14430134419)) (lf 16980549845)) (node (node (lf 7822230218758660702340) (lf 878307490923020316) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12953526425) (lf 122054918258696) (lf 12953526425) (lf 12953526425)) (node (lf 139103322218653) (lf 1622086) (lf 139103322218653) (lf 139103322218653)) (lf 140203773386943)) (node (node (lf 88521223348365) (lf 954870335466537012) (lf 88521223348365) (lf 88521223348365)) (node (lf 4228341791) (lf 140746884644876) (lf 4228341791) (lf 4228341791)) (node (lf 15504007331) (lf 130855037943876) (lf 15504007331) (lf 15504007331)) (lf 3195163)) (node (node (lf 15167963299) (lf 1144052856904466556) (lf 15167963299) (lf 15167963299)) (node (lf 56630687899719) (lf 107761669537806) (lf 56630687899719) (lf 56630687899719)) (lf 16980484325) (lf 3260753)))) (node (node (node (node (lf 548883) (lf 3318163) (lf 548883) (lf 548883)) (node (lf 12416524425) (lf 138548935098396) (lf 12416524425) (lf 12416524425)) (node (lf 114912455614601) (lf 9445723835731228196878) (lf 114912455614601) (lf 114912455614601)) (lf 17248936173)) (node (node (lf 147337511141389) (lf 13087703092) (lf 147337511141389) (lf 147337511141389)) (node (lf 12953460911) (lf 9297996768450533867548) (lf 12953460911) (lf 12953460911)) (node (lf 9003002017000365523092) (lf 8781532972581023940640) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16980598971)) (node (node (lf 18143619751945) (lf 1116999920575774750) (lf 18143619751945) (lf 18143619751945)) (node (lf 33539064504349) (lf 9445624753240890982408) (lf 33539064504349) (lf 33539064504349)) (node (lf 123710025195679) (lf 129757271130206) (lf 123710025195679) (lf 123710025195679)) (lf 141304359002305)) (node (node (lf 6375612447) (lf 1026927930309902400) (lf 6375612447) (lf 6375612447)) (node (lf 70922862567473) (lf 9445624755439914237964) (lf 70922862567473) (lf 70922862567473)) (node (lf 1612349146651181094) (lf 8781713137456840015942) (lf 1612349146651181094) (lf 1612349146651181094)) (lf 3309867))) (node (node (node (lf 7158066364012550996100) (lf 3244397) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7315365933) (lf 139649520484396) (lf 7315365933) (lf 7315365933)) (node (lf 1925339) (lf 129752305074196) (lf 1925339) (lf 1925339)) (lf 1153052362329948336)) (node (node (lf 783713206178758790) (lf 15436636262) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 134152768102548) (lf 9298059838636526469184) (lf 134152768102548) (lf 134152768102548)) (node (lf 8255152219) (lf 129753110380576) (lf 8255152219) (lf 8255152219)) (lf 141304224768189)) (node (node (lf 6107389981) (lf 1135014319756378152) (lf 6107389981) (lf 6107389981)) (node (lf 95509714816837451367415836) (lf 7305550241306580729868) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 70925010329681) (lf 129754184122416) (lf 70925010329681) (lf 70925010329681)) (lf 3318163)) (node (node (lf 1318945) (lf 1008922877850550356) (lf 1318945) (lf 1318945)) (node (lf 141300197630113) (lf 5903624714399380570126) (lf 141300197630113) (lf 141300197630113)) (node (lf 2040009) (lf 9445804936808404729936) (lf 2040009) (lf 2040009)) (lf 3506487))) (node (node (node (lf 4764803079) (lf 3539315) (lf 4764803079) (lf 4764803079)) (node (lf 1433647) (lf 123158187999296) (lf 1433647) (lf 1433647)) (node (lf 1513262256791076936) (lf 108861583835156) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 8121131061)) (node (node (lf 99516339626131) (lf 954870333587488792) (lf 99516339626131) (lf 99516339626131)) (node (lf 8120639541) (lf 81372987424776) (lf 8120639541) (lf 8120639541)) (node (lf 53332555767837) (lf 120958896275516) (lf 53332555767837) (lf 53332555767837)) (lf 9335178535360133824700)) (node (node (lf 6241361933) (lf 878307492130979886) (lf 6241361933) (lf 6241361933)) (node (lf 139100905971869) (lf 7674566187574735667212) (lf 139100905971869) (lf 139100905971869)) (node (lf 141302345474257) (lf 130854501072956) (lf 141302345474257) (lf 141302345474257)) (lf 3211535)) (node (node (lf 123705863954585) (lf 1144037459983581280) (lf 123705863954585) (lf 123705863954585)) (node (lf 1613893) (lf 1163278) (lf 1613893) (lf 1613893)) (lf 1941613) (lf 3162439))) (node (node (node (lf 9740061028098481635332) (lf 3539327) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 855780697969049742) (lf 138553901154406) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 64327672045637) (lf 107762877497376) (lf 64327672045637) (lf 64327672045637)) (lf 9298276040562678857908)) (node (node (lf 2080579607) (lf 1008913529384468508) (lf 2080579607) (lf 2080579607)) (node (lf 16711622809) (lf 7231916385199915925512) (lf 16711622809) (lf 16711622809)) (node (lf 1135030266232520860) (lf 140750776959046) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 1153061708313116862)) (node (node (lf 121506840682637) (lf 1035935128759353396) (lf 121506840682637) (lf 121506840682637)) (node (lf 8523341855) (lf 96766418878476) (lf 8523341855) (lf 8523341855)) (node (lf 59930162520133) (lf 8191291226307494019142) (lf 59930162520133) (lf 59930162520133)) (lf 3326235)) (node (node (lf 6912598055) (lf 98966247473176) (lf 6912598055) (lf 6912598055)) (node (lf 98531217785703672605851654) (lf 8117459183229922230286) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1135037413930598572) (lf 3391829)))) (node (node (node (node (lf 1138821) (lf 3375461) (lf 1138821) (lf 1138821)) (node (lf 7181017123) (lf 123155906297886) (lf 7181017123) (lf 7181017123)) (node (lf 13490495625) (lf 7674566191972782178324) (lf 13490495625) (lf 13490495625)) (lf 1958065)) (node (node (lf 94567463469188) (lf 13087801408) (lf 94567463469188) (lf 94567463469188)) (node (lf 12953460905) (lf 9372080982320913285148) (lf 12953460905) (lf 12953460905)) (node (lf 1540282755446358038) (lf 8191246169420499304480) (lf 1540282755446358038) (lf 1540282755446358038)) (lf 9372081034554964132026)) (node (node (lf 88520954929289) (lf 878296496611885096) (lf 88520954929289) (lf 88520954929289)) (node (lf 68723570860061) (lf 8707800026287440527368) (lf 68723570860061) (lf 68723570860061)) (node (lf 122610245099679) (lf 140753327095916) (lf 122610245099679) (lf 122610245099679)) (lf 17249050873)) (node (node (lf 88521357582479) (lf 1135014321366990912) (lf 88521357582479) (lf 88521357582479)) (node (lf 96718788228421268288241712) (lf 8707800028486463782924) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 15504007367) (lf 122059750096976) (lf 15504007367) (lf 15504007367)) (lf 3244337))) (node (node (node (lf 4630585349) (lf 3162479) (lf 4630585349) (lf 4630585349)) (node (lf 59926672416781) (lf 125356003328046) (lf 59926672416781) (lf 59926672416781)) (node (lf 6376005711) (lf 8117360107336654782484) (lf 6376005711) (lf 6376005711)) (lf 1666398940121808978)) (node (node (lf 10134659219) (lf 16913031292) (lf 10134659219) (lf 10134659219)) (node (lf 1396149973103722518) (lf 9298276015816687157320) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 778331) (lf 8781713116566119088160) (lf 778331) (lf 778331)) (lf 141304224719085)) (node (node (lf 1270064576834289692) (lf 878304193461829676) (lf 1270064576834289692) (lf 1270064576834289692)) (node (lf 106115557187741) (lf 5903624713299868942348) (lf 106115557187741) (lf 106115557187741)) (node (lf 53332555735073) (lf 107764756545596) (lf 53332555735073) (lf 53332555735073)) (lf 3178761)) (node (node (lf 53330676293663) (lf 1135023667417153620) (lf 53330676293663) (lf 53330676293663)) (node (lf 9445602264933595480224) (lf 7674512145478718750734) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1925227) (lf 140752253354076) (lf 1925227) (lf 1925227)) (lf 3350935))) (node (node (node (lf 4764917767) (lf 3424633) (lf 4764917767) (lf 4764917767)) (node (lf 61026184060967) (lf 116561655005256) (lf 61026184060967) (lf 61026184060967)) (node (lf 15101206729) (lf 8781541973183208931348) (lf 15101206729) (lf 15101206729)) (lf 7852564565)) (node (node (lf 99516339658901) (lf 1116999920173121560) (lf 99516339658901) (lf 99516339658901)) (node (lf 3825541145) (lf 7674566185375712411656) (lf 3825541145) (lf 3825541145)) (node (lf 12839366271999406669852) (lf 114362363281476) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 14093889002893577404478)) (node (node (lf 51129505521685) (lf 1026927929101942830) (lf 51129505521685) (lf 51129505521685)) (node (lf 9298023808194401632412) (lf 103363488743436) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1153045214564942032) (lf 8781541999571487998020) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3326223)) (node (node (lf 123708011454621) (lf 1135032463510175844) (lf 123708011454621) (lf 123708011454621)) (node (lf 11953940565910645915652) (lf 140747018862606) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 1639370194860933164) (lf 3162443))) (node (node (node (lf 9740205152083657170948) (lf 13087473688) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 8781505959783715618958) (lf 6346382606463792283672) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12544308438262509879316) (lf 120957017227296) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 1693423836756607032)) (node (node (lf 10268893331) (lf 1144021518205829148) (lf 10268893331) (lf 10268893331)) (node (lf 8254890043) (lf 7305757404690416893960) (lf 8254890043) (lf 8254890043)) (node (lf 69825498701915) (lf 129756331606096) (lf 69825498701915) (lf 69825498701915)) (lf 70927023841345)) (node (node (lf 121508719730837) (lf 878307492936286266) (lf 121508719730837) (lf 121508719730837)) (node (lf 17114341567) (lf 103363488743436) (lf 17114341567) (lf 17114341567)) (node (lf 1603340847750594628) (lf 120959567364166) (lf 1603340847750594628) (lf 1603340847750594628)) (lf 3211553)) (node (node (lf 15503515811) (lf 123155503644696) (lf 15503515811) (lf 15503515811)) (node (lf 8486466154191170060422) (lf 9445624756539425865742) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 13503516619794991923246) (lf 3359063))))) (node (node (node (node (node (lf 155653) (lf 3195229) (lf 155653) (lf 155653)) (node (lf 1333096279248805926) (lf 98966515908636) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 44535120453641) (lf 8781587005880947834894) (lf 44535120453641) (lf 44535120453641)) (lf 16040943791)) (node (node (lf 900812294652502150) (lf 13087604776) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 35737416605737) (lf 7084324429206577840156) (lf 35737416605737) (lf 35737416605737)) (node (lf 121510330671253) (lf 8707655924293503942688) (lf 121510330671253) (lf 121510330671253)) (lf 8389615707)) (node (node (lf 14429642899) (lf 878307491057238046) (lf 14429642899) (lf 14429642899)) (node (lf 16778772667) (lf 8707745983091911983112) (lf 16778772667) (lf 16778772667)) (node (lf 52232909938719) (lf 1933420) (lf 52232909938719) (lf 52232909938719)) (lf 70926889590849)) (node (node (lf 990895282853224588) (lf 1135014320964337722) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 17114325167) (lf 8781532961585907662860) (lf 17114325167) (lf 17114325167)) (node (lf 15906676933) (lf 8191345269503022563398) (lf 15906676933) (lf 15906676933)) (lf 3375401))) (node (node (node (lf 1204359) (lf 3408231) (lf 1204359) (lf 1204359)) (node (lf 1342130966965354530) (lf 102266124582956) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 876623) (lf 103364025614356) (lf 876623) (lf 876623)) (lf 1941681)) (node (node (lf 1216014783430647814) (lf 14362435670) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 1387172460663054356) (lf 9371810775139363586092) (lf 1387172460663054356) (lf 1387172460663054356)) (node (lf 122060220809366) (lf 8117504229121800667168) (lf 122060220809366) (lf 122060220809366)) (lf 70926889492541)) (node (node (lf 6789122479188201341064) (lf 900827139132686376) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 68723839311917) (lf 130851011411976) (lf 68723839311917) (lf 68723839311917)) (node (lf 1144037465621479582) (lf 8707746005082144538672) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 141304224555201)) (node (node (lf 122606218043535) (lf 1008916280780783688) (lf 122606218043535) (lf 122606218043535)) (node (lf 106115557171377) (lf 129751768203276) (lf 106115557171377) (lf 106115557171377)) (node (lf 15504023721) (lf 8781641085360360095824) (lf 15504023721) (lf 15504023721)) (lf 3424565))) (node (node (node (lf 10000343173) (lf 3342703) (lf 10000343173) (lf 10000343173)) (node (lf 130304812884109) (lf 136351522422836) (lf 130304812884109) (lf 130304812884109)) (node (lf 5302181903) (lf 103364025614356) (lf 5302181903) (lf 5302181903)) (lf 2056403)) (node (node (lf 46731190542357) (lf 878294296514854936) (lf 46731190542357) (lf 46731190542357)) (node (lf 1564823) (lf 8117197971152999383048) (lf 1564823) (lf 1564823)) (node (lf 16846135515) (lf 120958090969136) (lf 16846135515) (lf 16846135515)) (lf 139104664527069)) (node (node (lf 2214830093) (lf 1026927928967725100) (lf 2214830093) (lf 2214830093)) (node (lf 106115557138589) (lf 8117234002149041668108) (lf 106115557138589) (lf 106115557138589)) (node (lf 12987084341976450596896) (lf 8707755018878469062716) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3178765)) (node (node (lf 10625612834976808796184) (lf 1135024766928781398) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 581699) (lf 87970459942926) (lf 581699) (lf 581699)) (node (lf 909419) (lf 140753327095916) (lf 909419) (lf 909419)) (lf 3547567))) (node (node (node (lf 10134610055) (lf 3219847) (lf 10134610055) (lf 10134610055)) (node (lf 61026049777679) (lf 139651399532616) (lf 61026049777679) (lf 61026049777679)) (node (lf 14698586323) (lf 9445669795834234535956) (lf 14698586323) (lf 14698586323)) (lf 16712114389)) (node (node (lf 6641530511650192507012) (lf 878297595318222876) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12416622745) (lf 114358336749576) (lf 12416622745) (lf 12416622745)) (node (lf 121510733455517) (lf 130855037943876) (lf 121510733455517) (lf 121510733455517)) (lf 141304358887647)) (node (node (lf 51129237020685) (lf 878304193998700596) (lf 51129237020685) (lf 51129237020685)) (node (lf 4362592303) (lf 120955675049996) (lf 4362592303) (lf 4362592303)) (node (lf 6913040483) (lf 120959433146436) (lf 6913040483) (lf 6913040483)) (lf 3408153)) (node (node (lf 1008911880453079192) (lf 1135043458626453624) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 8412670170696942895236) (lf 7305757407988951777294) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15906726061) (lf 3178833)))) (node (node (node (node (lf 286727) (lf 3342685) (lf 286727) (lf 286727)) (node (lf 1333096279248805896) (lf 116558702215196) (lf 1333096279248805896) (lf 1333096279248805896)) (node (lf 13490512069) (lf 129751902421006) (lf 13490512069) (lf 13490512069)) (lf 140203773452463)) (node (node (lf 1155085) (lf 11677491246) (lf 1155085) (lf 1155085)) (node (lf 1369129474381414440) (lf 7084360458003596869660) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 990909030104334484) (lf 7305793446681575456800) (lf 990909030104334484) (lf 990909030104334484)) (lf 17114833147)) (node (node (lf 7895918115861830975622) (lf 1008913529518686238) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 35738222026781) (lf 8191246156226359771144) (lf 35738222026781) (lf 35738222026781)) (node (lf 105785658228184424664186958) (lf 129757136912476) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 141304359002361)) (node (node (lf 2214846487) (lf 963877535526600768) (lf 2214846487) (lf 2214846487)) (node (lf 70922862583857) (lf 8191246158425383026700) (lf 70922862583857) (lf 70922862583857)) (node (lf 1892455) (lf 8707863110767084290118) (lf 1892455) (lf 1892455)) (lf 3162411))) (node (node (node (lf 1597579) (lf 3539303) (lf 1597579) (lf 1597579)) (node (lf 3288702989) (lf 123156845821996) (lf 3288702989) (lf 3288702989)) (node (lf 1486246157188972610) (lf 1212436) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 2105521)) (node (node (lf 86871016292486) (lf 15301959780) (lf 86871016292486) (lf 86871016292486)) (node (lf 103366442524820) (lf 9297996781644673400884) (lf 103366442524820) (lf 103366442524820)) (node (lf 1794139) (lf 9445669802431304302624) (lf 1794139) (lf 1794139)) (lf 114852675792889672658288700)) (node (node (lf 828750302635278472) (lf 1026927928699289640) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 68723570810909) (lf 9445804897225986129928) (lf 68723570810909) (lf 68723570810909)) (node (lf 53332690051153) (lf 8707800048277673082928) (lf 53332690051153) (lf 53332690051153)) (lf 3195139)) (node (node (lf 999903581619609750) (lf 1135017070347386952) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 106115288670369) (lf 8781650055176219508748) (lf 106115288670369) (lf 106115288670369)) (node (lf 2040037) (lf 9445732879214366670928) (lf 2040037) (lf 2040037)) (lf 3408183))) (node (node (node (lf 13221666949) (lf 3424627) (lf 13221666949) (lf 13221666949)) (node (lf 1062952877965025420) (lf 109964048269376) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1712209) (lf 8707745989688981749780) (lf 1712209) (lf 1712209)) (lf 8389599349)) (node (node (lf 83418980732527781374738436) (lf 864774700667502616) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4362543157) (lf 8707502788712033533960) (lf 4362543157) (lf 4362543157)) (node (lf 1810525) (lf 107764756545596) (lf 1810525) (lf 1810525)) (lf 9445872513900345131196)) (node (node (lf 4093878293) (lf 1144021519279570988) (lf 4093878293) (lf 4093878293)) (node (lf 139101174472861) (lf 6493974566855176880140) (lf 139101174472861) (lf 139101174472861)) (node (lf 141302345490641) (lf 120958896275516) (lf 141302345490641) (lf 141302345490641)) (lf 3293453)) (node (node (lf 10625756967207516209176) (lf 1117015862219309152) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 1630403) (lf 107761669537806) (lf 1630403) (lf 1630403)) (lf 16040943843) (lf 3260741))) (node (node (node (lf 13356032135) (lf 3359103) (lf 13356032135) (lf 13356032135)) (node (lf 131403519221903) (lf 138553498501216) (lf 131403519221903) (lf 131403519221903)) (node (lf 14698569875) (lf 130851816718356) (lf 14698569875) (lf 14698569875)) (lf 16980549813)) (node (node (lf 7822230220957683957892) (lf 900805696709787676) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16711688377) (lf 129751499767816) (lf 16711688377) (lf 16711688377)) (node (lf 139103053717661) (lf 122059079008326) (lf 139103053717661) (lf 139103053717661)) (lf 1153061709118554334)) (node (node (lf 103914654638229) (lf 963877534721294388) (lf 103914654638229) (lf 103914654638229)) (node (lf 8523341883) (lf 7231916387398939181068) (lf 8523341883) (lf 8523341883)) (node (lf 15772442787) (lf 140750642741316) (lf 15772442787) (lf 15772442787)) (lf 3244315)) (node (node (lf 1368103) (lf 85772107743256) (lf 1368103) (lf 1368103)) (node (lf 56630687948871) (lf 8707745986390446866446) (lf 56630687948871) (lf 56630687948871)) (lf 15906676909) (lf 3293521)))) (node (node (node (node (lf 548899) (lf 3375457) (lf 548899) (lf 548899)) (node (lf 828759099802173576) (lf 139648446742556) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 13490512009) (lf 87970862596116) (lf 13490512009) (lf 13490512009)) (lf 16040960177)) (node (node (lf 1206988891270258692) (lf 12483387450) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 106114751766697) (lf 7896071240443822080028) (lf 106114751766697) (lf 106114751766697)) (node (lf 1098999269653250196) (lf 7674737335355692335136) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 17114816747)) (node (node (lf 31338296188937) (lf 1134993976845107230) (lf 31338296188937) (lf 31338296188937)) (node (lf 68723570860085) (lf 114358336749576) (lf 68723570860085) (lf 68723570860085)) (node (lf 140202833862871) (lf 130856782774366) (lf 140202833862871) (lf 140202833862871)) (lf 141304358969537)) (node (node (lf 52229017165839) (lf 1035935129564659776) (lf 52229017165839) (lf 52229017165839)) (node (lf 70922862567457) (lf 114358605185036) (lf 70922862567457) (lf 70922862567457)) (node (lf 1612345298024710182) (lf 9445795924111591833670) (lf 1612345298024710182) (lf 1612345298024710182)) (lf 3326251))) (node (node (node (lf 1089541) (lf 3260781) (lf 1089541) (lf 1089541)) (node (lf 7315234829) (lf 98967723868206) (lf 7315234829) (lf 7315234829)) (node (lf 1794187) (lf 130851816718356) (lf 1794187) (lf 1794187)) (lf 958563)) (node (node (lf 1204243) (lf 16644137080) (lf 1204243) (lf 1204243)) (node (lf 134153036538004) (lf 9298122889031309770816) (lf 134153036538004) (lf 134153036538004)) (node (lf 761947) (lf 130852622024736) (lf 761947) (lf 761947)) (lf 139105067180253)) (node (node (lf 6107389983) (lf 1144021519011135528) (lf 6107389983) (lf 6107389983)) (node (lf 95509714830349899516968988) (lf 7674485122781442850828) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 53332689952801) (lf 130853695766576) (lf 53332689952801) (lf 53332689952801)) (lf 3326211)) (node (node (lf 35736342749213) (lf 1026937276360065108) (lf 35736342749213) (lf 35736342749213)) (node (lf 7121298999747529801888) (lf 81373390077966) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 2039977) (lf 122060555403356) (lf 2039977) (lf 2039977)) (lf 3178813))) (node (node (node (lf 1543626759) (lf 3252619) (lf 1543626759) (lf 1543626759)) (node (lf 3288719375) (lf 136352327729216) (lf 3288719375) (lf 3288719375)) (node (lf 184723389923400) (lf 8117459186528457113620) (lf 184723389923400) (lf 184723389923400)) (lf 8389566565)) (node (node (lf 117108525670547) (lf 1008889888743620632) (lf 117108525670547) (lf 117108525670547)) (node (lf 4362543145) (lf 8191020976244990836744) (lf 4362543145) (lf 4362543145)) (node (lf 68725987057693) (lf 129754989428796) (lf 68725987057693) (lf 68725987057693)) (lf 9445872510601273245884)) (node (node (lf 6241624093) (lf 900827139535339566) (lf 6241624093) (lf 6241624093)) (node (lf 139100905906333) (lf 87970325725196) (lf 139100905906333) (lf 139100905906333)) (node (lf 123709890896033) (lf 140750105870396) (lf 123709890896033) (lf 123709890896033)) (lf 3244303)) (node (node (lf 123708011454623) (lf 1144037463741677664) (lf 123708011454623) (lf 123708011454623)) (node (lf 55531042054213) (lf 120955809267726) (lf 55531042054213) (lf 55531042054213)) (lf 68726792478821) (lf 3211591))) (node (node (node (lf 9740205143286557491204) (lf 3211649) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1071961176731410598) (lf 138555109113976) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 51132995510293) (lf 108862389141536) (lf 51132995510293) (lf 51132995510293)) (lf 2039929)) (node (node (lf 5838675991) (lf 1026927927893983260) (lf 5838675991) (lf 5838675991)) (node (lf 1531963) (lf 96766150443016) (lf 1531963) (lf 1531963)) (node (lf 1135028616763703452) (lf 1704016) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 2105473)) (node (node (lf 121508719763613) (lf 1116999922052169780) (lf 121508719763613) (lf 121508719763613)) (node (lf 12953575611) (lf 8117360102938608271372) (lf 12953575611) (lf 12953575611)) (node (lf 64328745918533) (lf 8707800060372300988486) (lf 64328745918533) (lf 64328745918533)) (lf 3359007)) (node (node (lf 11745435815) (lf 102264782405656) (lf 11745435815) (lf 11745435815)) (node (lf 1035945575462789314) (lf 8191246159524894654478) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 1957999) (lf 3473749)))) (node (node (node (node (lf 1204357) (lf 3391845) (lf 1204357) (lf 1204357)) (node (lf 7181131821) (lf 94569274638376) (lf 7181131821) (lf 7181131821)) (node (lf 14027399305) (lf 87970862596116) (lf 14027399305) (lf 14027399305)) (lf 17248936145)) (node (node (lf 94568470126730) (lf 13422911560) (lf 94568470126730) (lf 94568470126730)) (node (lf 1482805) (lf 6862999537914772619308) (lf 1482805) (lf 1482805)) (node (lf 1540282755446259734) (lf 8707755003485306273824) (lf 1540282755446259734) (lf 1540282755446259734)) (lf 2072701)) (node (node (lf 88520954912905) (lf 878297596123529256) (lf 88520954912905) (lf 88520954912905)) (node (lf 35738221977645) (lf 9445669789237164769288) (lf 35738221977645) (lf 35738221977645)) (node (lf 140202699612319) (lf 140753461313646) (lf 140202699612319) (lf 140202699612319)) (lf 141304224751841)) (node (node (lf 122606352326807) (lf 1144019867797536832) (lf 122606352326807) (lf 122606352326807)) (node (lf 96718788228421268288241696) (lf 8781587004781436207116) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040911047) (lf 129756331606096) (lf 16040911047) (lf 16040911047)) (lf 3309873))) (node (node (node (lf 1409392645) (lf 3211631) (lf 1409392645) (lf 1409392645)) (node (lf 59927477723149) (lf 136351119769646) (lf 59927477723149) (lf 59927477723149)) (node (lf 7449747535) (lf 8707655917696434176020) (lf 7449747535) (lf 7449747535)) (lf 2056437)) (node (node (lf 14161191059) (lf 17046790270) (lf 14161191059) (lf 14161191059)) (node (lf 1564857) (lf 76974940848136) (lf 1564857) (lf 1564857)) (node (lf 745555) (lf 107763951239216) (lf 745555) (lf 745555)) (lf 141304224719069)) (node (node (lf 1270064576834273298) (lf 878307491996762156) (lf 1270064576834273298) (lf 1270064576834273298)) (node (lf 139100906021045) (lf 6936642381429482881036) (lf 139100906021045) (lf 139100906021045)) (node (lf 70925010313249) (lf 7674737350748855124028) (lf 70925010313249) (lf 70925010313249)) (lf 3211529)) (node (node (lf 35736342732825) (lf 1144030866671910996) (lf 35736342732825) (lf 35736342732825)) (node (lf 9445602264933327044768) (lf 81373390077966) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 7449976939) (lf 129757271130206) (lf 7449976939) (lf 7449976939)) (lf 3375425))) (node (node (node (lf 9597689991) (lf 3449251) (lf 9597689991) (lf 9597689991)) (node (lf 34637904994319) (lf 117661166649416) (lf 34637904994319) (lf 34637904994319)) (node (lf 15034097864) (lf 9445624759837960749076) (lf 15034097864) (lf 15034097864)) (lf 7852564533)) (node (node (lf 117108525703317) (lf 1144021517937393688) (lf 117108525703317) (lf 117108525703317)) (node (lf 8120639529) (lf 96766150443016) (lf 8120639529) (lf 8120639529)) (node (lf 12839492374438441861148) (lf 1605700) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 14093889002893577273406)) (node (node (lf 33537319477261) (lf 1035935128356700206) (lf 33537319477261) (lf 33537319477261)) (node (lf 9298010295745849426076) (lf 107761535320076) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1013431976714698912) (lf 9445624786226239815748) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3178773)) (node (node (lf 123708011454617) (lf 1144039662764933220) (lf 123708011454617) (lf 123708011454617)) (node (lf 125908377215173) (lf 7231916388498450808846) (lf 125908377215173) (lf 125908377215173)) (lf 1639378441399517228) (lf 3195211))) (node (node (node (lf 756688309476966532) (lf 10470121500) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1450033) (lf 7379535382582227583000) (lf 1450033) (lf 1450033)) (node (lf 121510330785989) (lf 129753110380576) (lf 121510330785989) (lf 121510330785989)) (lf 206716307144760)) (node (node (lf 10671562903) (lf 878294296917508126) (lf 10671562903) (lf 10671562903)) (node (lf 12752224443) (lf 103363220307976) (lf 12752224443) (lf 12752224443)) (node (lf 69825498701911) (lf 130855843250256) (lf 69825498701911) (lf 69825498701911)) (lf 70927023808609)) (node (node (lf 121508719730829) (lf 900827140340645946) (lf 121508719730829) (lf 121508719730829)) (node (lf 12819325103) (lf 8117414146134136815628) (lf 12819325103) (lf 12819325103)) (node (lf 1603345245797105732) (lf 122059079008326) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 3244321)) (node (node (lf 15503581351) (lf 136349643374616) (lf 15503581351) (lf 15503581351)) (node (lf 1035945575395639430) (lf 114358739402766) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 13503584176538449985582) (lf 3408215))))) (node (node (node (node (node (lf 286725) (lf 3244381) (lf 286725) (lf 286725)) (node (lf 1333091880732508168) (lf 102265050841116) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 44535120437257) (lf 9445669792535699652622) (lf 44535120437257) (lf 44535120437257)) (lf 17114718439)) (node (node (lf 900812294652502148) (lf 11543863340) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 11215908654132681343016) (lf 8264916049926136627228) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 134705007206549) (lf 7305757417884556427296) (lf 134705007206549) (lf 134705007206549)) (lf 8389615675)) (node (node (lf 10671546503) (lf 900827138461597726) (lf 10671546503) (lf 10671546503)) (node (lf 1548349) (lf 7674737322161552801800) (lf 1548349) (lf 1548349)) (node (lf 69825364451359) (lf 1949806) (lf 69825364451359) (lf 69825364451359)) (lf 70926889394241)) (node (node (lf 990895282651824268) (lf 1144021520219095098) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 17114325151) (lf 7674737324360576057356) (lf 17114325151) (lf 17114325151)) (node (lf 16443547845) (lf 8707854103567829532742) (lf 16443547845) (lf 16443547845)) (lf 3408169))) (node (node (node (lf 1335431) (lf 3424615) (lf 1335431) (lf 1335431)) (node (lf 1342130966965370914) (lf 105564659515436) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 745539) (lf 107762072190996) (lf 745539) (lf 745539)) (lf 17248919729)) (node (node (lf 1216014783430770703) (lf 14362894422) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 103916265447573) (lf 9371846803936382615596) (lf 103916265447573) (lf 103916265447573)) (node (lf 118211594469526) (lf 8191291205416773091360) (lf 118211594469526) (lf 118211594469526)) (lf 70926889361469)) (node (node (lf 720660063086346376) (lf 954870334661230632) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 68723839311901) (lf 140746616209416) (lf 68723839311901) (lf 68723839311901)) (node (lf 1144037465621446814) (lf 8781532981377116962864) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 17248821441)) (node (node (lf 122608365592719) (lf 1026930679290298440) (lf 122608365592719) (lf 122608365592719)) (node (lf 106115557105825) (lf 130851279847436) (lf 106115557105825) (lf 106115557105825)) (node (lf 2040039) (lf 9445723872015111913552) (lf 2040039) (lf 2040039)) (lf 3473717))) (node (node (node (lf 13221568645) (lf 3482023) (lf 13221568645) (lf 13221568645)) (node (lf 103365905588364) (lf 138550545711156) (lf 103365905588364) (lf 103365905588364)) (node (lf 7449862223) (lf 8117414150532183326740) (lf 7449862223) (lf 7449862223)) (lf 1859795)) (node (node (lf 46732801155093) (lf 878296495538143256) (lf 46732801155093) (lf 46732801155093)) (node (lf 1368215) (lf 78074452492296) (lf 1368215) (lf 1368215)) (node (lf 14967070931) (lf 122057602613296) (lf 14967070931) (lf 14967070931)) (lf 139104664527037)) (node (node (lf 4093911069) (lf 1035935128222482476) (lf 4093911069) (lf 4093911069)) (node (lf 139101174472885) (lf 8191020978444014092300) (lf 139101174472885) (lf 139101174472885)) (node (lf 123710025212113) (lf 8781541995173441486908) (lf 123710025212113) (lf 123710025212113)) (lf 3195149)) (node (node (lf 10625756950164884652056) (lf 1144031966183538774) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 680003) (lf 8117288046444081840142) (lf 680003) (lf 680003)) (node (lf 16040960235) (lf 140753461313646) (lf 16040960235) (lf 16040960235)) (lf 3178821))) (node (node (node (lf 11208351879) (lf 3391869) (lf 11208351879) (lf 11208351879)) (node (lf 61027123585039) (lf 123159530176596) (lf 61027123585039) (lf 61027123585039)) (node (lf 14295916691) (lf 120956211920916) (lf 14295916691) (lf 14295916691)) (lf 16712114357)) (node (node (lf 7822122132367603810436) (lf 878300893853155356) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16711622837) (lf 1114120) (lf 16711622837) (lf 16711622837)) (node (lf 139103322218709) (lf 140750642741316) (lf 139103322218709) (lf 139103322218709)) (lf 141304358756543)) (node (node (lf 51131384569877) (lf 878307492533633076) (lf 51131384569877) (lf 51131384569877)) (node (lf 4362592287) (lf 129751768203276) (lf 4362592287) (lf 4362592287)) (node (lf 6778806307) (lf 122058944790596) (lf 6778806307) (lf 6778806307)) (lf 3522841)) (node (node (lf 1008911880453062808) (lf 1144050654123114616) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 1026937276495052932) (lf 103363622961166) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 139104127639781) (lf 3211601)))) (node (node (node (node (lf 548871) (lf 3162463) (lf 548871) (lf 548871)) (node (lf 11342766217) (lf 123155772080156) (lf 11342766217) (lf 11342766217)) (node (lf 110514274869385) (lf 130851414065166) (lf 110514274869385) (lf 110514274869385)) (lf 1144045712696983726)) (node (node (lf 147336437276676) (lf 13087653934) (lf 147336437276676) (lf 147336437276676)) (node (lf 11879702701) (lf 9297969746852769595420) (lf 11879702701) (lf 11879702701)) (node (lf 1098999269653364884) (lf 7674728328156437577760) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 16980599019)) (node (node (lf 1253401) (lf 1026927928028200990) (lf 1253401) (lf 1253401)) (node (lf 68723839311931) (lf 8707754990291166740488) (lf 68723839311931) (lf 68723839311931)) (node (lf 105784551419033653416149022) (lf 130856648556636) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 17249067261)) (node (node (lf 2214846479) (lf 1008911878976176192) (lf 2214846479) (lf 2214846479)) (node (lf 35738222010417) (lf 8707754992490189996044) (lf 35738222010417) (lf 35738222010417)) (node (lf 61029808365639) (lf 8781650087062056714310) (lf 61029808365639) (lf 61029808365639)) (lf 3195179))) (node (node (node (lf 1597587) (lf 3178861) (lf 1597587) (lf 1597587)) (node (lf 7315267629) (lf 136350985551916) (lf 7315267629) (lf 7315267629)) (node (lf 1794243) (lf 120956211920916) (lf 1794243) (lf 1794243)) (lf 1712305)) (node (node (lf 95667109314694) (lf 15302418532) (lf 95667109314694) (lf 95667109314694)) (node (lf 134153036562613) (lf 8265042170506912530496) (lf 134153036562613) (lf 134153036562613)) (node (lf 6376104027) (lf 120957017227296) (lf 6376104027) (lf 6376104027)) (lf 141304224768237)) (node (node (lf 828750302635262088) (lf 1035935127954047016) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 68723570745373) (lf 5903597691702104670220) (lf 68723570745373) (lf 68723570745373)) (node (lf 70925010329693) (lf 120958090969136) (lf 70925010329693) (lf 70925010329693)) (lf 3227907)) (node (node (lf 999903581619609742) (lf 1144024269602144328) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 141300197695665) (lf 9445732841830971326476) (lf 141300197695665) (lf 141300197695665)) (node (lf 1876169) (lf 8781713142954398154832) (lf 1876169) (lf 1876169)) (lf 3424567))) (node (node (node (lf 1105927) (lf 3473779) (lf 1105927) (lf 1105927)) (node (lf 129754989961356) (lf 116561118134336) (lf 129754989961356) (lf 129754989961356)) (node (lf 53331750412361) (lf 8781532965983954173972) (lf 53331750412361) (lf 53331750412361)) (lf 8121131109)) (node (node (lf 83418980840616371454885892) (lf 878307490654584856) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 3825639465) (lf 81372987424776) (lf 3825639465) (lf 3825639465)) (node (lf 68725987057755) (lf 108864268189756) (lf 68725987057755) (lf 68725987057755)) (lf 9445872513900345000124)) (node (node (lf 6241361941) (lf 878300895061114926) (lf 6241361941) (lf 6241361941)) (node (lf 103915996946589) (lf 6936696424625011425292) (lf 103915996946589) (lf 103915996946589)) (node (lf 123710025113761) (lf 122058407919676) (lf 123710025113761) (lf 123710025113761)) (lf 3326221)) (node (node (lf 106113677910173) (lf 1117015865977405536) (lf 106113677910173) (lf 106113677910173)) (node (lf 1728707) (lf 108861181181966) (lf 1728707) (lf 1728707)) (lf 16846282987) (lf 3293509))) (node (node (node (lf 1122313) (lf 3383707) (lf 1122313) (lf 1122313)) (node (lf 131403384938639) (lf 139653010145376) (lf 131403384938639) (lf 131403384938639)) (node (lf 8043744303020015894674) (lf 140747421515796) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16443547861)) (node (node (lf 7822230220957885309060) (lf 900827138327379996) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12416524441) (lf 130851011411976) (lf 12416524441) (lf 12416524441)) (node (lf 1135030266232520916) (lf 129755660517446) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 1153061709118554302)) (node (node (lf 121506840682645) (lf 1008913530995081268) (lf 121506840682645) (lf 121506840682645)) (node (lf 4228243487) (lf 7305703363693911605260) (lf 4228243487) (lf 4228243487)) (node (lf 8634112179769926238370) (lf 114362497499206) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3277083)) (node (node (lf 3154452519) (lf 94568200896536) (lf 3154452519) (lf 3154452519)) (node (lf 98531217821735768226848834) (lf 8781532962685419290638) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 16980484269) (lf 3342673)))) (node (node (node (node (lf 9518817198302440767492) (lf 3440993) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 3959808045) (lf 95668115193886) (lf 3959808045) (lf 3959808045)) (node (lf 14027399365) (lf 7231844334202947633172) (lf 14027399365) (lf 14027399365)) (lf 2105583)) (node (node (lf 774704907278172292) (lf 13087752250) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 11879686313) (lf 8486367050803601473564) (lf 11879686313) (lf 11879686313)) (node (lf 1761367) (lf 108862389141536) (lf 1761367) (lf 1761367)) (lf 17114816731)) (node (node (lf 10330428900450345598996) (lf 1135014319085289502) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 33539064438813) (lf 8117504215927661133832) (lf 33539064438813) (lf 33539064438813)) (node (lf 123710025162911) (lf 140752387571806) (lf 123710025162911) (lf 123710025162911)) (lf 17249067233)) (node (node (lf 6375596047) (lf 1116998270033264704) (lf 6375596047) (lf 6375596047)) (node (lf 70922862469153) (lf 8117504218126684389388) (lf 70922862469153) (lf 70922862469153)) (node (lf 1612349146650951718) (lf 9445804931310846591046) (lf 1612349146650951718) (lf 1612349146650951718)) (lf 3178801))) (node (node (node (lf 872488965) (lf 3309933) (lf 872488965) (lf 872488965)) (node (lf 33538393350157) (lf 105564793733166) (lf 33538393350157) (lf 33538393350157)) (node (lf 128657491771530) (lf 140747421515796) (lf 128657491771530) (lf 128657491771530)) (lf 958547)) (node (node (lf 172051) (lf 16644595832) (lf 172051) (lf 172051)) (node (lf 466983) (lf 9298167925027583557696) (lf 466983) (lf 466983)) (node (lf 6376087635) (lf 140748226822176) (lf 6376087635) (lf 6376087635)) (lf 139105067180221)) (node (node (lf 1270046982769180690) (lf 878297596391964716) (lf 1270046982769180690) (lf 1270046982769180690)) (node (lf 106115557187765) (lf 78074720927756) (lf 106115557187765) (lf 106115557187765)) (node (lf 70925010329633) (lf 140749300564016) (lf 70925010329633) (lf 70925010329633)) (lf 3547567)) (node (node (lf 35736342749209) (lf 1035944475614822484) (lf 35736342749209) (lf 35736342749209)) (node (lf 9445602264933595545776) (lf 6493920524759159963662) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1646761) (lf 129757136912476) (lf 1646761) (lf 1646761)) (lf 3195197))) (node (node (node (lf 2617368583) (lf 3375481) (lf 2617368583) (lf 2617368583)) (node (lf 7449485359) (lf 138551351017536) (lf 7449485359) (lf 7449485359)) (node (lf 184724396580942) (lf 8191246162823429537812) (lf 184724396580942) (lf 184724396580942)) (lf 8389566549)) (node (node (lf 117110136283283) (lf 1008913529116033048) (lf 117110136283283) (lf 117110136283283)) (node (lf 4362543129) (lf 8781316786604770230280) (lf 4362543129) (lf 4362543129)) (node (lf 68725718556701) (lf 130854501072956) (lf 68725718556701) (lf 68725718556701)) (lf 2089087)) (node (node (lf 18143888187405) (lf 954870335063883822) (lf 18143888187405) (lf 18143888187405)) (node (lf 7084401006900703232156) (lf 8117288045344570212364) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 141302345474209) (lf 108864805060676) (lf 141302345474209) (lf 141302345474209)) (lf 3260687)) (node (node (lf 106113677893785) (lf 1035953271707844708) (lf 106113677893785) (lf 106113677893785)) (node (lf 11953868501719538221060) (lf 129751902421006) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 68726792429613) (lf 3227975))) (node (node (node (lf 9740205152082650513412) (lf 3309953) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1071953480082833550) (lf 139654620758136) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 64327135043605) (lf 114359947362336) (lf 64327135043605) (lf 64327135043605)) (lf 206716776947828)) (node (node (lf 2080563219) (lf 1116999920441557020) (lf 2080563219) (lf 2080563219)) (node (lf 4228358203) (lf 8117360100739585015816) (lf 4228358203) (lf 4228358203)) (node (lf 1135030266232471708) (lf 120960238452816) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 70927023841401)) (node (node (lf 103914386137229) (lf 1135014320561684532) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953575599) (lf 7231970430594467725324) (lf 12953575599) (lf 12953575599)) (node (lf 13134604257418382426180) (lf 8781587036667273412678) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3440927)) (node (node (lf 15503532199) (lf 105563317338136) (lf 15503532199) (lf 15503532199)) (node (lf 963880284776317062) (lf 8707754993589701623822) (lf 963880284776317062) (lf 963880284776317062)) (lf 69826438291503) (lf 3490133)))) (node (node (node (node (lf 1335429) (lf 3457381) (lf 1335429) (lf 1335429)) (node (lf 1342104577880981538) (lf 105564391079976) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 936859236700815496) (lf 8117288049742616723476) (lf 936859236700815496) (lf 936859236700815496)) (lf 16040730801)) (node (node (lf 1171471) (lf 13423370312) (lf 1171471) (lf 1171471)) (node (lf 1387141674337476628) (lf 7084360466799689891884) (lf 1387141674337476628) (lf 1387141674337476628)) (node (lf 122609976631495) (lf 8781541979780278698016) (lf 122609976631495) (lf 122609976631495)) (lf 68727732019293)) (node (node (lf 101715631349909) (lf 878300894658461736) (lf 101715631349909) (lf 101715631349909)) (node (lf 35738221977629) (lf 120955406614536) (lf 35738221977629) (lf 35738221977629)) (node (lf 140202699579551) (lf 103365904662576) (lf 140202699579551) (lf 140202699579551)) (lf 141304224751809)) (node (node (lf 105014166282383) (lf 1144021520621748288) (lf 105014166282383) (lf 105014166282383)) (node (lf 106115691421857) (lf 9445669791436188024844) (lf 106115691421857) (lf 106115691421857)) (node (lf 15503777959) (lf 130855843250256) (lf 15503777959) (lf 15503777959)) (lf 3326257))) (node (node (node (lf 4630618117) (lf 3244399) (lf 4630618117) (lf 4630618117)) (node (lf 103915728511117) (lf 102266661453876) (lf 103915728511117) (lf 103915728511117)) (node (lf 5436465167) (lf 8781442893991406600212) (lf 5436465167) (lf 5436465167)) (lf 2007267)) (node (node (lf 115458788458643) (lf 17047249022) (lf 115458788458643) (lf 115458788458643)) (node (lf 1515687) (lf 7305541231908302716936) (lf 1515687) (lf 1515687)) (node (lf 1007707) (lf 108863462883376) (lf 1007707) (lf 1007707)) (lf 141304224719037)) (node (node (lf 1270064576834289682) (lf 900827139401121836) (lf 1270064576834289682) (lf 1270064576834289682)) (node (lf 103916399599773) (lf 7231790286609372577804) (lf 103916399599773) (lf 103916399599773)) (node (lf 70925010214945) (lf 108864268189756) (lf 70925010214945) (lf 70925010214945)) (lf 3227913)) (node (node (lf 53328528777241) (lf 1008923977362178134) (lf 53328528777241) (lf 53328528777241)) (node (lf 9445602263833815416992) (lf 8117234003248553295886) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 893035) (lf 130856782774366) (lf 893035) (lf 893035)) (lf 3408193))) (node (node (node (lf 10134560903) (lf 3473785) (lf 10134560903) (lf 10134560903)) (node (lf 61026184060943) (lf 123158724870216) (lf 61026184060943) (lf 61026184060943)) (node (lf 5839167571) (lf 114359142055956) (lf 5839167571) (lf 5839167571)) (lf 7852433461)) (node (node (lf 117110136316053) (lf 711654512359882780) (lf 117110136316053) (lf 117110136316053)) (node (lf 8120639513) (lf 103363220307976) (lf 8120639513) (lf 8120639513)) (node (lf 12839492372788973043740) (lf 120959433146436) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 14093889002892771967038)) (node (node (lf 51129505521677) (lf 1116999921649516590) (lf 51129505521677) (lf 51129505521677)) (node (lf 9298023808193998979228) (lf 108861046964236) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1153045214564941984) (lf 114362363281476) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3227925)) (node (node (lf 1008894837821505688) (lf 1117019164512288870) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 1026937276696404162) (lf 96766553096206) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 13429788191944845590572) (lf 3260747))) (node (node (node (lf 900803497552822404) (lf 13087506460) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 26941189365801) (lf 6346391615862070296604) (lf 26941189365801) (lf 26941189365801)) (node (lf 121510330785941) (lf 130852622024736) (lf 121510330785941) (lf 121510330785941)) (lf 140754200461496)) (node (node (lf 10268893319) (lf 878296495940796446) (lf 10268893319) (lf 10268893319)) (node (lf 137451705696443) (lf 7305793433487435923464) (lf 137451705696443) (lf 137451705696443)) (node (lf 53332690001951) (lf 140751448047696) (lf 53332690001951) (lf 53332690001951)) (lf 70927023808577)) (node (node (lf 846764701413179532) (lf 954870335869190202) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 12819325087) (lf 7305793435686459179020) (lf 12819325087) (lf 12819325087)) (node (lf 1603345246266892356) (lf 129755660517446) (lf 1603345246266892356) (lf 1603345246266892356)) (lf 3277089)) (node (node (lf 1384489) (lf 138548666662936) (lf 1384489) (lf 1384489)) (node (lf 1646665) (lf 8117504219226196017166) (lf 1646665) (lf 1646665)) (lf 13503584176538181550126) (lf 3473751))))) (node (node (node (node (node (lf 548869) (lf 3277149) (lf 548869) (lf 548869)) (node (lf 1333096278779019272) (lf 105563585773596) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 12101424440460528091144) (lf 120955809267726) (lf 12101424440460528091144) (lf 12101424440460528091144)) (lf 16040911023)) (node (node (lf 1155211) (lf 13087637548) (lf 1155211) (lf 1155211)) (node (lf 1369121227842879528) (lf 9297933718055750565916) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 134704470204565) (lf 8117414157129253093408) (lf 134704470204565) (lf 134704470204565)) (lf 8523833435)) (node (node (lf 14429708439) (lf 954870333990141982) (lf 14429708439) (lf 14429708439)) (node (lf 35738222026805) (lf 108860778528776) (lf 35738222026805) (lf 35738222026805)) (node (lf 69825364418591) (lf 2097280) (lf 69825364418591) (lf 69825364418591)) (lf 70926620958785)) (node (node (lf 8117414157133615890572) (lf 900827140743299136) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1581121) (lf 108861046964236) (lf 1581121) (lf 1581121)) (node (lf 134706081079493) (lf 8781641079862801956934) (lf 134706081079493) (lf 134706081079493)) (lf 3457321))) (node (node (node (lf 1597575) (lf 3457383) (lf 1597575) (lf 1597575)) (node (lf 1417261) (lf 109962706092076) (lf 1417261) (lf 1417261)) (node (lf 876611) (lf 108861583835156) (lf 876611) (lf 876611)) (lf 15906513073)) (node (node (lf 9961593105864873598982) (lf 15033524320) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 134702859493557) (lf 9372062976718496792620) (lf 134702859493557) (lf 134702859493557)) (node (lf 122060220711062) (lf 8707800039481580060704) (lf 122060220711062) (lf 122060220711062)) (lf 68727329366109)) (node (node (lf 828750302635278484) (lf 963877533915988008) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 33538661785629) (lf 8781650052977196253192) (lf 33538661785629) (lf 33538661785629)) (node (lf 1144036915530088606) (lf 108863462883376) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 9482770506747171569856)) (node (node (lf 855771900802154638) (lf 1035937878545055816) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 141300197728433) (lf 140746884644876) (lf 141300197728433) (lf 141300197728433)) (node (lf 1892553) (lf 8707863116264642429008) (lf 1892553) (lf 1892553)) (lf 3522869))) (node (node (node (lf 10000375941) (lf 3359091) (lf 10000375941) (lf 10000375941)) (node (lf 129754989985965) (lf 105565599039546) (lf 129754989985965) (lf 129754989985965)) (node (lf 6375989263) (lf 107762072190996) (lf 6375989263) (lf 6375989263)) (lf 137455329886418)) (node (node (lf 46732801187861) (lf 878297595049787416) (lf 46732801187861) (lf 46732801187861)) (node (lf 104465954029718) (lf 7305550239107557474312) (lf 104465954029718) (lf 104465954029718)) (node (lf 16846151899) (lf 129754184122416) (lf 16846151899) (lf 16846151899)) (lf 139104664395965)) (node (node (lf 6241394717) (lf 1116999921515298860) (lf 6241394717) (lf 6241394717)) (node (lf 106115557073053) (lf 8781316788803793485836) (lf 106115557073053) (lf 106115557073053)) (node (lf 141302345490653) (lf 9445624781828193304636) (lf 141302345490653) (lf 141302345490653)) (lf 3244301)) (node (node (lf 10625756967207516225564) (lf 1026943873429831776) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 811075) (lf 8781370833098833657870) (lf 811075) (lf 811075)) (node (lf 15906726115) (lf 9445804943405474496604) (lf 15906726115) (lf 15906726115)) (lf 3195205))) (node (node (node (lf 13355835527) (lf 3416479) (lf 13355835527) (lf 13355835527)) (node (lf 97318524477583) (lf 139652204838996) (lf 97318524477583) (lf 97318524477583)) (node (lf 14698602707) (lf 122055723565076) (lf 14698602707) (lf 14698602707)) (lf 16980549861)) (node (node (lf 7822230220957885309074) (lf 878304192388087836) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12953526441) (lf 120955406614536) (lf 12953526441) (lf 12953526441)) (node (lf 123709890928797) (lf 114362497499206) (lf 123709890928797) (lf 123709890928797)) (lf 140204578824415)) (node (node (lf 51131384569869) (lf 900827139937992756) (lf 51131384569869) (lf 51131384569869)) (node (lf 8523358271) (lf 130851279847436) (lf 8523358271) (lf 8523358271)) (node (lf 15369789603) (lf 129755526299716) (lf 15369789603) (lf 15369789603)) (lf 3162395)) (node (node (lf 319523) (lf 1144050657881211000) (lf 319523) (lf 319523)) (node (lf 1630279) (lf 7305793436785970806798) (lf 1630279) (lf 1630279)) (lf 139104127639725) (lf 3244369)))) (node (node (node (node (lf 286739) (lf 3211615) (lf 286739) (lf 286739)) (node (lf 11879653513) (lf 136349911810076) (lf 11879653513) (lf 11879653513)) (node (lf 14027399367) (lf 140747018862606) (lf 14027399367) (lf 14027399367)) (lf 1958125)) (node (node (lf 147337511018500) (lf 12080734260) (lf 147337511018500) (lf 147337511018500)) (node (lf 106114751783081) (lf 7084387479601361141788) (lf 106114751783081) (lf 106114751783081)) (node (lf 1098995421161226388) (lf 107762877497376) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 16980599003)) (node (node (lf 18143619768329) (lf 1116979578335592478) (lf 18143619768329) (lf 18143619768329)) (node (lf 33539064504365) (lf 8781541966586139164680) (lf 33539064504365) (lf 33539064504365)) (node (lf 105785658228184424664121374) (lf 140752253354076) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 141304359002337)) (node (node (lf 4228128799) (lf 1008913531800387648) (lf 4228128799) (lf 4228128799)) (node (lf 35738221944865) (lf 8781541968785162420236) (lf 35738221944865) (lf 35738221944865)) (node (lf 61029808136231) (lf 9445732873716808532038) (lf 61029808136231) (lf 61029808136231)) (lf 3260715))) (node (node (node (lf 1597603) (lf 3195245) (lf 1597603) (lf 1597603)) (node (lf 4094009357) (lf 138550008840236) (lf 4094009357) (lf 4094009357)) (node (lf 1925315) (lf 122055723565076) (lf 1925315) (lf 1925315)) (lf 17248690353)) (node (node (lf 95668115988618) (lf 15436177510) (lf 95668115988618) (lf 95668115988618)) (node (lf 1098981675520925844) (lf 9150485886046581620800) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 6241869907) (lf 122056528871456) (lf 6241869907) (lf 6241869907)) (lf 141304224768221)) (node (node (lf 3959676957) (lf 1116999921246863400) (lf 3959676957) (lf 3959676957)) (node (lf 95509714830349899919622172) (lf 7231763265011608305676) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 53332690051105) (lf 122057602613296) (lf 53332690051105) (lf 53332690051105)) (lf 3252619)) (node (node (lf 999903581552427150) (lf 963886881576763476) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 141300197695649) (lf 8781713105571002810380) (lf 141300197695649) (lf 141300197695649)) (node (lf 1876137) (lf 9445795929609149972560) (lf 1876137) (lf 1876137)) (lf 3473719))) (node (node (node (lf 1006706695) (lf 3506547) (lf 1006706695) (lf 1006706695)) (node (lf 1062952877965025420) (lf 117660629778496) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1513262256791076936) (lf 7674737328758622568468) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 8121131093)) (node (node (lf 86321931657363) (lf 900827138058944536) (lf 86321931657363) (lf 86321931657363)) (node (lf 3825639449) (lf 6493920521460625080328) (lf 3825639449) (lf 3825639449)) (node (lf 68725987057749) (lf 1540156) (lf 68725987057749) (lf 68725987057749)) (lf 9445872513899808129212)) (node (node (lf 4093878285) (lf 878304193596047406) (lf 4093878285) (lf 4093878285)) (node (lf 139100905971885) (lf 7305631306099873546252) (lf 139100905971885) (lf 139100905971885)) (node (lf 141302345490593) (lf 129754989428796) (lf 141302345490593) (lf 141302345490593)) (lf 3162383)) (node (node (lf 106113677910169) (lf 1135030264486920288) (lf 106113677910169) (lf 106113677910169)) (node (lf 1859779) (lf 114358739402766) (lf 1859779) (lf 1859779)) (lf 1126030764565946594) (lf 3342661))) (node (node (node (lf 40134926082057) (lf 3441023) (lf 40134926082057) (lf 40134926082057)) (node (lf 131404458745999) (lf 136354877866086) (lf 131404458745999) (lf 131404458745999)) (node (lf 1744981) (lf 8781650059574266019860) (lf 1744981) (lf 1744981)) (lf 16443416757)) (node (node (lf 1237015) (lf 954870333855924252) (lf 1237015) (lf 1237015)) (node (lf 16711622825) (lf 140746616209416) (lf 16711622825) (lf 16711622825)) (node (lf 1008927827197329564) (lf 130855172161606) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 1153061709118423230)) (node (node (lf 103914654638221) (lf 1026927929504596020) (lf 103914654638221) (lf 103914654638221)) (node (lf 8523341871) (lf 7674638245168773726220) (lf 8523341871) (lf 8523341871)) (node (lf 1876069) (lf 8117504250012521594950) (lf 1876069) (lf 1876069)) (lf 3293467)) (node (node (lf 6912548903) (lf 95667712540696) (lf 6912548903) (lf 6912548903)) (node (lf 98530627489893313900199942) (lf 108861181181966) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 139104127590573) (lf 3375445)))) (node (node (node (node (lf 1106053) (lf 3514795) (lf 1106053) (lf 1106053)) (node (lf 3959791651) (lf 105563719991326) (lf 3959791651) (lf 3959791651)) (node (lf 114912455598217) (lf 7305631310497920057364) (lf 114912455598217) (lf 114912455598217)) (lf 1958097)) (node (node (lf 85771370446980) (lf 12886040640) (lf 85771370446980) (lf 85771370446980)) (node (lf 12953460909) (lf 9372062967922403770396) (lf 12953460909) (lf 12953460909)) (node (lf 47834326425623) (lf 8117459193125526880288) (lf 47834326425623) (lf 47834326425623)) (lf 17114816699)) (node (node (lf 84122774184073) (lf 1144021518340046878) (lf 84122774184073) (lf 84122774184073)) (node (lf 68723570860077) (lf 8191291192222633558024) (lf 68723570860077) (lf 68723570860077)) (node (lf 140202833862815) (lf 130857722298476) (lf 140202833862815) (lf 140202833862815)) (lf 17249067201)) (node (node (lf 86441664369572614550765582) (lf 1116999922857476160) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 96716463925156082222497824) (lf 8191291194421656813580) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 16040911075) (lf 120960238452816) (lf 16040911075) (lf 16040911075)) (lf 3211569))) (node (node (node (lf 1409359877) (lf 3342701) (lf 1409359877) (lf 1409359877)) (node (lf 59927477755949) (lf 109962840309806) (lf 59927477755949) (lf 59927477755949)) (node (lf 5436465223) (lf 96766955749396) (lf 5436465223) (lf 5436465223)) (lf 811091)) (node (node (lf 188435) (lf 16912572540) (lf 188435) (lf 188435)) (node (lf 516119) (lf 9298194946625347829824) (lf 516119) (lf 516119)) (node (lf 8255168603) (lf 8781641058972081029152) (lf 8255168603) (lf 8255168603)) (lf 139105067049149)) (node (node (lf 1270064574955225106) (lf 878300894926897196) (lf 1270064574955225106) (lf 1270064574955225106)) (node (lf 106115557187757) (lf 8117206980551277395980) (lf 106115557187757) (lf 106115557187757)) (node (lf 70925010313297) (lf 7305793462074738245692) (lf 70925010313297) (lf 70925010313297)) (lf 3383707)) (node (node (lf 53328528793625) (lf 1117009268907638868) (lf 53328528793625) (lf 53328528793625)) (node (lf 9445602264933595545760) (lf 7305577264003856629774) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1117019166727536808) (lf 130856648556636) (lf 1117019166727536808) (lf 1117019166727536808)) (lf 3277117))) (node (node (node (lf 4764852231) (lf 3408249) (lf 4764852231) (lf 4764852231)) (node (lf 26941189316623) (lf 139650862661696) (lf 26941189316623) (lf 26941189316623)) (node (lf 184724396580936) (lf 8707754996888236507156) (lf 184724396580936) (lf 184724396580936)) (lf 8389566517)) (node (node (lf 86321931657349) (lf 1026927927625547800) (lf 86321931657349) (lf 86321931657349)) (node (lf 8120705081) (lf 7305631303900850290696) (lf 8120705081) (lf 8120705081)) (node (lf 12839492374438441861204) (lf 108864805060676) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 70927023726687)) (node (node (lf 33537319477269) (lf 1008913530592428078) (lf 33537319477269) (lf 33537319477269)) (node (lf 9298023808194401697964) (lf 8781370831999322030092) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 141302345375905) (lf 8191246189211708604484) (lf 141302345375905) (lf 141302345375905)) (lf 3293455)) (node (node (lf 123705863938201) (lf 1117018065000661092) (lf 123705863938201) (lf 123705863938201)) (node (lf 11953940559313576148996) (lf 130851414065166) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 1639378441399517284) (lf 3375433))) (node (node (node (lf 9740205152083657170950) (lf 10201686040) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1071961176731410574) (lf 139654889193596) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 12544308438262509879364) (lf 1310752) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 1693423836756607032)) (node (node (lf 5838725143) (lf 1135014318951071772) (lf 5838725143) (lf 5838725143)) (node (lf 499771) (lf 8707655911099364409352) (lf 499771) (lf 499771)) (node (lf 1826911) (lf 122059750096976) (lf 1826911) (lf 1826911)) (lf 70927023841377)) (node (node (lf 121506572181645) (lf 1144021519816441908) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953575583) (lf 7305757406889440149516) (lf 12953575583) (lf 12953575583)) (node (lf 1603345246266892386) (lf 9445669823322025230406) (lf 1603345246266892386) (lf 1603345246266892386)) (lf 3178785)) (node (node (lf 11745419427) (lf 109961363914776) (lf 11745419427) (lf 11745419427)) (node (lf 1035937878814244998) (lf 8781541969884674048014) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 13503584176538450182222) (lf 3539285)))) (node (node (node (node (lf 1597573) (lf 3539301) (lf 1597573) (lf 1597573)) (node (lf 1342130966160048162) (lf 95669054717996) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 647235) (lf 8781370836397368541204) (lf 647235) (lf 647235)) (lf 2105581)) (node (node (lf 43433863667727) (lf 14228217940) (lf 43433863667727) (lf 43433863667727)) (node (lf 1387172460931514421) (lf 7084387488397454164012) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 122609976533143) (lf 9445624766435030515744) (lf 122609976533143) (lf 122609976533143)) (lf 70926889558109)) (node (node (lf 101715094446217) (lf 878304193193394216) (lf 101715094446217) (lf 101715094446217)) (node (lf 68723839311925) (lf 122054918258696) (lf 68723839311925) (lf 68723839311925)) (node (lf 1144037465621479638) (lf 7305793455477668479024) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 17249050849)) (node (node (lf 122606352326799) (lf 954873085252239432) (lf 122606352326799) (lf 122606352326799)) (node (lf 106115691323553) (lf 120955675049996) (lf 106115691323553) (lf 106115691323553)) (node (lf 1071983720075411622) (lf 140751448047696) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3375413))) (node (node (node (lf 4630683653) (lf 3285391) (lf 4630683653) (lf 4630683653)) (node (lf 130304812916909) (lf 105565196386356) (lf 130304812916909) (lf 130304812916909)) (node (lf 6375989319) (lf 7231970434992514236436) (lf 6375989319) (lf 6375989319)) (lf 2007251)) (node (node (lf 1220629) (lf 878287699444989976) (lf 1220629) (lf 1220629)) (node (lf 1515671) (lf 7674476113383164837896) (lf 1515671) (lf 1515671)) (node (lf 14967087323) (lf 114361021104176) (lf 14967087323) (lf 14967087323)) (lf 141304224653501)) (node (node (lf 1286173) (lf 954870334929666092) (lf 1286173) (lf 1286173)) (node (lf 139100906021021) (lf 7674512144379207122956) (lf 139100906021021) (lf 139100906021021)) (node (lf 12987084341976450695248) (lf 8117459208518689669180) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3260681)) (node (node (lf 53330676293661) (lf 1026938375871692886) (lf 53330676293661) (lf 53330676293661)) (node (lf 1597507) (lf 7305631307199385174030) (lf 1597507) (lf 1597507)) (node (lf 7449960547) (lf 140752387571806) (lf 7449960547) (lf 7449960547)) (lf 3440961))) (node (node (node (lf 11208302727) (lf 3539321) (lf 11208302727) (lf 11208302727)) (node (lf 7449468967) (lf 126457259802696) (lf 7449468967) (lf 7449468967)) (node (lf 6107603027) (lf 8117504222524730900500) (lf 6107603027) (lf 6107603027)) (lf 16980582645)) (node (node (lf 117108525670533) (lf 878288799225069596) (lf 117108525670533) (lf 117108525670533)) (node (lf 12953526453) (lf 107761266884616) (lf 12953526453) (lf 12953526453)) (node (lf 12839492374438441811996) (lf 122058944790596) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 14093884496544365527102)) (node (node (lf 51131384602653) (lf 1135014320159031342) (lf 51131384602653) (lf 51131384602653)) (node (lf 1564735) (lf 114358605185036) (lf 1564735) (lf 1564735)) (node (lf 1153045214564843680) (lf 8707800059272789360708) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3277077)) (node (node (lf 8265006124671624773784) (lf 1135033563021803622) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 954873085387358340) (lf 8191147080333092323342) (lf 954873085387358340) (lf 954873085387358340)) (lf 1639378441399468076) (lf 3293515))) (node (node (node (lf 900812293645844612) (lf 10604339230) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 35737416622125) (lf 6641602571436743295004) (lf 35737416622125) (lf 35737416622125)) (node (lf 117112149942421) (lf 140748226822176) (lf 117112149942421) (lf 117112149942421)) (lf 2056315)) (node (node (lf 14429659287) (lf 878300893987373086) (lf 14429659287) (lf 14429659287)) (node (lf 137451705696443) (lf 107761266884616) (lf 137451705696443) (lf 137451705696443)) (node (lf 69825498701855) (lf 1802332) (lf 69825498701855) (lf 69825498701855)) (lf 70927023611969)) (node (node (lf 990879889489035404) (lf 1008913531397734458) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 17114325179) (lf 107761535320076) (lf 17114325179) (lf 17114325179)) (node (lf 15369789637) (lf 130855172161606) (lf 15369789637) (lf 15369789637)) (lf 3293473)) (node (node (lf 26940786663433) (lf 139648178307096) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535120453701) (lf 8191291195521168441358) (lf 44535120453701) (lf 44535120453701)) (lf 16040943847) (lf 3490135))))))
set_option maxRecDepth 524288 in
private def p25572 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a2443d88770db6049c4388e4f1d11152e3798dff0f4d06d607c88b7035a06c444d8019036a1c7c69a41b58de637fc72941ad803206b444b8d3501f222ec37e81b51166242445b41ad803210cc4658897035a06d21ccc2331a6106b637980f90362021c444887f1cc622dc2a3836502fe060c19f871b017e036c06c8305112622cc44f888f05ae193c6e68e4d0541006646980f903620e647378019116e1c3c0d6401983620e6473780f900321c3c2a58bdf1225234e1cc81b11cde06d444b40198362006473788d2835b06c473b856080331b540d8898d120234d429d8535036202240dc81bf07261c1c6978d2d1a3a0064487812702f206b446e490f85e2226c487498d9cf62632484c2f11bfd24064848e871201242604480fb07ee069c1c2899a91a73a1c43f48cb8a462222460c08906ee041c0d348af915e263448488d2915f22bc46088ca915f070473243999cf6225a19cc3790e2e0eea07cc399114e22bc07c8b73067221da5b9c88901f222bc1cc81b116e639e2444c1b1011206a474a4339811206c40db887f11360ddc1d981a7068e0ce41628885112609c410a888896e70ba400c80db024d03e61cc869b005310cc43d84f116e5006601580290032008407f80f89cf30e64453869b086613b444f84cf1a5922be1cc81b1114e225c3828e7b1cf207040df889b10ee21ec07d88af024d0e661cc8e87811206345ee4399873221fa5b9c08716e50e661cc8e870e4a225a743c1b107320fdc44b489b81121eee15f82bb034d0fde0448e86873306c41cc8d350df20fdc73788ba87ef226c43f43998de6226c1fb81b1010e022443f8e6f035213dc45d86811d260d9c36d887710d606ec16a886d10f61eec0c1830507313a4e0d88089010e03ec0d382bb024e22bc43d8b738286051c5b948af811203ec0d3835f035213dc45d8e890d021b6c3dd88a390da21aa44dc3f7070e06c4043818906ca226c37981b51cc6060c0bf8305017e036406d888f113e0b2c32e82a11c9a0e6244dc3f71a6a1be43818bdf1d2600ac01088bb11661164289889b07ea228c69385a507d222ba749c1b10ac10fde01580211d26151c69a86f90e0622ec4598513114616942d883f7115e226c1f48cbc9d273a4c74ac87f17bf02240c8818d17bd3a4e0d880891cde06a42a38d350df222ea748c4b9032a04da747c2c307753a3605a81369d17023400181369d13022407d80d9034e223c1be83771126373444b47c790c61f1a743c37707760afc0d34e85826e37843a14e7f9cfe0232741c1071d0311842524e7f87aa39f63a687b90f9d21a63ea88530ea51f063e087c310d139ee0d8802b0052006401080891cf206a428e8385034e03e445381c110ed39e643f81b9114d06d643f81b510ed1e8e42d87a2918306e44604909836a07044844e7789d2398e43d8e7710fd394e44b88b30dfa22ea6f7ce510541211e42382a0932b0b4472947a78f4e26523fcce710ff1279610182b91bde1e0a4e8c2b913ca1dd23d3ce6313a11cd639a87a69cef06cc44b4e7590ce1fc2739c34505be19ac15747a9857219ec3d48e7190da215272fc2db1cbd1e1e42287869cdf022428b81a89cdb1a5c1814e6b85be0ed2734c5ed0d9d27464cd870713a11efe3df8e6790b62162732c1b71201398e37d86fd1319398634586ca9cbf082472ec67b1cb71e1c422885c9cb30b7c1574e578bda092a72ac2db0ca2394e33d829f1ca31e8442b41ad870a069a0d4c1a9058606b2622c1511889393e39a87c08ffb1ff4413c845104d211e72781148ec7219c3b147378e6e211c31c4e4f8f421d8a726c7bd0f43219c3d04e4b8d2e1bba724c7370f520ae2410c86d1041391e08a82b91bde1d826fbcdf71bad30760a88143183939161ff8ade9c871a5c3234e41846616f42ed4e3f90da1fe213bc68b0dd909d613a82c104ed38ee1ea8e3b019538f607f81289c771f2c369c83f0ebd1b3e369863b0d9d38e634883009c6f03fc71ac46109450ef633486d0825b18ec321848c824b04b415f812487730ef415d83b89c6705c402480969c6304ac0948e2f82d238b60438047012d38ae4188e2990a61f22713c2c1076938960238177012d388e02483e093cb216c3d649cb87960fda04cc087009202624cac9e513961bfc4ca449389460b0c377448b891618fc2494e218c76190c2444e1f81fe04aa07cc0fb01f2148421980309c3b03742474e1b811202b270cc54d0a49385e1438e158e8a218c3cb41f5811202ac056807f00fa041c1c082ed03e9384e04380989c2321843c54e0f822231b2706c7491c1720fc4034e09831a381e02b844301411cc639887909c0b171421a472f8e5e1f223c6c8630f19380e12e80a29bbb37743c645dd8d521772700c5c304aa087a6ffc65f0cf937f6107807e9bf70ba41dd4df9893237de31c87fb1beb219c424472f8e5e1d1c04747d190c21f426f9c5bd0bb137c615c879f1bdf21b43d44ded822207126f5c78b10c21d0a6f4c0570145379e01e808e81af0e1434580d69bcb1d0c3a7c8610e9d378e08c82c69bc321843b34ddf8ed2377643187509bb720d4408874a9bb3133c32a86aa9baf117424c40d78a2e1c3c37740cf819e035c01841f583ea0b1a6eac37f0d2e0bfa305c60b1ba707ec2cf4dd185960c6c14f4dcf81fe128a6e6c2cb060e0e626e5c5630b21) (q (ReplayFast.packedGroup 6 0x3b3602d8e1a9d5b108c6b988d3170920264048ead027e3b346428e2d02823102766cead027e202471681450296305a756cead19993b0e09b800f1c013ab63da81a518aa0e3c13d82fb05ee291c52487210771373623784dc98ab1ed40c484211b9a3a223dace9b18aa0e3c3da4e9b846e33b274cce990bb51ed604480af04a20a243cb88630f6a362a74cce9b105d315604480b71926326c7448237105e02bc43182510f2e0a241c8890f8c52327a404c80910ea32140a18b7690eb053c0a28b4e9013108c3bf8d4316ee08e4469477f970e1d3421180910e96204441a8e988e9b08dc11a8b8c8dbf1ee43a640b7816e3ab22cac03907a902de2ca81890872108405b819f1a823a1c41688610ece1b7c7668b8a8dbf022421082f70272054c0a58d831c4a315205bc0890b2a06247578439084602dc6a08d43190a068c2ed882d105e20cc4308863107e1d9c3bc88070dbe2be44048b7700821dfc09f8096901310840a1890e8dbf108c2ed8833107e201c41788630fca1e5c3bc882d10c21d9c21d8d45087235047518b770efe051c0a08d3f18821df46a3853d072a1b7a3bfc43b1a8a10e46a08421026e02d4620877f1a7e1df46a3853d072a071a3bec6e30ef91dfe210853909b51df625f81770a8e13bc55e851e816f16540c48eaf1d9e202464a8145016d1b7e0e4828b00de115a17cc83f0ef902de2118421016e0bd66e685da816f0e3c21c843b0842364c29e81c70ef21dfc43188110ed21e6c43a8139026e0a24145870905ea0be405b81ed04021b7c76187ac9d9f3abc2ca81891d9e051476a4ed78f2e0a2276ac38f0112108c76885db161a016c0568ed384a23af4144878b10c21e52768c4211b9b37344164ecf9d5e3a2456b882d00b621843c58ebd1c353b360a7890e9d97218c4014ec9906620fc3db8d8a901318544044ec1871e3a560a28d8b85ee0cba3d6c7ad057104f63b384bf0346062421082f7027a04e405a813f182e13bc55ec47d0949202621d8d7e8b2b10f45f7843b1d5e2af421c8423011216546a08d471a86351474a85db1d6220cc69f883f100e2024642854f1b1520262108539028e136a2cac08908763abc55e843910123a9c2ca8b0b161e2c442a786e31b17148c29284c5015629c603184a48b2b202421d84390b2a3b0430a8d8c8b2b10ec21c8eaf157a362c04484231b2a364c36785db105e02bc43182510c0e18243cb8a7114ee0a2414381ef0b2a0d9c36e8825904a3b0e42d886e9d8310ec75788090112153c76080ab015e019403182511d861b8c2918ec78a4a3b1626284a49d87108c2108d910742176c0f181e1105a20bc418810d027e05a4430886310a631643b387970eba02d401b80c905120c1c09d4ec1887618547594d8b9d4a3acc75f8eb11b163a8c5c54ebf9b263a8c5c84eb39b223a8c5c74ea581123a4c00b80aa901322ec64a838f1d5e2af421184211d6620242ed8833107e201c75f8ea51b113afe75786151d7d20266c2853910113a9629c8ea490133abc4048d849d7f10ec21184211b22361c2ed853902be20cc70584da9d6710ec7578abd1b023acc3718cee9d7b108c1288ebb85ee088275cc4bf0a453a6e43187971d353ade5858b0f16223ac625f86e31d613ad621c843b0846327c64c8c9d1cc61b8c64b8eb3897e3ac62a385229d5f08a41168d42957b10f455e8bee9d5b10f45f74eab8cd21b2a74fc0871d3d3a960af84da957b2af404384231afa176c41788630f2e02bc1288289072234f255ec4231afa176c41a88110e9610f455e8b311d522f8a55ec4231afa176c41a88110e963a947538abd15f23aa60a780909d4f022474f4ea59afa2e1c751c0351ced3a860448e7b1d3f016c0554e9d82b60242404cd4302a610f45fa80890842136c40488110f363a6e1448251015d3a662ed8d7c9d2f13a452a4e959a8e1b8c6a24e878846362c7438d409d270224745c171012d3a262118c9b190a3a1e11b85da9cff18043184e7b8e8a20bc21185db161a2e3473cc035011d39de21189009ce314a42784e6f85ee3222732c03500e9398e64d88dd169d394e0a18893016a3a124e8c83f0ed903d609c813b01ea27440cb4e4d8122392e3a18dcd90c21d9c5efc2f702712dce29c8c8e93371b8c291498d808a0202358c6b10d7a191a489c1fb04e5243e416883510c220443b3874b1d152406465808e91bb1aa411d816711a7176c1d7cddb01210e861d083af058d232e6ed85da918336cc29c8cae917710e46bd48b78b36102c4e548b390221e6a44fc19f0a41226e01e8e7e912f012c24183de912700ec0aa808c911f01fc03e82ed024d22260cc819d058d21fe0f78dca90f714e422b48778076024c6ed85d890e3204441a47e188621482300c60108691e9e08184a28e7b0dfc725470f81b20abe17182ae835f0afc15d81ae8a97152427844338fc210aa1fbc7c70fc90d7e3a687b90fd90d2e1be82fa81f30de41da402990a61cf200cc0f9116e00a400c81b106960d7c1dc40299d0e00640d8802907ee0d7e219801903621c441af8888805300a4219c0f9116e3a1c00c81b10e460fde1fb887e86bf10cc29188c10a3d006607c8019116d06d6738886a835b1d440d3c863105d006600c81b1035a226c0da854b0362022421981a90a3e041c0d3837d06be13dc44d88a7112e22ec44981bf0382) (ReplayFast.packedGroup 6 0x1b8c43a413d816e04f46be873f8d5235e209ec13d010e09ec442873e8a9712fc2a5473f8e7e22ea3c0c05b008201fa3bdc7ed0ebf1ee43c0473f887610f405b869b097e1cfc5fa8bf70d462b1a39fc43b1d5e04f405b869b08421cfc0c481a30ebe1a8c64d853d028a266c3bc88630ed22f7a3afc4bf010e09ec3bd88090772327c1c781450ebe316c0bb84f311d2121423e8c4f8f3210d23afcd410ece21843ca87770516070c0fe810d02221d7c5884809897e151c37184ed1d02147a3ccc5cd0b96191a3bdc4bf1b2a32742a3838f028a13c40bb8c591a821d9c43087950eee0a2c0e181fd021a0444587875f80b6010403d473f816e1a6c09e8eaf0e7e1a8c6be473f8e7e3ac464f838f010e398a39fc43b08723a7c75b84bf010e365464e8547071e13c4276813f02ee11bc62c8111016a00dc065875d0ebe214c41f87990ef61cfc14481cb04a21134058804d00e504f605b813d189e10ec4048c930c2a356269dc19f10e5324e35186a51b09313e6b986a91add2d3e04480ae93370e3c0e3413d816e04f44cd87f111762d3c6b9499b8e9a1a6c21084bf0a9213c4276813f02da11bc4cd8b851926313a4cdc4bf0e9a10f421d899b17ea2cc45fb8bb70d4602445fc874310e621840c48d3a933710ec3a6842113361a8c5c68c571927024401d80b50e861d1c43088530ece1d74649499b833e3a9c25f84f70842266c75b8091006a1d0c3a3886110a61d9c3ae8d751d6235c462d4d75884231646b8c0b5192704ec18980cc969f1a8c30a8d7693372e444398b8e827b266c6b68d7d087a10ec25f80b70d361a8c09e8bf7158f2fe42a38abd9d621b8c27688759d06147a09ec875087612fc3a680b70d36107c044813d157a0e3c74e874b0e8a2044431879b0ef20a2412880af0312071c294844d1ce213b40be846f0906287a55ec4bf17222e3c2a38eb10dc613c427681a30a3e2af40be4a1f9136355209ec43b097e3ad45a78c9f193a3aa42a386e30e86147c430813c933722ec6b647f18f6a35d42228d708f6b10ec21c8d8c8ec71d8c3f840b7816e34f2064c111006e02d4064478b897e3ac47308522816f3a6c05b45098aa6116a05bc78b0f6a02dc2848bef133611246bf861b0d9e28bc13d82469337021c13d888582e2200a05bc0b71ad9027e04f828890e7153c4cd47b58f16142405b8c930f6a21cc2248447158e362413d824b143e22144438a2f144a1bcc367855308b628ac2d88a2d0df628c4345860106f212fc3774d89816e142464987b510e6111c1c88a1e9ab3108c5c88d9311ba3622563cb8f101236442a98e7708b600f420b8d58943f09ec1258885110e28bc563861b1b1e1b3c12984bf143e39ee3018434958f09ec13a8253143d21ce2118bf5166239dc46e803d00762fc45f38ecf176d1ed62848e7b10c61e5c74c80b70a12324c56384490f6a0e4430d88729d330a241298ac797ea2cc47518ac699272e140a78eac8f1708a43c5814519250bf634882fc9d130f3c3234e878082025a3c5c229192614243c5825317dd1e2e1c7878a9927142405b8c93177e3a24224882f193a218c3cb861b193e0e446a34071821a01c26a3c2530511350e1298bf49a771d9c6a04c55888a33ba3bfcaf90efe176a60bc2e907651e2e17b8af9065e1e2c43087b2960b1084416883510c220443b3874b026e000c0494af988463aea3bfce111059142669e877f011209ec62a80b70efe3a6c284842315f206240cf8b051c5e305c74385db088a315c6c88d410ece21843ca8d3b1d31305e284877f016e3a6c57c8189033e2c14717882f10c61e5c60b8d3b81121bcc1c8828904a202b400b8e93012e1b3c0e68a54982f20b44308767182e111469d8d4188423a3269dcc590c36316a582c42308420bd46b94af9816e1dfc74d85090112108c2108e9f1d4a02ac0578017009a094457c809702d22c142ed8c57016a3af43c882f710221dbc09d4b05884220bc4198863107e1e5c403828907222c14294855709b63622582c82f10c61e5c144838708b6078c0868b04982f18a46c74b0587fa20bc431873b160e01cc01b862918b52be67528e9f1d36108c2108d73182e2c146b785db070e20b4418883310c2214c41f87670eba201c26d852903c2078c0b4810d189e02d401b813b060e03223bfc509016e1dfc6a18b771a7608e47518e7715f200cc01e803b00b634dc620841715af046c03e477f8a1202dc3bf813f15ae35046a384450c2e053c5c74d47829e2e2a6a0c14f17092b5e3a68089033e3a8475388630f2e2b5c2a680af03c209441c3828895af35cc5c28ea3160921ce75f8b109013108c6c88b8f11ba361a3daceb3161d1c2608e82c68a13022405b827b0846202456b87b51a82350c6428d3b1d5e176c41788630ef221cc62a84451a8a186c6a383950a6a1c2428481c68f6b2b5c044827b0f6a315609f8803848e026a3dacad7016e202462a87b5031235b41c78e9b0112108c2108ed11d0e176c2228d911daa071c3bc88630ed2200c09b84db016a36147128c569dab14d474cc61b1b25398e76980ae982f3a6c04484231d3235ca56bc42315ae350c5bb82391d4639dc2ed8af9000a20b402d88611c361e2c128821e95af02dc3a6877f15ae056c5c34ad78846324c64d8b4f1cc605847518e77192e305c56b803d19163b3e1e48417112d))) (q (ReplayFast.packedGroup 6 0x329c65188dd16a1027e04f81c70abe01e421b8d9b00f2110c21b8bfb00f21e3c0a28079013e037c0e3827b07721e3c1c784bf010e10dc31885950a2a1e6c4748a93086a0fac2ff8a948f37021c21b84e91b3e1a8c4cc8ab3086a0fac2ff8ab68b2b0e3c25f827b0772021c2ca88e9086a39fc30185cd0a4e02c403184a50c7e118436584f28b2b0e3c2ca8d9e8f1f10dc65041c780f2027c21f84370a8e366206fc529088610dc13d81c70a8e0ee406f8b3318022f04602815b071e281c2cac6a31d2d037e29481c70a8e10dc447838f0b2a2e6411a815b01be3a722cac4370a52071c2a3888f071e12fc13d8423046e16540c48b110d46176c41788630ef21db60a2899a8b2b0ee45a780890c62092c49d8e7a838f110c21f8437172e369c5ff8ca50472056c1c78b0501bf1d2c3a2881110c61e6c3bc8289038e09440c48b4e813f01e422184370846027c06f8c011782165460240df887e10dc21180df1b56369c65285958d460e4411b8c4e81bf2af421b8595194e0e3c1148437088236b425f84210eda06240a280df0d360bdc197c32f027237843d940df828a10dc2208dad010e13c427680df02ee11bc6af8c611a8202d43b78a1f10222c643c88ebd1d991db62918609177d165625f8abd084608dc2ca876d0bb620cc41f87b71d811db60438441086e1a6c35184f109da36c409f817708de037c6318d61016a287c58d8e9f1d9a06241288d410eda2be441f878e8b2b08dc25f8437084632ac35183910bb620bc418883310c6214c41f87970f921edc21b841f051209446c58ecd027e052c56c84ef183211bc2418c8d0802165255ec443086e108c62d8abd166630045e08c0504721a8c4658e9c98b710fc21b8423172e36ac6d382390d46232c5824abd886e12fc447838f157a315e5cc82351d3a1d2c408879b051209445a78189121d2af61c78437084608dc55e818916221a8c627c5db106620fc3db8e949623243c5ce4abd846e0e3c220843708462d3c2918251157a1a8c2ed882f10c63b5a55ec6091b61223e2118ca719562d4411b86a30bb620d4408874b1d511df61e48419112d027e03c8441088610fc21b888f1b4e30046d68ca71d620e3c0c481a3028a243c5cc877d013e318434d8d410ece21843d982291b15243e0a28421046a392c74e488f80f21104221843f086e108c11b888f0bb620b44308767157a243c5ff8c03178212fc3718eb10a3e0624083877d1772055c6a0490f921e108c11b85db106620fc3db882d10c21d9c7608b10977f021c0574b11888210dc6548eb10312068c3be8c190296350255ec423046e223c2ed883510221d2c03c8abd160b10fc21b8b971d3a329255ec079046e108c44785db106a20443a58abd105a21843b3843708423ac40c48b05028a2f7a199c4211d3a05146a081370666070c59f80b3053604340734b0596a2053c5824abd888210dc6548e9d1735287e01f841f0222100471d488f8d3601e42208443087e10dc4478bff180612fc55e488f80f21a6c2208437111e243e21f84371b31223e04f8d9c9013154c25f8c9309d91cfe07d888e82db136409ececb0fc902de41788630fc9027e75881a3101101e604f8d3c80ef01e40008076813f35f405b873f013e35f206fc3c901be13b2084c48108f61e6204fc0b7027a027c35181090c363602084cd7f088a35ea06fc48108f6313a04fc13d016e287c04f8d7d0a8a1a6c25f84f102ee05c4276846f027e1a8c06f838f02122fe462d818d158e2c4422d83fd082e3562084c69b0a8a12fc27688bb1ae5037e25f8545193e2efc22488bb1939027e50f80b70d3604f42a284bf09da11bc278813f0e9a037c5fa8b8d01221d2c408879b013e326c1c78d430511027e5c6813f0e9a02443a188610ece1d2c408879b02da315c01d80b51a82362404f40df8d36151425f84ed09e21a8c48781b102fa12fc2a280df08fa121406980db02122fe422486171b29042613d81091ae61b8c457c51f020e1292084c1b10a42148c25286e10dca0afc084864707660f3c45784350ad600c2487c6a30d36151425f84f11ab6243c20a8508921f151434d84bf09e213b43518d5b121e11bc09f8d75031214241fe86291ab135d62a284bf0d3613c43518d751ab53626186831f1b1203343aec8530eb93626210876b1aef02d409d4d758d46360425f88731ae72fbc2248d7e9adf399c40a4d5b82fa243e0b6890e9ab3107c6ad8c5b007e35041ea8b0d8ece21843e24a1f827a151425f80b70d3613b450f8a7103123a6c2788177192604fc6ac8c9b18ae0e3c5638b0d1da63b326acc13d0a8a12fc05b869b09da287c22d8a71031213c40bb813f0d4635641c78d6f083618a45884d7183e609ca6b7c629158e316a6accc93192929c60448a70943f04f405b869b0a8a12fc2768a1f1927022425f8545033e29c62908a710155287e50f8d7c94e311845384a1f8e9a02dc34d813d0a8a12fc276846f09e204fc20f86a3192606240be80df0906036c487838f143e35645c88b111ab6016c03e83fd11353566314813c943f2e1c20f80910e961d1440888630f361de414581c300de287a649c0b70d4604f42a2869b097e13b4290852319e209ec7588c598dca118404484a5058a018c13980b0827b04f46b64885810e2212563c1111a82070c3bbc76710c21dda45dceb110eb) (q (ReplayFast.packedGroup 6 0x10d2057c3951aa501e605780790e12185c03847098882354220fc98f133a1bec4cb438d807e108420f847309ba0f540afc807107e1f2a057c07100f2110c22080af0c2e303206fc4bf09dd02be06f807100f2110421f827b02be04fc0578617029e2eac717814b18dd0cc60a78153175102be044854d033e3a9c05780ab03ba07841ba806500c60ba41c687171c321c2471e415f80e201e4198815e8dcf1a5437745ff8d52176a198c07101be02242a6819f015e02ac03185ff0662182426284a51c3117fe03880df0a9a1dfc22d8089033e02ac00b8e13044e38bc373806300ca02bc753807908821e4420a8dc1084610842ff85db106620fc4038db709ba35a42398c6a8f2301c406f854d04f60e840f18e31057609ca3bfc07101be09ec3bf854d0112067c057826f0c360e3437380ab00c6019400b80230c1238640c28e810e12078c73580e88eff022406f819f015e0944753807908821dfc3c88baf1b922ca411a8391006a023c70a82888f231dfc03880df0dce067c7538079088208dc2ff8ba51d462c8a3bfc62900e11b9e044819f015e153425f88090a460cc41c1832e85ff016c021807a82bf10fc220815e81bf01e421f844100e2037c0afc6171b79055e1be82fe81bf01c403c8441088609ec06f813f02ae15143bc80871005055e09f827b0dce1dfc3c8879702ae057c7168bbc8f2f1e4409f8bc502ca38b45d847918f22056c0af8b368f232f140b38b2c8eff04fc04488030ef305140a9814f16a91b9e09f84bf09e213bc33487790f1621d436586430dce22ba3bcc145178e02240a78b571c4a052c60f47678d4a36d236eca5714a21bec5294595848e384a198c0af0c12148a17ac6a30d52304206fc0710c2e037a0e3c4850c8e1e641e7843481bf01e422081c705ea3704220859506620e3c11b842301bd165611b81890846108465b86a90bb620b443087671cde04e217ac0790882110c60680790882370403c81c705ea021c71281a3034a0624220827b084608dc2ca838f0dba1de42ed882d105e218443187670f2e1dfc02d80411d9a094414281fd00f6049c3c7c2bd04e51dfe6a08ad48ef301e42208071038e062417a80871c4a151422d85950dba1a8c314841b16551b761c78ac718d516562208cb285eb06242208cb3121e2e920e3c0790882110c0e382f5181a021c22080ab015e005c12885951b8117fe35186a91b8d165670982270662108c2ed882f10c61e5c6598543871e0a2217ac079088237040e380790882150c11b82f48a871104198c6a91a19071e03880790882110c0e38c0d010e12fc2a28523015e29c41c184ed065f1c3413b41c780f211042218bd700f2110468b8079088208dc0e382f596ce108c46941c780e2151425f85210d3613b4351852300f2110468d827b18b101c603c84371a9201e4221843717f601c403c843f086e09ec0e382f5065e067c44281531b410bd603881c700f210fc21b827b084610841978189033e369c44282291b421aa417a432f80e2071c0448079087e10dc75280af04a208a419884231b4e0cbc6d0433180f210dc03881c708820cc42a18089015e08a47694543811201c4057826f00f210dc11483910b2a0bec128827b0846150c3bf4595811202ac0318daf0a9e1b8c7638d3a8a870c341238a228663022405782511d4a108c6d68da3046e0cbe354877e838f01c403c843f086e071c0c4819f04522e5c0a784211c99071e03c81c7087e10dc753832f07120cc40a78abe8713053c0a98b9486630cc40a78b968663150c75883310711150e0a78b98866308a4351833087d71ee43ce438d83c2077417483b48713053c5ce432f9d4e01e421b81c7045210fc211832f157e2c5c58c838911ba2c521c4cea708463ac458d86a311a50cbe03c843719f201e4197843704520cc421b8229084610843548b9501221d2c3a1881110c20bdc3c88767066704ec0078222865f10dc0e38229087e0cbc5cb8da71d461a8c30a8daa865f10dc0e38eb119f210dc114832f06633a8c5af432f886e0a6e3518cfc838f10dc2208cfa836f1184323407180f201c421b8d488167212431c407180f210fc21b807119ed027e210832e80e301e403884371b3501c604f8079016601c207ac7ab057102ce0a2838f046e108c05980df9d92176a059c6a9086e365a038c237013e01e421b84230842328c35485db105a20bc419886110c620fc3b3873b0f6e201c038818902a62f7a038c079086e027c65181531b1601e421b844119520e4465586e307120e3404f8ca301be10fc21084dd09b611bc2948523098e01c42a188151026216c436885910d61b7454c87190da22a5c324867880e310dc1c4838d08862f0474f8ad900a210fc2108181008e0bdc19880f502760a6c0ff80b3000601c407440df813e01e422184370846037c5998bfd11ba300206fc079086e027c06f838f18ae01e421b809f01be0fac1c78423084208dc0db81890306071c35485db105a20bc419883510c2218c41f88110ece1de43db88070e96373419941c7921e2e520dbc079086e027c06f823707d60e3c13d824b036e071c1dc86cf15421a8c3548da4838f060c3928a82836f09ec21b844101be071c5a7824b04de08dc1f5838f030606da1f5c15b02be2e520dbca8314fa2a141d981b705d229e20e3c4231b4623745cd40df8846) (ReplayFast.packedGroup 6 0x3a763ac87ec9d3712cc74cc7af0fc53a5e0c680a09d2b14e422847418e821fb2371c6e30a493a2e0288791806a1e42743c7d50fcd3a1601a85d91bb6023a741c35f011d39fe25987d8943f067c50f4e7d806e00a46ac4e7b8076023a73ac74f0f2939c62a384f09cdf002c7154e6b8e9e381a733c02301013996279868d0b9d2ace55987b0977f2efc09d4c638882318a0d1c1a30155398e26384c50b0139362de822d0bb221c43d844b18b7a1eba238c4b1095e00e420083ef00e603cc1ea83d707de0fc423885631bf1392e2de87d8994710646514e3d9d3e0e047664e3b834a3a7a719c25d014938ae2de822d043d38962de821e83eb01844e581f507e9380e2248e029c470b4433b4e1d84c2266a6fac2c504e51f3e3e587cf0da61d046fa80ca9c3313c427786690d1a191a6fac00900e5368605a8da0983300fc60c4de98482384a2c0c5810b0e191a6f1cbb11ac21d644054dd1831a112405285f910221d5a6a0c04f1a81373601b804f1ab21cec39c87690e9e350260ec76918391cfe39f807c8ad3063453c41f983f215a40f44dc9820e129a6e3c5bb0bb1084610682109b6312e46d7c4450f5d210605588411c3536b623e8c8c9b57068c0d282c690830e044204bb18a5e2ec26d3c2511c3511b625f84ec817702ec24e846c9b4b1e7c14f4da1832212e409b479182aa1e446ac4d95897612f423c87df8fea1f7a6c7cc8d0869363622e856308f215dc40e87f28ff7117424c84791cea1fea6c5c77703891d56259818d0eaa04da6c4ce490f0608226bac06b058d35862238d609a8306346a080a09ae702d40654d61832602826afc057088606340a180a11bca02326adc04f00e5324e649808c9ab304440394d438a5a135a655c583111d32a60208096994f090404d4ab79cfa2ada652c59d07f1316e3328c5a9947160c48741578d22055a64fc19f1d4d222605688891d4d324e73e83d6991b17242e3864698df038c072866f0559318e2e187d898c30f2421a4c4f888e313a62dc2e50cf903b605d846c81cf03b400d80e698b3208c40d85768e131b0c35987b30e12191a62bc1491d191e463c8808c989f06540504c1f8e861d3c5e24c1d901e1432422c74b0e861cc43a78844983311cc1ea4c11978a1d443a2809097ff090404c4bdf8e86024a5e3c577103a1f6a5e2c25313352f06224826113291cae413872a962311245884bbf93a210aa5d8c4ad09b104860908de2975f17c427583e49753119405e4b5780c201f25a8c6e30a3d2cde05a814d026d2cb63a780a08eab27443aa80a096571a842ef45d38ba613721f9c59b07e52ca63e284b30f5d2c6e35085da9633094c58c875101452c663c685bd04a61f64009821e8e671ccc219486b90d60f5a58bc21f0f2610ca58ac049012d2c460278e02960b22dc205801707c52be6256843295b3019c12880b095ab12cc09c4ac788fe191a55fc1630076024a55ec04b07c92ade23983d8956720442fc4a999bc212cc54c813695433784259813b153300443d74a97896635da54ac03501192a4e025848307c92a161358e1a94fb102c44b48178972205a53cc04f014129c611c8e78943f09ac5a74995809e028a43ac5bd04411f063e086aa90db019c0584867811e0004051486584ba266a431c1951d22218600480a090b716ec12e85fa90a7166c4e5485180ce22da427c0670155213602787430e9e028a422c0a30016087a0fac05b03e9205e01d8874810b10dc04247dd8ca226523e1c14918391ed63378e1c87ab0f041ea43d987820f621ebc3c107ad0fb61e183ec87e30f0c1f843ef87860fba3cec79d086e1ed23c4c7c30f111d963e187648f73216c3ee47ad90b61eb2399c7b90e651e4e3dc87928ee31ee43b847598f721d623ecc8630fb1005643180148fff205c3ff47f5902e1fd240ec845103902ce43380b29097219c432481b90ce206a3b9c86d0ee51cb6429872c8fab214c3ea47af90c21eba394c8610e5120e64308838901b2184406463990a218e23efc84f0c711f7642586388fb7213431c442b8fba10aa3ecc7db08551ec63ef842a8f5f1f6421542b98f620ae2395c7af0571005639580148e671ccc00a472d8e5a0052394c7290029266e2218de8921f01141f047a788d21e9a1fdc3cb07f50fce1e583f281630224058446d879a11b204dc08701350256043809491a7196c6e843f987960fe21fac3cb07e915b61e7856c87bb0f241ee43e587920f921f1c3c907c50f861e483e0815702240554097810e025a44bc3c9112d227e0438e24911f0f247114875829202d4742809290d71f1c39d47b389861eca420c267058d2046408884090b315fc2c28646909316f41198876907f1b5c2fd4835897e152444f480980ae0f0c39d87510fa601cc03a80a101460fbc079836d03da2022419c73b0ea201cc050810d03120772418c05d00be0b1a417c0871d1520562dd85fa9013399403982d913c9201e71585d89007021c0b88e868e831ee43a047f1810e38ca3e4c7e50e8a0232042c40308a5020e041801701091ede33386ca8f570144732426d857218e46fa87aa815b0224032826d01591ece26086468f3b1fc421f84411b51084610882c68f371cc43b7476990c61da21efc3c907bd1e5e3cb8b4d028e2dea3cbc14302a2321a3c8c73b0e8b218c3a2477f872a1a8452a4709879a)))) (q (q (ReplayFast.packedGroup 6 0x1de63bc8796a03313f465242af8cde037415750178c9a405616d8676a0270ca414f501185ba3d627fac36b1fe9403e07981149bd737ac712500d80de0822805c65705414026328829ea00f19ac15650058e3a0bac6ff500389d21582800c66b0d953ffe1c186f09ffb1be47fdc6810db52cb65968a94827738446f08221043a10a4007813a9f8711247e14ff98466340a3dfc64b0f7d3fde36084f08d131a2436d4ff58d1213fc36d4ff19fe204da3d6c05300aa1eb27f9c2e50cca0ab27f8c4210141396633780e11cb13fbe0a1815119593fb60a1814918351cce45187828437190c3764217842e086c3994feb9fd62f0c0c88c089fd706540c68cae9fd308cc0494f3b85c63cea608c22b18213a461e583cd1ed5229e45488a7006103e6175871301f11cfe1c0807d00fe041439f811f03e60b1a6efc1951d22377c0534fe7868e0ee27f2c0a51cea0a227f1c15d01213f8629485229fbf0a1c16982889fbb08d40b380909fb701f42da807a8d8f1b1c3234fd9897e15142914f4b8e9e3d2a7aec4471eb93f5e7d88e75050d3f5612982869fa714e422a4fd1885e18326f6c1591bd93bfe2e18efe9f7301442018fb89f9f153422d4fb99f720212752c19f1d493f3617182aa9f9707a401845fd80ce1fac2fe8811085217da7e1cfc301453f26030807e95430bdc2e18aa09f8f04f426d4fc584d63bca74cce99089d3ad675a80729f871d5c40885fa9f8310447dfc06113953ef6086852903c53eee21e804f08a63ee63a080748f57100c04287410f551dbe0208e12884f1d443a28f0a884b109400884271f6a0bdc3b7873104453ede0b7823d01293ed617b815302753ece17082aa90a7019c4294fb184a6028a7d7cf111e1517f63f587e310222034287850b0312125405883fb04a2162c2fe4fad8a563eae21c84548f2310dc3c84fa9808a0f8a7d3c43b18320fdc76e4fa583de3e8e2b185929f4310ec22a4f9f8456023a2e0c5bb0b822f1a7cec86f0db51ec62de823105ee10ac3d889d10e6204ec0078f0c9f37090c04d4f998966051c09b4f9782b6024a7cac0b70bb13e4e01c840507a93e4620c890e9f1f3b646e54f8d886217842794f8b80a20fc27c4c54508b53e1e11c808e9cef08e473b4f85820e128a7c1c40907bd3ba60cf884e9c1b38340484d75859e3ba2652c0f71bad01ae0358ca480d301a46ba4f8190c61d0a7bfc04907c93df6027843d1d773aec0394f7b80a210040394e5d9cba080a7bcc5070ff53dde22e84789edf366c7b78d669eeb0f2c21a47a983fe1ea2136c56304d93dce0a18d409ee3019c1fa4f6f880a2c827b6c2a30f42215c77b4f6b81fe12927b4c67b1036215a7b3c40508a13d9672882a29ec70c2451f4f1788863c5a7b0c9eb14060314505472980a21ca27afc43d08a13d760ca8a789eb705c404d4f598c9e19e2669c517070a1bc2554c17b01292a7e4e584a495370c84193831515512a0e54d8a9d14fe0c1c5414a9d95360c2c1888a9c95372a0454d831d153d2d966698b649eaf35f46b383ff1b350d660b983589abb35746b684051aa9357620084031ab93d5627e87fa90d700e44358f529e77037479d4f53880a00e40394f51887a028a7a7c1730d8213d27a6c13f09e9334e11c8cd29e971f8c22948639bc21d3c22388629e931d147a3c7e508a5324e01e8c929e7719bc1584cd3998e08d46694b659e762d927a2c4fb1bad3d0e21e80a4814f015c22180a69e830fdc2294f3f807e0f5279ec453007e3c1a79dc239046e2d62711c6511c451cbe01e872f07a93ce621b84529e6f013c03a4f3580d2272a799c74f13353cc66ef8e90906320c40404f2f8b7610ec3d74b2d809e2cb43a14f2d8472176a795c04100f93ca60b18f0b1c1b383426c4f279e1e0ffc792c7e51e471f1c60c4f2180ae0fc278fc38104e537360a08dcc9ba309746e84105820a03ec03e4f1d807a3af278dc0411bd13c660bd823d0135232e46580929e2f015c1f740cd952e033418984dc966f12cc59b4f158822116a789c2f708661e4c1104f1186be1152787c3ff1d290a9608f82a501c53c362de82229e1700ec0b1808c9e1301441f74f0787ee0f526a0c03d01191d6e0888141016a032c3ad874f1bc23502782c1ef040d3c0e32686749e030ffc2008b128db301bc72f468f806207dc163468d8d1a1a3c21a436f86de1b62137c26f033a2d3a77fc25504413bf6209806110a53bee1ff84509df305c42774ef78ca219ea77ac65509aa1aaa779c0671c353bc638683830c1209da777c6f907370d9c1cd44938c7618fc28984929ddb18143784eeb8c021bb2387c3510e1d3ba606281148f7f1c0c16b86790f7e0e6a773c43d08a63a740514ee5897e10d2771c43b08a53b86295844e9dbf3a1c0424edd8a6e113a76dc7af105a176a31bc5910c6e12623f0c7e10a3e0e143764ed983ce07c410f447180a212b42384ed58f0e1e92769c2031da615da3c8c0510f2200e41e0873b0fa61f9403983ef08a2043c29981bd011a226c3a387fb1c5219641eb4ed390361e12768c43109dd3b262a38b509ab3011c0bb8094958f00dc6ac4487890e2b1a760cebf06be3a5275fc0351d7b05740464ebb8e82114275bc171194d3ad659687389d671e1c1014eaf8b062a4a756c19f01553aa632285ce9d4717242e3848108f6191a750cde51781) (q (ReplayFast.packedGroup 6 0xf04738869b1bea30ac76c8d0081eb2b947c9846f1ce21a6c0e4407795ca340c3f287c71f2611bc0d384cb078239c434d807701ea309c71584bf148503d601c87e50f8e0f5c2b88f930cb21f9c01487eb102222cc21b80f50fe938ae6138ed919d537d625f8a43185501de3f287c71f2611bc3f6875f0fce00a43c681a702222b1c03b800b009a37d25b3c6c116cd2b6621d80f4839304445638077001638ac1288281039221b204fc4bf071e13b417b814521221a6c56c809e8f9f00e43e78f929db310e476c4f4d8d3639c276cc1a70b7a39c43ec869b0956290a3fac43700a21fd2738c5bd045a176a6fac5bd045a38ac2ed825105021a6c05881c9831207240e185291e993166846858b13952efe1c7868496d309548484b67897e39c23efc7df1eed2d762dd85da948705dc279468584aa08a414445918ac631642c8422196e22d245d1811f211e2aec01c868504422d9a403c82710b91a162f9811f211e2aec01c82490b7a08b44038a271486169c30a8b5d16d2019c42783fb0a7a28ac28a855e844310ec77187e50fd61f9c3e388b3102200a47c983d70cb215c407ac5bb0f8e3e4c3c681a7078208b412a8e2b044242343ec85db1fbe0a2476c800b0d0a0d8422f8f530166043c07a4a438ae215cc01c83c1010a10dc7dc87e50fc6069c3e387d90fa2176c7c9845f0d063e2c414c0b3104621fa3fac039010a3ee43f287e30fce07fc3e387d100520f541eb8f8b1e122b1c32c8dcb1eee1fd4414411f99e6423c8558b61023e340a520c4b31e5d047e08f8c768f0b0b0c6fa478389721e5a14ec31f177d0a1e3c68e24823f330408f82870f0a1e0c3f6875f021a290415d8127113e32a4460855b027e03640e5829d14b929060d58e9e8f0b409422984371af51e0e07d8e9e853b29042d8838f072a2efc53442878082016c7ed411f823e10dc674411f80b6010471d81a32162043476682511d3e0624844806d0782114c3f287eb0fda069c3e388b30ebe045c85a811f0f0642e484b90b31be6094413981eb045a0a1c7ef82070f0a1e243d0885f053a405c2d88a42a12f30b484b8c328f0732a40bd8cce823f114c3f287c70fc61f443f588b30f1a069c128806d0be602b46fb90b9023e1e0c61350b9983233fa85bce5b040d42d61ca853d039142ce06c8ca8a163084403d50af903a15da7c7ce951b69047e08f82c69bef01046548e130a0305ec12343ed82ea025202cc3f107da17dc02c8f2f0d0e14046fb47838b7a08b46f98e2b050e3f7c00581e7040e0fc43c188211f1d42b67248783040d150e07d82c6822f08dc2a140b9822e02e4085476d83221db2855cb612153010420981f4a14f1fac408908ca14b16ec40347b18966054c3d850938966424a851c8711be5230629988c086f70dec139509184524242846c5c3211942861448ad983122b627fec2370bfd3c1635185da9be708b46f94e8d82823a32399c5bb102222cc438822d04aa176c2fd85f9050e0a247ef8ffd0e663c1284cc4b32131427e1288ef2a13b09542fd509b90e22caa76dc5bb1db542660a384d8a11f423c679509789663f4c79787e295333f4c54c87e29fc316ec3f2883b1f423f842fd509587fe2e1a7f0c6d51fc1423e1ff908f19d141be114814505ee3bfc3cd906ea12705143d85091871e051417b828902761e52847c3fd00ce272c2ce88531e3f213c78f8ef2a11b09542fc508b86ee0eca844c05b00823a7c39f8ecca10f0e5414550858bf220e43ca5083907220b20d1c06303452106033884f033221027c6cf8d0be12cde134819d01612c3660c8b0d166d099e779826904ce083c20990818242020a83fc43b086e2c3a83ec11b05fd41ee01e90799d06114a5d8c15d176141de2208f08a0eb170c6d85073887241c625c87ae9b5f12b42e18daea0df12e40c881389bfb016c0218dfca0db0ffc229506b87fe3ce27d5c5331f5541a621885f0a0cf1e4c3f650659e220232831c19f169d418608382c6a0bf1b240b9854a907f111441f43f787ee3b8282ec0fb024d2a861af8fd2953b054c5504755828e1d52433c43d10cd2a6e54d8a9c9e1f10dc787486b880a21aa76ec43b1db92efe1688bbea027194c8094fb589663ed2212c01308493e5e01a8f968eb700dc3ad42a580860a927fec3671ff93c862218f208d130dac3444f4f8aaa3d3a77bc2d11ded2a5e0a68a96900f201c1eb4e598686396238dc71b1211416e02483de8e1f19ac38740ff81fe3a0282cc5c30445415e53a8a570e0629da82ac45307ee0f5a829c395051141461fb8ee28a1b12b4286504f88221422826c4bf0a9213ba55bc03d156e3c2a825c53708a941260248094a08f10344875045882e243a821c0511ea53c967928e94a08310dc2018f8aa07f0fdc227503d8486384a81dc4ad1e512b5e0218ad6a0730bc433e503784723f4c1af8fe2a06b011420c8dfc9cdf1f8c3a787e50f1a094c7378fb0a06711145594833809e20ca770c4391dc1409621c9024a06310d4744c3cd1d1136860a08da09ae704440a08d729f2b3e54042502f878612b421f87aea05b145c377502b8ade0f72814c4150b060f82813c045081a0f7a812c53308a1408e21e8e94a043111c050501f808e025280ec4610941406e0e8807ca01312b46d74a8580b62a126efc0b51bbd2efe8048e511c451e5e17b85c3177d) (ReplayFast.packedGroup 6 0x99c107907d043612d46ce83ff1afd12d601e83c10b761e7425a8c5c8f3b00f41e083ff096a314210dcd9907fe35ea0fdc6f304361e7455281fb1b3a10145914aa59e020f446ae8b0683f716ec1fe83c11de6019c4e582510b1607ea3cecd99080a2c7a10dc3d11dd2357410d8b1c833b18b430c8f6f033a099c6828f6f193e1e746808aa5217e33ca552c5bb078236c43f1419d846606747b78aa5154e1e7483d8cf2954f0a348314aa59ede2a8e1468ef2833b341411983d1033a1074513419d8b761bcc7b78ee9109e3bcc0ce82510de2430436b883f154a20ec14885b1034e2a8c553870316b943067418cf6a17f14c4227421b8a923ab441a819f097e418c03184a50a4609a410d4f6f8c5a3dba85ec4470f5d42ee3a1874f1782341284fc6a116b93dbe679909f080a0ffc7b78ce91dfa2b927b7ccf31a0a08cc01e8f6f17a142e670584dc87f301841fc4b299652306285ac5bb0bad3ad60278eb4a13f18b484f50b38852135a84fc233213d2abe37c86f5155d427e5e88cf3007a427a858c7e5034e2d7284fc43d20f1425e7508e78a0ff079407d81e095ab0bdc56a4f6f84c23dba819c4491fc30984422c845011d3dbe21e8f57811e1d2c3a187310e9e3d5a783cf0708a53d5e05680a29e73104c7e44eb38466023a39fc05b1d9a1cfc753446d8a8a11b203bc07719813a4e77e8cc88e6710ec83c44b5829236c45ef444d9dfa339a03bc07719e502ce4598bbe80ef01dc01e83c10e663a4c1fe840507fe3acc68182391f0e02cc3a287e519d23ce403389cb089a162c68284b51a0102ce01e8f870e8a1d0c1e08c9f033e2c8c059886d08763cbc12884ab1fc104ee17b813a9e9b08ac83c473380ee00f46818f870e96204474983fd07fe1ccc64a806710a6272c659858b08764232399ce9300ee00f46818f870e8a1f9475987331e733e846824733807a3e1c3a58eb30e8a1f947d58405089a1ccc6824f1fa13e1362759c3ff07fa214c6744e9380ee340c01e823920f239dc34d872f1f0e1d143f28457099e14a423784391a0211b467f4d9587a23d5a587c4b31b291fce3f981131d652c2e0b186a11195208e21f9070896f12dc39b41cb872a072a27cc2dd0cf512d62dd808f0e961d0c3a288111e5e1f942fb84f908a909663338588816700f47c387450fca1d2c40888710e8608e41e0907f161e11542dd8f2f1b8e14a42ed86830ae615c47498b0b09f212d440a85f7016609644118fa29d2712ac2dd819f1fc2148c12c86d50bee3e8c41184bb0165385e70b8f8689b310ec26c4e83887641ea593ce831e7117060b984f48b7f16fc2e04b17822a1d8c7bb4ab38a7a115a0fdc4b9206507d603389cb1de607ec78f407780ee33ca056c00b1c49027e17b8efe80ef01dc5b0809f080a02b40ccc04115c902b620283ff015a06641fe83d107823a4c58b81f5160e2c9c5918b1f00ce3bcc4e584b90b7609442c58ab283eb016c56b81f5078235ec6bc8d7f18a214ac520880104dd2c5e1fe8f6f03ea3d5a26cc5bb0bf106661ff840507fa066402090aa8333214c58340ad993e3ba4583409f80ee2d840568d03013e005c75683c11a0210e422984d90fc5027e6818b171a063d340cc83c1013e425c844d0891dc5425e6de8ee91afd027e6818f4d0782021404f908994821f8a7a6cd03162e06647498d031b6e3b8c3f587e3102236cc21d83c1033e418c12888151e5e18c436a84ab0a9e148a0cccd0307823d348448439033142262f9809f1a023ba46744f4d9a062c5c7a68e931a113d362f98e9309ee3ba404f8d7882d305a404a4b178872114c3f283c11e99057e60c815f04dd027e028809e89b316f4839409f807210dc04287e50fc61f9c3e387d100523e4c04f83d684df12cc239814d09b102b603b8b61015a42241378ae48a4f1294293426f993e200c1378d2d1a5e0f0477087e3148234ca137d097193e09bc6de843b04aa12cc58b5097900633fa844c0ad1642200c64f8db51b7614ac21c844f07821f8c6d78dc0815b02b45724b17845a16f41e08e4b0f5e2c5c3f2882d0f8a001422790891ce109be21c83c1033312b456c8ee0815b3a7c0cc805b008202b41379096a157016c056826f024201f284bc12121612c9e21d843920fe3ba4593508f89663b6a844c4cf07a9420611b86a90bbd40fe4e5884f0b3a06740cc90098422420204fc039013e01d27a6c4b91c95027e78483f1208603cc04f42778e2209da782d03f18313b661ba83b49c570dd4139407780ee33ca70fc5bb201137d61e087d108e21eba656c5bb08821eba5b3c5bb08821f62342c725077108864598684823f0de43784077823e423c03b822095b3392c3f247f58b7a08c4782407780ee33023e7c5391a5901de03b8c76839311cc656407795ca01dc68181c910f633fa0e4c0390fca1fac3f387c7116620440148f9307ae19642b88cff15b2069c2de822d1636341430a8d06813f375c3fe887e80f33ed46a7407795ca340c03b8085204a114c22b85290a7a01e40e48d01013e11bc7c987cd10e212fc738869b185605dc27841c99a02044425f809f08de3e4c3e787cd027e21c47a684f0813f12fc277817b045a027c667407999d601e4678817b16cd03d63d380eb01ca0b8c70f40779a061f940d3878d0f8e1f9c01487ed0ebe01dc07a8ae50fca1f1c7c9846f034e))) (q (q (ReplayFast.packedGroup 6 0x164589415b8b763e5202cc15b095e011c6f483ed113e01642388099044e11e425b840308823e3c3f190db153a353a25bc4031dc61f940d38b5d199e1aa467f44799a92227c22083c319f2424c67a447182b612bc0238de907da227c02c844108e2100c6708cdd0b1a332a238c05919b1056e311844119e62d842018ec119fe33cc5b084af08e211e42f9815a88f300d42018d0308f2333a238c05919e6188c2388b7e88f308ec3994471806a100c5538d6682b702240bc8483152615fc2c287b31cca318202cc4af02b6016402383ec80b312bc62b8623080201642b986c7163e342a02cc039080209ec26580590f221d1482e4059880241442658039080202fc7c983d7174619642e18039080211041e18ee30ae23ee43f287eb0fc61f9c3ec88110052117c02c904308f2163c3f9415b8b86100425784410786056c44f80471bd2315c25b847119a112de2e1840108820f0c25b84719d2a1f943f187e70f8e1f643e8802908e112de05f84b71a15163611890b082b7056c2c685730d8e1a0c1178cd08ae7170c220857316c516362e18441078635245af90cb1f2e1d0c3a387d10f5e00a4714847119e915ce2008c671d29056e265815b16c221dc34144b7846215ca0adc4cb0b8600e42008051095e02fc22083c31a922d7c0ad889b1a82324c3a187470cb21f443d780291f1641dc22f80730b1a3ddc08787ef096e1fea341c0390802023c3a287908ae700e420083c3214a3b8c2b985710fca1f8c0d387c716ce1f445ae8f9320ee1a0c22f87de895f31dc6798e8b02fa2c3c2578c6321c62b7c5ff8aeaa1c7438c6128bff1861438e201805108822b1c01487e71d2a436e66e8df597fe342a631c17d18c62b346318cf307fe2c3c0be8ae70a72057a631ccf3161e318c1ff8441185a3a542e18c678fca1f8c6fa87e698c701441ff8441158e00a43f3906c895f2c3c6798e8b02fa319c257840321c512be0be8e8b19e62c3c8728acd18ce02143f287e30fa241042c681a70b760f0c6168c250132318c11384af21b543960be8c6721c2438a858c5390d5242c422750e382fa2b7c792cb15013208f40c04c6798ce2b342dd8441010a1f943f187e7185a37d63e380291be9319e1ff844121c23c945734b0f99e605f4587840315c92c3e8698e8b19e6438c587862318612c3e78c8ee30fca069c587809b044e18ac6118b0718692c3e77187e30fa241dc24a90410b1a16ec22087e5034e17cc0448b0f184a02641138dc70ade3dfc27384e321ca319c28f8c610d2618ac3f050e5878636c2587c7c7078600e47c983d70ae62c3c72550e399e643860288ac700521f9c04250df88de416a86ec2330bb101663e885bb08820f0c02c50db9b8e176c34186530e6e20642bd4e8b99e605f45728b61080631dc7458c2a8a1f06446d084b90a1d43663f283c30966318a560c17d1581435e7e98b1ca1ab160c1ee48178322205a589c17d1625434e0be8ae4a1a31aa46a950b58d4242d262bc62d19e51dee33582b2838b1dec0e24c1d8972307462b505d8286023281ac53d08a940c603d82bd20b93e661fe856f121d3a0e1198b5a9bfb190c3654c758476332a0bec17d00b640d466d4c4596b600ec6124c1b816e371a1f6c23d07d905f6766817d051a1dba407c2311af504d63cd81348a1f1da4407850e82fb05f45b04a85887610e45d549959f9a020a43bc22f199d21d60a78c448d871b0c81841c98392306a363ce831e1d05f60be8f6e85e7188c681417d8c5a05f2134c5bb10ed05f6311817c84cf14f4683417d87fa083c0418dfd04ce3e6442780fb024e05f41d1805b139616642c581891ee23b341348251021a00f4542862b051a0bcc7f68c77011a1d2c3a4881105f2071429e8dc309b2346a1abc53313290bce42780fb024e0b8c01e808b21a206ac24e8c750286024c500874b0e62366c0bf88750d6e0bcc1ab46b78d6e1b1a868c23319f105f613383fd011637f43118fbd049a05f47f68a00a19f18f42e750c99e22023a7dec233219117962f284ec9f3333cc6cac3ff19d1099e316819d0c46099c6ca4139826a04e40078429044521860c688611f31032e60c87cb1c161b4c2398b0d016a09bc0c48fbd01950fd6030841107e93e361eb83d50ade11bc7c650cd858a0af40934efb886e3bea865c22f1a9143261178d4ea18f01842088ad6a18b05444314ad5831a2b524cac53d1b7d0db616c804f132a02840f6836c8d9b197c36647639eee03cc3b150c38eca0452786c5c31e190db6078836d1c8d1d8e3b1811489bf1a9426f40df8a8a037a860c18d1f3141f63118ff8a0f7104c1fa50338d9217c27b7c6231edd3f263118bd49edf2c7c6814f1d8d923e324cdc1931c0d1ff67908f171c0e266c0f88dcb0ffa4062786c03d20653c062088fc89d070d7c78e4e5d9dfa2f326bdc2f71e1a003c09a4aef8e8a3aca10dc6d50dba1bf437f8a68833b3dbc10d8ecd033909ae5528b1e84373dbc1358b1f033a18b4119821a833b18ac58f819d0c5a2bbc2028cfc963f186458f8d0498bb132421a4b1f8c5a08cc7418cf2960f1a8c5ae4aa784661cca465c2db1cb912d640887eb1dc506760ce8233096a1e7630c8d04896b1a8401e85bb02a2232a0cec62d033907ee58e84011af106760ce83fd1ede07ec5428853154907ee0ce8f6f046607ec10dcf6f193e) (ReplayFast.packedGroup 6 0x14ac7c043f787ee3062751c60904e5319e2e684349837306c77145e59d4617947bf47b7897e0f2404381771526120c63384ef1486151c34687b69f973bc42364fbd887a39bc22a4571887a0634050874f0fc615c27cbc1931c65381e2058a9488a310f43e28e290e9e1f443f38e071e2e13f42284f8f8d261baa78ec1791e393e2e1e08dae9f0311cc7944f7783e609e2702c0891c09032e0a680ca9ee71b941c08522894f213c0558063094d35ee3b4878d1af536ce17b8cca8acf159c0f44c5d8a2a3722320c53b0a6a36ca2b5c02f03d21914320856b18b918f6322863d09113d5e07d8f358a2e06aa095c06d02552ec60ba8bb09b1f0b0415d82128d870ccc41b45e18792398c6c7454d887a218481145258d66178436145218a9a067c0d18b4f0a4214942524f2d80960f2420b904507be19b4731847f1b1d1606025858107c11cb602587ee8857050c43187431ee50866396821908553c9e60d8fa09e3f3a8c7bf4ea780a23a9a6fcc0f31bf104062cc81009763090c80f4aab88d205447c045258c8613146c185228a43148429284c71b052a460f6827d04052a361709006951307cc5d847678ece353c3508d4a8ecf1a8c3b3432795120c3c194832715212a265468a89065a2aaa546c317062a2a326f7c6511bde388a5accfbd16b135868128e9d1ac13c366b08f019d3a3eaa77cc045081a01840404d8b8322362a411c3c3104523060d888c090b7112442d4ebb8a923aea151c65d054502ee26280ba8173017405c4e01820e3802404c443101117f622285fc9c3310c470c4b19845a2c6276fc69308692b0e56187509d833f0402085a91e013aee25f8ef88ffb1d3c3e887fc9d5313f46a64d8b9b4214cc0a081111b1532b61e18cac964f00f41ff8b269483290454a48618fca21843f14d5b80921fba3a0c4530e82356a753c43708063aea745cdc7035a219273ac5bb1e5939ae322863d0919399620a88969c6711247194e3584663f82716cf351c69380628a8e349bd31a8486840cb807e032a6f1c23919d90d56753805b20350c0e1aa835d0d220c0a6edcc5b01c5367e851874a9b0718241c186ec9ad711cc6154d57958209ca649cb7f0466359a5d8c38120c1202e6908d2d08e630da1b6c07506da356a0aecbb102ba378c40580010dbe3af2633cf7f209217bc2794c638472094c7ab4c5784862aa2430c7690e9e21825d4cea318c12dee03089cb0b4601fa58fc03d078212cc58f4b3b882e3f3a58fc7af0e8611a2589c1751c592c3e2dd8ffc95871d14234410982122b0a54dc03501250a76381829c951f0a7c76a820685470b3c06282a29053158c4144a8b997608d46654a8395062a6c5478a8906122a2a547c31b061e2a3a07ec0fb01fa02aa584cb7b029a2cea296c52d1b7214ac6cf4afd8dea2952577c21b14d914b629685311b2d2b866df8d990a6e36ca080c5c70ad9034e08080d317510a1e1438750917712fc45d4ac387923b9222bce031d3a115a560ce1b070202aa234c1510119040e234810301792aee02790208f27198c33e43338ee21e4c1994aa79dbe4102550c37915330dcc34c4a9580ce272a09bc769026d29062c5908c91373b8c3f290790f1a21de0028e008b831b242e0486d880a3b8c74e8b1090cf08ac78647fb82de3e6a23ac4750b2117162e28ee48fe705f403b47ef8b06102c1f047df8fca1f8c3a2874f10cd1e4621b8f268d8f010481e4683880643822ebc3c3086e392a2c7c2270131163651f8a470626295208bce75022d15ce21484dc8ae310f47e9422f845e3c3225bce6b0e8512be20590d488e302d43aa426b80ce0f2c0448f7113961e9c2ce8fca800f01642388cf3095e12dc5c3843b02fa09ac2b98571161205747e987e50fc61d14003808c8ae310ec44b84bf07fa114c05b85708ae709ac21d85730b1e35e2227cddb1b8d09ae0be826b0876050c2278a94896f12bc679847100b22e1c0be84b715c109ae1358afc896f10ec2b980350b1a163c25b8d828b1b163401a84b71aad163e21d889707fa1a0c22944af99e611c42eb840b112e163c03384af1396162c21d85bb1f421fac40884d904a221b40c48b9f028e2a622c7c40b112e05f43c8858f0d8d1e46341843b0ae640d43158db88baf33cc2eb8b608e67003479746c78876435a2ebc5d702fa1b1c3f287451ee62b7a363c43b02fa40d43158b248baf16342eb86838fca1d140a18a948baf10ec81a862b1ad516362028b1e87c715bc23783e288e301642388ce88ae72a8475f44b7896e3eaa003c007148111c62388c2a896f2bbc3f2447188e233ca257c539173d11c62388b6088f3190c754447180ce10ec449874b0e8a20443f2845307fa272c2c58f1e889f1d143f28d5d08a5056e2b7815a80b3016463b43ed806a1cca02cc4af02fa0164227889f008e0fb4238844107862c748498afa88e3011c6f484b6889f01642578479089e0ff45898897088205f456084710ae6160c590457380960f82238c17d046616343a287e521ad113e23c8059095e113c23845718b76120c549856f1b8e175c11d869b0ae2333a227c17d0ae6113c341862315d51a0e771858f8fca1d14119858d9fc62b9a227c17d088215cc561853921b2113a2b9c8970b5a2a4a2b8c17909e511e602c84710c4611e425bc17d15d511e60be8e4502fa2aec58f8ade88e3)) (q (ReplayFast.packedGroup 6 0x26ac37a89ac92a325744a8511fa23e24c288ed11d13bd447e4908703125d44764ee87031325446e4c389a90e0626aa404c035080639e43a28808954310bc21682eb15420eda88cc96d0dfe25da88ac22b2229203e3b4878d101d445e25088a4a22b307c6f35113896632b271cc01f1c2523a6474832b1c722662888c4e701b6122a4a4c94912720ca44c14949861e0c4c4a4510f803e384c1a3809690c314e4430510d8cde123a79ec4731e79379658882391bca39e2885c02f003e009c01688a6a21305bc04b40cd829603327f8c3cf079a1ada066c03f01993786007800b1bc21d3c7f84c678112131c6334e8f857e3a3a83dc06120f53d0e1308f42a17f2cfc0a68b949bfb18fc6fe44df8a6e137a7f8c18d1fe142ce21c90be9ff705240a88c489f7734941298bec888f111c2568b189c2f08e47dd825d0002385a1f9c40b07e52c6e0d38ecb0a6e1a848598b1a9e8b17b438c86ce87030bb41c0470b8d16197c38586ca856f13ec4518e3f1ff60adc7a24df38c961a046f943b386ee07341d950f9818a422a875c2e705320ce277ac6f50d023bd21a2c3450e420b7c1488ed8a10714145ae495d92be1c0c4ae500f86ee0dd45a74f6d8c9e19ea76ac3651c9119e632587010cf10a3e1ba828f07752a4632b829f1daa2a42423c2cf0182195c19588469aeb03cc6ba4f49859643aa1dec4e90e3e39a21bec4eb07790bf61be82fc867b0cf41a54c1783aa305a149c2e705260eca40ac1111ed9176e169856303de196c14f879f0f4a208440e878710fe164c2bb820321f216ec2208283102a420c2ed47ff897e13c231acf490121126616e86fb01e6403c3b087651c7e217c24c86350cf10ae615c87ff09353bae76f8eeaa1170b3c80548c9818e030c4644fed99fe31dc679857117a139de32d8a8e9bbb3fb45bf4d8990ae3bda631c2df06820ed23ddc7bb2115218621e886108a918ce1b181ed05a6362223ec6a10a6e39da0e3c47d038d15f611c825318c616f40028001043e37747d845798af218cc2be4a7f862629fa883c04507bd423629b908d16550e060f98380a20b00f47c344c389861a3427950c9887a432273bce771e213fde2aa8ff69e233c447c35103808a10647c883df0afe161423d87b30d6e13c2880c74f0b761ebc0068e02a1ff3e1c6f28e0289831304261885907ba120421887b30b3215b401289caa0071ecc23d879918c137be06382a09a87075c801413182621eba3e5c2d11bdd1b1633484888d731ab435c8e888d6b1ad43628e888da712b43508d42819b02d4259847318321f143e58de10da6382c0664f85886e100c74a4eab8d1a3aaa28cc5191f0943f6205847b07b943ee0f885f51b9543e60f68281040543de1208094a1971a844fe428d905e3d6c00b828d1c351fa63f48ee09c4b16ec21e823304c22114002800121963892815c46f205543d611c8dc7105a20dc3a786df1c0600047c350f380c2104c0404b7b808a2dea7a0c43d080a3d02109c2e703e6084a63dcc7b169143c60b68454826f3d740ca84b9016a04dc3a850ef898a10d2534c45914d143b656081aa9ddf3b8c2c89040994b133473a483984ba20b441b88710a0a20e41f587eb10b60a2458bc6ff1f4117fe2de82310bfd21de20a83e08b0f08ac43b8f9e8177012c1f280bb0b0d1fe66f890ea8f8303cc2af85590362132c58b47bf83761efa2a1c64f194a1fe433c41bf837e134c3e08eee87030e042a150eb8cae0c7c14f50e98cc640e2873c711068a0ed2872c66505ca0ac2804c64d0cf52a7e1a2871d07690cfe2308a9e85fb0cfc17e4f9b8876412a280c20f1e71083604c8501162904860bd8f9a80bb048402f805d2011048603e807f041a0482871c4e5091110ce2e18441086543862dd84490865437e2de858b087617e27f0cde515751d6e6e68fe10eb5436e0e980aa909b213473c4e858ade3a127ebc273169d113e2278e789f7709742248fd69f3b17b437a89988f5b10147dd4505887620b441c883707d61d3c12e885b1c0602941448fdf06ce1ccc28287ad0d0e3e7286cc43b0e9e097442d8e03014a0a247ef868106ce1ccc28287ad1f393b6e1e18eda9be7134c35541ad9be606b47d850d7917a435637e88b4a19737747a850b182de2c52852c43d1cde114a851c43d1fad292658a8a490131424e21e8c62949305bc1234a45948a0c1c524508d816e11522f0c51d070a041c37786430951161e2c385e08e8310143a0506194d229ac37a8a6ca0bb08b41198b6aa0a30f341e484f10921410e34c8e8896ab0dd414883ba96731bd4518471386f21c4c1dd47c38f862ce45a1814116a92e065c0814d16793ad621e84051d692ce60a3814d167131ee1198c7aa03f0ddc1ba901e8e8310f43a0502580ee348a811cff916c140860208aa89adf10bc2f848f389fe0dc47fd45419ade150233ac64f0ce922ae47988ab006123ae47588ed0061407e02d80b08ceb1bec33a4fcd9a3a08b46a74e5b9422284c37a8a0e9613396c103c2db03da081a570c2db15211a160ed86848ceb19d40dac1b50d110cc61988d4c8a5b14b457040d981b23f3243acb09029221d2584d01f1611232e0f688ca9c6b11242dd8e3498eb359c63a8b5a994b141c652501fa03e052c0a98b42a03f058443a4d4b8a6e352a80dc06501553ff62688d4a9fc30ff486f4f81895a) (ReplayFast.packedGroup 6 0x1fdc39a8f4884b31bd410a887d01f2341c3c783cf079213a434c8259138e1c1c4eb4699879e0f3433089c70dfe1a644ed478f915a03e433088b50eeb341c37a870311711bd61058898842b1bd410a42138426341a39bc3cd0796449a389c3cd079625b44bb897112ce0fa4893896a8deb341c07c83c91ace1a8466e421590fa22e407c86cf06a60f2410a80f90d9e0d4c71c46cd804e02ac70d860919a51ad633184888cc30f3c1e486610b111a6635b870a8c0f341c21683c9003e0f3401688f709e61c0c47a90e918b6198c09843418cd2123a15ac42d0cc6414210ac3410429088600f8096841708842cf822101f2181c34c83b91a0e082c7f382b48d330f2434c8d668c0f088407c83c91ace167c3038699852e0d02303c2210b3e009c1758b551c36169407c83c91ace1c4c7e8905d04e2092449a459f803e443c7098525852e0ee2110c0f90a4a38e411083a50417221c1e4820a8443149471c80f9079208822bac09704951496292829701f2091a292c0f9052e443c12443419d06221a15ac34106920f2400f802d116a22e443e86f51bba22f407182e90671088663a8886842b0f24670420ba0ba359a0f9cffb170104c6071848e81f303e4307862303e503e609880f90c1e082c3118215225a0dd43c78b54842b341c10a8221056a14944e986f5139d149637d870113d10ad64f189e70dee2732110c02721b508560138ead023d07ce1e48574826303e4310860f041607cc10a813103fa188c683842d079e0f2401583cb0bd2336467186b50a4a389c6658cdd0b3e16dc1fe8edd04421faa07cc60f041607cc31183c905d603e42f686b51db244b46658271045224d207cc20b05d6183c31183c901f20ed476c8373225a09c46d9894e81f303e47448665060a04c42d285b10c4222e4448889d116207bc15a40f9841616ac21785f105d6183c311842d0792009c07c83370d320ce408f8ead0aeb09d4138888c81f30bac217842d01f22a641da42ef8cd2124215ac3c907960b3432b8cd719b2100c5474285879e0f2c3038dd28417085444c420584160ad410241f38c4607ca10ac3c90c46348410a8d07050a0bba24bc49713d21bfc4e744978e0a1be44e942ef91721be445e42858daa04c46838391042a0a142d285ab05de1c144ef89d90bb6316c4ba42ef842a22e40988215050a16ac2d28d0707160a0416985d1079a0f2c17789571392271c6c181ef0ca6158c33f85751032208472487371f4a03bc24b84a513790bbe098860f0502188c6698027015609d444642859a0e084c45c4279a262278c38389ce842b1ad41e48d390c46341c1c881f387923482098c28503e6197c098842f079e0f2400f83cd005600b46ff8c5b12120bbc46186b50e1224743668489123e24940748307018a30fa0f9c285042a3bc468385d10262222414285ed079e08541e5860f1ba623ec49785b51352277431186b5125a0fa44e0894713ae0f340f987750f46234c2528973057e401a0f9cd070ba204c44448285079e08541e5860f1ba623ec4f386ff139a24bc2da89a906ce07cc4ee86210c4610b41e6802b0a4a1ad42b08559125a06c427b83e91382129428a80ef0586244413c809d032d23ee16b86fd13b6278432685631ed215d2444c5e9050904c61428131124216cc4cb85d107920f341e585e90b6a16a44c88987132619342b185751036215c28988cd1ed6262c1f48d548a270b74804449b8cd2438a142c2150262174468388fb128a16cc30785af0b6a16a488d911d1112265c545899113320a147ff86530ac61c0448184f70aea263c40c85131c7e262c1f480f70935222668388fb0b6625145ed88891a6f279c37c89e297b7188c10a88fb0c1e44aa496c3c90796347c1c88d3691f7085409885d11a0e0f3c1e589211262447c89487050c1624a4496860f0b6216ac6698fff124624ac47d84f70a26194c2b189270aea0fa407b88191c7e126a10ac1310c46341c1e48027042a248448d8d8f126244a438289290c1e334c5ed4d8f9a0e188c09882151242363c1e485ed0d6a24647f98ccb063624726c7c91b12420f24013911f125e1c1c37e89291266035c3078bdb816209c2366c42f079e00ac34887090d992a2e4cb8f9d1339222638186fd0bda27a210ac1311a0e085444486b50b662542444c2150d6a04c43118d070792009c30785b304e202c4142879513c61c1c37e89cf19a627a23cacd0722621c0c37c8cd313cd0a166838999132e1bd4380899d19a6263a10ac1310c46341c1e482150c1e16cc4a8912d04e33eec130825517b5085668386230262085400f85ed1c2508561e48245151616cc49d89470dfa252c6ea8db31271084e38188b48263188c44182e7042a251409883b5077216d401382451b1e32a40ea8f2a8263220c10a8945044e0e1c31183c9077e0f2c1a383371976335c109860f19c609542e18441050a253c47181310f29084e173837503e60a3c1388213111235c24a2c5af1add085644182e70c46085435a83b4842b188c013837506f20ddc1b980b10792183c2f685a9042a25144a589350bea3eea899c07b083944c63818705139944be46c8703119944b60138e1aa2570e0c6b84e27857a389a894c9310df224ca893c513094144963458e88842b223410a8894a2471bd445a4a8b95162d6a890c8b9116a1c0c44c495d9352))))) (q (q (q (ReplayFast.packedGroup 6 0x22b407fc5eb0cc103de1e483cd09ce1ad206ec90d07a6241a063cd070e060e1c00f802d027e0c9406380bf03e209e40f980dd01c6039410a8981025e24441c285171dda049a06ecd0703e209e40f98387017e0c9438183cb029e24440d981fb06ca037407f897303a22704165900b130203dc3cf87a10d2e1cf472487730f7a360c27b8197072e095c4a841fb827e007c01680eb042a04bc4c041f1827e007c01681f121d2316c07541f1827e007c0168dda824f44740938d0704f207cc1c380bf0e060f3c1e684851c8626041b081d101ba236416a81bb025e24443ca8e010c1227044a880f303e2391a0e8c13f003e00b4071812f1222053e1c281d11ead049e68381f304f20e1c38183c9079a1224710866f0926360c4b989c112a20b2c805836303e21e7c72480f7122203e61c2902c818f031c11082a91a0e1c0c0a7812701f225ca093cd0704f207cc1c383250e060f241e683cb0596402c3cf83bf225e03fc4e0848f0c76360c4a8836303f6447c2d482ed223a049c0f88e48877f341c381827903e60f241e681bb091e124c4e080f3108d0aa609f8d070e0610b427983bf136d0886063822105510efe26a8c2c8553316c09f82a9029e0c9468385a50b560efc350869f09aa25a44da89b30596402c2b190af0f490efe00f809716850a5606b89b10b560f4c4e34221818e054409f82a918c9031e0638c5b042503e609f842d07920f3407c40c7864a04fc6838703070e10b41e483cd0796031c27884f3055207cc4b982cb018244bc07f89c1091e18ec6c1895106c607ec88f85a905da44740f887f9024f03bc07b812703a224420fdc363059607b41408f490f3e1e8472487bd01de03dc1cb891103620e1479a40c7864a341c3828221029e053410280d7079616c481c86490b6616940fd80c70e2635e20fdc3cb12d2267c49289b5059607ec0f7806d151d088638183c912e6031c24589b6840b23244b480c111a1053e1e4848a81af035c0a78205027e0884154829484b3125c4ce89990dee263a0a7c2590442081409f83cf0792007c1e680970d6e053c0a4814b16e9053e61f814f1679096612c82218442035c102813f003e00b41a0c0eb21d2038a154c42d07920f342798663091d088662d80d684170efc20f40d79a0e035c1059120842b0f3c1e68dd50552390a0f9cd370e061bf44f440f9a21a13ca06bc2051a0e0f2410a80d70cd6449407c83410dfa0efc11081f308ee139446d89bb0186311a110c13f04410d063358205027e007c1a08095069e0aca1a0c20b1a0e19ac892899d0df6263c10283c9079a0f2c0f98ddd08ee13942a98549119a262425082dd0c9e030c3e0898a81f303e4102813f0416341c1e4801f09a21b3c1a78341012a324c37e893a89a322643359125005a04fc00f86fd077e139407282e3055a0d0633591250792007c1a780951926252a06bc205027e082c683801f005a035c0758669068213942689125077d13464c786fb224a26721a0c205027e007c01680eb067719a4177c3c9079a122206bc205041603e41e483cd01ae2594168865106761b3c1828ef710ae1e846f782ef13110cee683820b040a04fc1e4833b133a1bec4c784e51312031c7f88c3f062223a44bc433b8d160f3c1e483cd0d6e3a243348989018e30fc1888dd512f1035e68383c9079a1bf41a080d704b30a5410240d7840a04fc683842d079213bc7f880d7187e0e4c18e830b182a25dc4b185490e79035e12c80d71baa0cbc0978963018e25f2197c8ff018e241a12cc9bb018e25da10ac205027e082c68383cf0792007c1e6802d132e085419784e5136e09644b980eb063a031c26842599a0e08141058997042a13944db80f9079e0f241e6833b13020c2c12c847711b2030c268c6b7187d11de33582e30561096609f801f005a0964072433b8cd61a4419d86ca84b30b8c335813f055a0f2400f8258865f0f241e686c501f21b3c102813f0792007c1978259869e025412c432f827e007c01680eb052b0f2409f801f012e07ca10ac13f085a0f2400f802d077e27343458e890cd219ac27780eb136e25cc26880c71891081610a887d040a0a547f9817921c90a5610286f5042a21f407c8d07116a1c0c45c8d0709d20d443358e61077d09666498946840b1bd410a887d01f2341c1e4820504b209e46b3829513c634dc35186cd19960f241e5817302f205ec6228cd718e22d6c6af8bca852b1dd412ccd070dea081443e821509d209641e783cd0d6e0a543838973077e0f2466583071baa260214acd07077e1a2c74486491de225b44e68957052a24a414088ca852b3bc44ab868b1d12192407c85a9139207c414a861707920cbc1bf8db312fd0a562d489c9059619ec42a885710421e846e588d30be6250414a8630877f0efc4e986fd13990efe38386ff13cd0816102887d042a13a437a80f91a0e197c1e783c9079a1adc744870b0d224464665830712fe1bfc4c2420584b21bd4683820512ea0b2c32d85b3126216944ef81ef0ac615ec40f87350f120a7c1c88202840b11dc68380f90792359c35182590baa1bd410a887d1122194c1e483bf0796335c6658f4902e605e40bd87a518e230946228b5b103a1e1c1ca80b5012615ec10287430aca1ca223bc2590ca61bd46838705042a132c43e85b3123a24a489484e70e6e2494493845d08ee) (q (ReplayFast.packedGroup 6 0x4c446d911111f20cac3ee41318a2601bc584411f93b6279c49982e911b6144c037885d0b6e1e1c142820712c103e606380c501f2047c06380c501ba0ee418280f905be22d43ee8890823f031c16f82c9052e0a441d18dd51106221c446889112922a4207cc0d70792007c01383cb067201fc07c811f154a227208fc3790c3a047c3768f891c4103e607f80d681bb035c07c80dd021716ac2d880ff915a22741e988a081f303e42d8889c81f3031c17585ab07fa03fc08585ab018e031404080d7085e10b40a789770cc603e4821410b818e0314683842d005e007c013802d06f20ce41db82971ade384c4538891115a221c1a185d518f613c429d8d0a81ff0ff406382eb018a2d542d5808101ae03fc23783d3029e25641bc833921d60edc14b892b060a042c4a140ff87fa031c17580c516aa16ac04080d701fe43a40a7895506f20ce487583b7052e2494182893f02170b3454840ff818e0bac0628b55010203fc2d98e8902162a8446d88c711860c1419c82cd15220a5c46240ff87fa198c07f410b859e031c17580c516aa16ac04085b31d12169455083051106042c4ed895906722a4414b894282170b3c0378e7701d707b40f7895a818b031c0d9842d018a03740ec84f301d6042c097c0811179042e1ce830503b200b406e81db03a60bac013873702160b1c0f58e6d112a316c09888ff025e2392098c131025e2202098c8ef11be22fc1b482cf01e237c487c40eb83b200b400f81db01ca025c2948875032d03160d98081085a0f341e580c505860de41bb837301ee0e744e98985122e148c33284a912ee27141898ea8818b03ac0d982eb076a04c400f802d018a0d1c6318341221e0d1c0d982b5005a0cdc2d5813101ae00bc00f80272216073445588ef07a616c447541cd844e0f2c26985b108b607340a48205172a2e240e783ff065e04bc4bd41cd98a62d0c5938c5e826310b40b984f0818b06cc71c85ab1ade035c0138131027e07540e6834302d602ac8118941126e250c46288fd0cae03c40e8893f018a133c1e983cb16c600f404987430fa23d545de8f1718a507461e483cd0cc61242098c081036616ac6b7813118b60d6a098ce39204604c44a540eb874a06cc1758081085a007c01685ab052e35bc71c8ff301d607443c980e909da06120e8c42d003e00b42788c6f03a237544a588f9065a2d620e8c1d103e103ae0d985ab074a0a5c7f98e391ade0e7c0e781d5036610b400f802d03ba13c417d90e903a203ac0f8cb5910ea23820e8c1d111c20c6449c41d1865a0c5c47340c7818e22620d9c0c71132341c45a8701010200bc00f8027005a229c6838701032e074c44088bd025e04c444a4197a216076443e413186f239b2093c5150355020604088b92246341a07cc2df06e60cd41db40f7885e10b41b9904281df0f241e687b4810316c42d5808113b203dc17580d713560f4c3c989b8810316ac07b82eb0daa341c21783cb0dee03bc4e385b118b6269404081db16aa3a442d289590c1a26fc09889d4810316ac4b785b1134a03744d9801f004e00b446b80e9018a16cc040892b00de2b42077c5b11a0e1bdc07b82eb01de03e409387931361049e07b82eb0daa0f2c06e812703b62d5474885a51fa225544d789b5026317d41f48cee824f037407fc8d1003e009c2d98925010201bc57240f9934603744cf40ef9a0e1bdc07b80d7079a0f2c1e989a30b4a16cc4d3892303de316c4b382cd01f226842528e9118ba03bc467890505460dc46f840f9859a07bc68386f701ae0f4c4d186530d02117407f87350f1203e414f8203119e0c1413d868481ff158c31c40f9859e035c1e987350eca404c87c8d75127a0c140d8852481ef1b5406380d71a0e096406e89890b5616c44c883d3130d031e06b8d07070e031c36a86f904b207cc2d880dd0b5626ac4dc83d313b1031e06388b881bb0f2400f83cd005a43a4331879301ee0b9409840c79a0e0f3c1e58705018e084c07c80dd11e2125c3058d830b56272431d8697138e16cc4bf8929061a0b4c0f785b113460a5487488d500de39dc4b682e501c20ac206ec0f9018e084c06b81970b5616c4142814f0e6e0e0c3048d8319a61bc431d867f0d2e13dc81c85b301fe03741b281b3124a26d44688127135d06ce1e9892b13aa235c4df812785a607bc07983e9057103fe491899f134a233c4d0897b134e0b4c0f7865501e611741b0826c81f3031c10980d701fe049c0cb85b301f216c42d5814e81f3035c39b8cd301f218ec33f90390b6216ac2f981b31246267c4d289a10c0a195422e8829134d06ce0e883d312b224ac46b81b3137d07464aa892511a226bc0d9c28100de03cc319414f935a276c1e989ba824f341c38283cb092e255c2f089bd0b6624a416981ed050216942d585b11392271c4d1829507d243a47d188d510561e2480640ff8426341c38280ff12ae242c2d98929050216c44d1829521d22354078806f0c6503fe10985b3018e084c0cb80ff0b560c8c2d880d70b4a049c4ac892b05a62a4462d896e824f194c2ea812707a6053a0cbc3c9079a198c07b86070911049e4918953024e269a0a7c955124a26d4093c27f05a607b42b18ed281ff031c10980d7079200bc00f83cd004e00b42d881270c0e238447680ff11560f4c35a88ee824f084c2d8889d01ee035c44388a107a6) (ReplayFast.packedGroup 6 0x6ce015889901021af432f8d0702af1c1c45a40c1818200ac040802f003e009c01681e102ae225444c887d114e0c2c19d8ffd114103063bc887c805706cc0608081005e007c013802d114208a40d8825700560abc73982df03e221e405f88bd039e07641da88b50e46229c063849904f222920e7c1b3010200ac16f81f1117a095c06088a1055e08a40f5887d003e025c21683cd07960b0c1bb852703ba220425484e504fe2292015c25701020304450866903d621f40d9801f012e10bc1e7802f0056009c016889105de139445381cf05060dcc384889504960c447e68886839f00bc016801f004e020406088a10cd208a417784e5114e132c44881b10de61c4445e80c70a82073a141c2570102030445086690366341c1da82eb224a22d437d88bc84af020406088a10cd2007c0f580970692221c17786c9204508a604080c1114219a40f5887d0366007c04b83cf07920f3411486470d6e3882114c3cf079a08a41dc41b3803e07ac04b80c101020f3c1e681b307620e9c450887d0cd208a632386af0ef106ce04082290cd2449445e82570102341c37d81b284af095c454426d81020f241e6849a84af02041e483cd093608a2104c33b0101036e06d82088453030445042098cd204c20f5c08101820f241e688a10cd213ac24441cf8102341c711871d116904c61e483cd09d61242075ce3f1bad0306060808101d6073c09841db8cbe22d20e7c5f301021a2c1e783cd0c0a191c45886670cbe19ac45688b5112221fc4038ef681d703ac45e41b3a00a22d2075c081079e0f24075866702b317a42c440eb88de03ac0ac88a901ae22b407f81cf111a06cc87d85a7116106ce0e7888d08de03ac08588b50182020441588210f12215457081b3110e21e414b83490d09073e23780eb021622d4327808105220dd41a281db112221e41518e5109f1042e08580d682b3035c68386fb021622d2075c7210101031e1368284818311bc44180810e4216bc06b85b501fd020606080c7003e009c040807f0b6222d2060c0c70182220a06cc7f317a1030616d80eb01b219cc06083870e4e07b4040806d005e00b400f8027114e22e485b867881d719cc06088990c3e073c06040d9818e007c0138081018201fc39286150b4e03ac1478899018222e416d80c7003e009c040807b0506221c0ac829d10fa22441a680d881d7031c44188b90c960304379808100da08a416d901510ba1e1c10481eb04ae03aa0acc3250de6192c33b885f1c9e215c42583c9079a1c5445e868106ce3bd41cd86ab0f7e22840ac88790f961ed444841cf8de622d445c864b018e220c16d867710aa228c114802f003e009c01687170e4a22f445381cf110209b434488950532221c14f832d060a0ca443e83b305be224214fc6810c960b6c33b8857109639546ec8df31122228472c887c8533007c19b833d0ae90a5626687ae810322e404082158c520852136c4f709f609b4452428f818e220a0edc1db1bf50a1627f888084af009c12b427f8a0e0cc213cc42d079a0f2c25084a5020e148a13bc2d11eca388a136c3cd0796041c2544221848a221a0e0c02f003e009c0168899114e070443c40c7818e22e411080810e2e22f2110c0c71172020430a86f304da0dcc2d785a904521a041108f77116222b444690fb0bea20941b742219172020430f8229044109b606382e70b5e16cc2d480c10de61c9438b88bd04da277c4f189d91306273c78188551042228c87d86891fea257c27d89151512270a136c5b30b5e031c17380c10e4a1c5c45e86f30d0216a4017801f004e00b445888b5115a2254453836b1e06215441088a321f61b6c0e7888d09f6220454488a48443009c70d8ac11ae2185430b807701ad031e00f80c70c3e08847098259a046221a12bcd5704e9088644c88b9018e187c37985b3045222d42d982210b5e16d42d482d7053a19dc42e881d116222b4448856305c215ec07f866f05620ab45898248845322e43158080842b0f241e5841d113a357410a41ed879e0f2c0f681ef111a182c4584221879e0f2432486530c9616244eb4215954a2bfa109c4310fc107460e8873e840f050c6f0420580723dea101c6f7056d027e114809e83f705cc7fb41f3879a43ba0f8c37921cd07661728a9e83a70f0c21941d186aa116a0e7c6f711e507361a983bc83670b747b64197882e441a0a7c4670a3104c61bc827681031a6c040412f84021ea208fc4450f0503e601d8b0a81df151c45d40dd887640d2003c1b1000d03161e18b66818322e4040cd0701ba0204017801f004e00b445a8701114d020606380c501de0ba4060859f07fa020406b88bd067203de7b78b6081df030422c80c7018a0f2400f8027079604bc87591328183031c0628081085a0f3401383cb01820b9c14c90eb051e3a3c1dd8377122e02c42938fea8183037406380c501de04bc441889d01ae007c01380c105d20ce403f83cb0c5a2a92060c5a1116a192c16d80f703da03e419c83b905be21e436c867b04fa215c3d083051122221c8458347018221f207cc27b0db221e207bc64b01ee09ec14888c712b607bc36c40f786720ee416f830501ee39544a640f786720af41bc8ea281df037406380c50102035c68380f913ce053c4ed895d1266192c08f8b5512c207b409889770cde03bc07b88db077609ec36c41318792))) (q (ReplayFast.packedGroup 6 0x341c169cab30fd61f9c4598029158e308412a905285a301247bf9049175e138c2f242cd886e112c16482cc859f12fc043827f19b6160c78f40c79a0e14f40634293a03e0a4a161c357086e0b3c6718cbb19ca337c36b906f0a1e0b0a167c35707860ffc77d87e50fd61f8c3f687c711661d7c16982cf199241d466242cf86ae0b4416742d38d92090c62b817b00663e32168c76d1046170c66a42cf95d2344c68a876f04aa089c82942cd99c6339466f8ab30b861b5c3f58811213a32ea063c051080610dc01c8efb018e3a9c3f287e302221f1c3e88f9307ae0fbc32c8d8c8593338c02c8bca85631b240bd87fe85530aa45b082c919fe0ac463b84370832416c2378539028e12cc87842c998ee33fc15882c900ae15c2165c5391f790b2622580d88587332c5898c2481b3036466d42b997d605f469142b797aa1fcc67040db84ba036c7cc8ee684f338240c68278856b16bc3c042b198ee33fc5728d031f0a1f9421b83c30b7a39fa08bc86504ba045a00dc01b1ccd0aa631182a919fe2d841588ca319b50ac615883fd080632ac57f42b198ee10dc74a87e51d9614e466d80490b060f9423790988553183c15442af976230aa154c2b105521b1c5b042a998ee0aa478787e3086e0abc68e8a9d1a650abe78787eb116634145df8cce855331dc69682af0fd622cc1548d0c856331dc15a82b717620ac215bc44b07a210741ff8c77173e14e452e861f0ac10ad667f879118550ac66608c7708960f4420e8cff0a720ffc30f856107722ab4057c38f015d0abe1ff8ee31b6d0ab60888ea685532efc66842a394221dec501401f803e319a150c01f09850a7e00f8eea853b007c7554299803e3812148c01f0b890a3e00f868c850b007c7724283803e1a3a140c01f0c0109fe00f8434819f007c0674031803e00c205bd09f016e3e6a13ccd7b0ea109de7d9899484e33cc4627426d8442333a114c43d045109ae24085851efd096670e8e9d1dc5057e1ff815e84af10dc7a58bc4843b1a9429b8fc71ebd003e1298bc50ea21da43c68fb5001e0872114c8651d3a41b2110c4250f610856833906c83a7170c25982f70666074a050c051097e3ac42a38b510312125405088691e11082e11e8aa88413188c6584137829604da0edc03903b507c625f8ec883db35dc3cd809e83d7415478386590b21078e0ff8eee83b710dc201906b1f7241547838aa70fc61f9c32c84730ac61f4401485771e12081440f80f305b2430a075c437080641ac82a8f07154e1f8c3f386590ac607bc3e880290aee164483b8205103203cc07541d98c5a34b20e7c5c718c218f20dbc66d036d07061fa8fc1208a065c2d18e371df106fe2598e52836b2a542cc826a836700e41ec41879f5e1084794415988de3ea209ec13d09ad055e37c86fd14e504c674e8f9681bb1f2406e410b803e1b9c76f86ee81ff329479740e980ce3bcc12890df07f5038611b8cca81b716ec41c85d881af09c426c40c7886e3bec74383f081830c940df40bf80721d02040c7e320d500be658811118d100b62598b18805734740a98c38804f0ffc693401f805a009c0858027003e00b401780d6804f09b4015401f87920f2c0158459083a01b42da81f1116a228405f88830c9e007c0f682811cbd007e04091250cd63bc436a802b08b200b41e483cb003e009c20e8fdb1a86169c2da85ad03e21a6c4a6895b12b2246c471831d0bb502fe0f8802d21ae341a017c0ff03e200b468390d50102199c0e7402d80561c7c040402b80562264017801f004e00b445380bf0102076438381da817f341c04080bf0d5e1aec74440bf8102007c05f8e13012e0d4c216802f079a009c01683cb114e17b47a281b3116a1bcc38680c11122031c711869105fa21541be88810a4638fc4509019222d030605f8081003e025c70981b30e1a22f4015889906a63d1445a86f30bda00bc0168027114e19ac38780e10da221e4450867f0382404205fc081017e030432f81870e32341a060c02f005a007c01388a70056226445a87070c56341a05fc1571a0e02fc06080810e321c340f880e9026200ac040842d079a031c17e81e30a46036c6e788b5117a2204450820b1149031e017801f004e00b445388b5117a22540638891036a388a098c08106a22a32074c13103e2055c07480810cd6341c3868719079e0f340ac86b90c8e408c33f89471232252c4a089430382405a074c0c102ae0824074808103d60612105c2d70a8507ae0f58d0681d3055c68380bf003e00b4074811b042905661e783c902b104c604080c106a6395a070c0e1026107061b388551146031c36d41578056070444c815711510706040865f030d06ce1a98e68817f082c05f818783b222a205fcd07017e020438c88b4817f082c04081871a0e07ac10581871a0e02fc040822103662d2c68e86b90476320a0d9c22b169a1ae411b8cb0830f19cc0d940bf8102030401581c101b61c3c45488990de6020416b81b9114222447ac88810c9e215c17e87a1112a0c1c15080bf030e0d4c35f82588417020432f820b116a22a4683802b0e0e2262105c0c10416020433588908417020435e81870cbe22d405f86f30c9209da0f8c02b113106ce0158081224a082a060c0c1005e00b400f8027114e06cc0ec8d07010207ae1e783cd0d610766015889901021bfc0e7d1251179) (q (ReplayFast.packedGroup 6 0x11bc79f8b00802b003c3f8827b0896027c00a807719c1005604f8079016a003c4018ce1002a078c5ea4015802a2b2a04fc079001e027c75287fb018e183c6718cdf199636cc25c814b03d9031e3fd8ea5100609ec21b844b078603ac06c80c71a09036605a8ae915da2b740a5811e813f003c40184370786036404f8ac517962f5c063c5c320da1f8c6d880c6813f036403c80b5001e015c1298bc5002a1d443a9878d0faa3c5c67185c3013e115c7e18ccb0a5213ec1588cde81b301e40078803010e17cc08a8ac501b22f2a08ac291016a2f1400a874f19be1f8c30f90b319c901e613d80f5089601e408a80771895045607a84370ff6183c6128c231866085404f407981ea2ecc007880301ea30940f18acc80a31e6413f4037806e01442de843707860214079822d0fca1f8c3f38aa71f2a12e425e84bb034e1f4401485631ce23c2403986531bf1003e67f80f5022a003c792800f022a076c03c8099044e01247db843704d901e60248fb7086e0f0c09080b500f1048607a8c68801f076c08a800f029a31dc13d854d096610dc74a87e501ea0f0c065815f1c9604820a6c00f022a076c0a680411f6e10dc1e18d670f62333a0a6cadf078610dc0f38051043a00dc0a680b5096601e40b78217140101e603c8f46842f085c54b876b13a2086210ec437044e08f41368ce083b70454120809903b5079e07a8c2483b7045400780f501160f9c02c8c25016a329c09f84b3086e0f0c0ed87970c26338a0edc7fb199d01e625987691c9601e20afc0370a720ab208accc101160f9c02c800f022a292421b84b3078603cc6b34115843a095c04583e700b2003c08a843721623d1c05a87691f6a333a08ac0b501160f9c02c81db008240f46658bcb1f6a327c4e887e919bd03ce56c84528197392c62540c381ea30da03ac04100e9003e04583e7001e016203ad03d0302025a007ccff001e10dc06180390452030c21b803900a206c41e184b32112175c39d87d30fca3d4c03a8f0920823b8416c81ef01e604543b088211c7e18da061c4371e7a032c06140cd959a05f45d940cb878603d421b8acd00821ec47db8c22818703d406185d1089601dc5d940c3896603d421b805716323082007c00f19fd00fe05a8039005611440ca8f9301863ad2007c00f007210dc114821c801f03d41f3800f007e2c7478d8db4807f0f44245844b007e010478d8fb71a9e0334634403f87a2107452c847315a100ae02b8270801f003c0f380f5008200fc64f802b198500fe6968c3702be14ac697400f807e032c64f800f057202d400a8c06801f10dc79e800e845311cc783400f993e03d45dd80f518d2010407a87fb1c26089c0078c42819733fc225821d02be0334065852b0a5a0ea46a6421d81ea30aa01fc279007e2b22015c02b02be033406585371a3a0ea469a402b896603d461d8bb50ff6384c68e802b044e056c10e8c3d0c2234d20f3c0f515ee2bd43fd82a8807f2b9c22580770ff603d41504015807e08a402b83c3178a1d443a987c7002a1f5479f83d703ce11d479042b981ea30b2007c2f7001d09e657380f504f102067ae874f0101078e01c8f41178a3e4c1eb87530e9e196401487d50fc6078c79b42b58072014421b80851f723c1c82a87e30fce080432c87d100523c243b18f5283b710dc1e181db056a170c74d8ee2856b183c67141db81160f9c02c85d1036203d40ed87fb05410aa656780cd1a390a8656680cd15b909e65e287511e462b32135c23d02ea41220f5c2470edd074e263827e82b7054c0e940f581160f9c717805881b3036455340ed898e173413f40d98072100c21b8fb903de07aa059c0b30fd501665b082a918ee016406c815b01da336c02b8d01133635843a883fd0ed2225c6d08c2a81db036c0ad80d918ee336c2e880ed04b20832076cd0100da03b46c58c2a81db09ac024808702ee120c54980f5054215fc42c87b301d9056e06c861902b509668698bd082b7021c148820d19b5048615c8b0281b331dc06c812102b504e63b4878d0271056e1ff80571ac23402090c0d90be631dc0ad889f1856048457280411952384c09f817b044e09e4667415b810e0a4468140d981b2036a08bc4bf010e0a142e68177038e3b4206cc5d107a2112c44f80d907fe0f4463b844b083a049461589f702222b92075c60f00ed036e3078d02818f00e40758fb880b30aa463b80c700b2341412c8cdb02b6036c6608f19195202641618cce81b7015c06d8117044e4084667415b95ca1a0c0ad42599a0a31dc02c85d104b20b245728f9108320ad45e842c988960b246fb8ade84b31a0c66d815b98563564549822702b501661ff8d0504b2112c2e8805917a10b0e09f822704f1048601f805707fe2b1c088873b0e7221ac7be87c70ffa3cfa063cd0305520b0c06382cd0242336c6518ae48243188c090889f0806015c63b82d10132089c169861f1a6a354c1309090859b0b346718ca315d90b3663b889f19c61d6c61940c785520b0c0638d0504520b32063cc770996187c06342d180ae32ec432889f0ea639f4612405980b201da161c2c31a050b3e0578d3507263472161c61f05850b365728f1b19810b0e63b82cd059e09042f182d115ca328c16142d1810e0a12167c76f15c90b362658c770896100c02880c7059e157c16685830c463abc16882271a0a) (ReplayFast.packedGroup 6 0xf046f3874b0e861d243a288711c161f940a58c6b1aa2058c23980c68243003c6c0409f8d523f740b388dd0e961d24211842910e2382c09084dd21020ff404f41ef83de361a192c15119e908d608d8354834f097411a87510eae069c4598e75064a0a221b9c00f1af10dc60078cee86df42545cf8b410a563c121b5c05b082640fa1b4c03f1ad10d9e01f8c06865b3ebc61541ed887214ac0f6403f84ba11242e1822b007e21143a8832c86cb345461a8f811a1d0d8e6018da3218a36a21b0c4b701210d6e3bb8dec804f009c6904357801e2db21aac16b03c90d466408af3022230da1a2c00f1a4d0d0e202883286830ff42c58a94867b22cc408874f03dd0cee11c8e7a867308e45ad433780721eb2098c53302610cd62948fbc866701dc5e8432f801e2f32098c1311f410cb60008e0286573ef45f34329a1523bf45f64327801e2df216dc2db10c90c8e0b18ab708e6174a190c00f1af90c7e2998cb0863b003c674431b801e2e1a18ccdc9094d0c5e1158fd4862b12b42de8447001a42f2189c3c3087e12b4726430ba03e305a001c15100050c26294903a85fb08e45af42ef887a15f2176c40b0b3638b41f942e5825a06da16ec7eb05ba1f8a170c25d09b10b7684188b3102243620f7c2390b76097422490f51c2e380c42d88651c663f7c2fc81ef1f4a014c1b8872a85b71d6487042d7846e17fc41b83eb1a8d0b561548ba9095d0a8682382a1204d0b4e12a822b007e3b5a168c4490ad10b3601c840520a90b267c786eb0d2a09fa161c03f1075079e0338531088a1b5c3f587e30bfa2044406858b107e0fec21481e68573003c66b42b59fc239e2158c60f1a09022e263808a8227194408941d3886e074a097c64d025d044e0898814855b0f0459442a988161302150c3db16f50a56774852084fb075c041416d9a9a35240b68d3e81a303440c24279945a2ce451741c98392323a10dc6dd04362bbc3838a7484af095c13c8321062a291a13cca230616289212bca0514020c24503406980d200c210ac2570429055e82b815715fa294a138c385021509b632184a284b3086c82b425784ae0c3c7b14257947a0c6c52342298b1a2914186831f147908761c48d48843308645ca8165167d08660b3816118bd085e1938a8714fe2a0210aca2114460c1c51241ed82a241920f3c4950a15078e01d8c2683b743b405541058a72301a05cc043020a02e20b6c52b095a05b47d6415982b233a20e9c439087a2fca015c03b1851000e015886300062f7a0d6c3b9142d05be60f8f9e82bf121c1f24159801e33ca0a6c4c90ad611ac018414b81fe3e82090c2390c69047e115889a81eb355c70d40f3890a36b2075c5c903a500de2e1909c801f003c5b0803701d60ffc7b740eb99b603ac01b80f501e6186408ace251a0903d601b827b20fa2022079cae51946340a075c03720fa03ac12c83ed0f3903ae2018258818305f45e840b58a6e432201bccc1001e00dc5b04059816a00aa01bc037086e0ffc01e8f4c806f330401b8cda807f1d143c68586806f016401b8d05007e10dc6818ca315ca100c01a8f4c807f00fc0608bd115ca036602280cb8832016c48785af00fd03062dd8239086e015c432825d1d161d443ab8fc30fbe1d140d380c5116611540488b5d0d0e0a247ef86f70ca60302063c6a90ae6237201bccc100b200dc66d8089018e183c065804508323e441ef85850afe400a065cae5007e340a063c437018e02146518c7719fe40dc68140c795ca00fc06d4037806e2f42042c045083242aa040c5bd052a390201fc437080600d401f4037810a00dc66d8ca31a0602046604037810a003c5bf800f19462e8c7c8800f006e2dc2042c059010a031c3078cc6818f2b6c1198808810b016404080850c1e2baa050c53708aa1f948468b1b013f15bc0ac408b898a21647c84085806a100c21b87ab010a41e43f1827d1e65020621b857c80b3003c5b0403f847241e2007c03f01160f9c007880300b1003e00784031c8a00fc04583e70fe2016201fccff01160f9c0078059086e00fc0408bff1a06026411390b104d900fe007803f01030ffc66d403f801e0ff4447808b07ce016485880990b06091a01bc0570ade10dc0d640158fe231da007c037007e005400783e718ee3c643f881710896200c667814b018d005600a8cc0807f31dc040800f007e03d45d98ea5185e12e407a8803159a175c3f280848103003c63b8171100600fc2e880f5086e027c78c882f0fe2026c0198227159a020461785491d76152c050883308de1a6c0d387c716ba3e4c62640a182e2021c050408180ae174421b83c3010212e462780cb0ea1028675d80a101870a742a5403f807e00de0d88036807f003c63b87f1007d027e00a80c2807f31dc00a800f0896027c06c8d1d022a00fc3fd80f2807f0054663800f1006005482f8cc500ae313c3a787e301d600fc65d4115802a003c06c8d1d01ea1fec61d40d99e323adc6a7409f98ee036404f40f3a04a2f82075caf11df6187c2988d3481b3052c00781711006112c1f380c7883a282204fcc7701ea003c00a8c371d6e30c203cc17b1951005600a803787ce022c02c4015801e1fc400a800f0362132c07a8079006e0ad46124079886e00540078171100603d41e184530fca1f1c0d387e30b7a03cc738907309561a6c279854b15a6)))) (q (q (ReplayFast.packedGroup 6 0xd5c5b74003803601c401b805d21620c6c00d803700ba42c40388b850006327c599844300ae2e54651802d1731006e00d805100e20d12028ccbf0037000c03880371946032c00d80711ad9006e01b8ca30006327c20c805d21620bf400d80d9013e006e001805100ba05ac08d80370832328c02286310752153c0ef819b03420844418801b05490146001805d02d6046c01b8419008a022c07f85850b5e263400d802101ca11fc02840ff9f2200da06ccc0117fa03fc5dc8615157e300c8898742800700dc651807101b2000c08c8345065e0dcc007832119d6003c0a58cee823301c4001803701b2328c02e90b102322dbc5cc8b85172a2e5c5998b9b078612b416d4119806e036465f807119ce00dc651805d00062f3c85882fd02321d0c192809082331d3c4328362800701c418e8615006e02140388ca300ba42c408c8037010a01c4651805d1a5242c417e8d6d0006366208ccb9d16de2e645c28b95172e2ccc35083c308860de207fcbb918022ff41be8c0481970c841778354818f12c4050c7431fd1027e015816e8007365c0018bfa80bb00dc02280cb00e201741a2805d1a5101c601b80711df2046404f85a1208d027e206806107f20cfc81340718b5e411a02ec037054200dc651841900e218c4679805d013e200c3be890f16ca15bc10c800f17ea2edc5fb8b3102c209a204fc03700e2328c3188cf300ba292407f405d8de61064651800f00ba200c48783b10ade33b404f800f171e14146e3409fa1ea33ba02ec00f19461064022809f162a38bc447905b04ee04fc2d785850b5611bc096808304fa017436881d50e4e1b941bf822902d9027e00783b1064234f40078b87001e027c1638d8703de000404881a71c0501c601b8ca3083218540638071043a0284401890f16ca08642b78615006e328c0078bf51662059c5fc40a199461b3c10c84191946028458a888f181616bc09082f5010609f41c4839103aa2ad210ec071018e00dc717877d01ff0864050cca3166a003c5fa809f17e101c60638615006e328c0388419001e03fc0508803076234f4487856f10060c6c0078cf11afa059e00786a30bbe20dc36f833b184d028601b8ca300e2185407f800f0832059c6a98d4f1a96310469f8faf0142163c5bb41678c2a00dc651800f02ce35f420c8ca3046e292415340ff801e10646518e2f0efa0ec407f84190efa328c717800f07620a9c10e8d931b0a412c1af8fdc843b10643be8ca31c5e003c1d882ef054d059e0078d79013e35f2063cbfb006e1064651821d018e200c487856f17262d946a4861519f200ac047874b10e20a6c2ef40c7818e185401b8ca3149200dc651824f1729031e01b821d1a92059c20c8ca3008a08ac063421d843a352401b8e2f0c2a2e741c88ca317321df416b8b94843b00dc651877d045638bc6a48419008a0874063c0910e92382c3a588711b2e031c6cd4219801e2f8a0b3c13f162a0862063c16721020f8c06342a7801e2e441c28b8c849f35241d386cf1732093c3548a2e82b30cf419d40ff9a7e354c0508d4e806f330407f8803006e2d6c0ac836b006e2f2c01b82a706d2183c6b382ef17950a9e66c803782b203fc401836b006e2d820f6c46109d900de0f6803d00da0a9c15b861f1f3e1d2c3a288110fca0c5c5eb8bd908760b4c58b8036862f00f47cf87430e9e1d2c459822b087a094c43383171f620a247ef8d1b00aa014c1c590ac856f0a9c0f6803d02b203fc4019023049218c4047874b10e21cc4191832d056e2f5c5e48b5d05a60c3477f432d807a219c8498d168647155420981731e9e0ea4360907b1f7e11841ac835d0b4a16643378e430e4d0a9e77e815883db05641b58159073a0f9c22641e98f4e128c018864503d103fe07f81590082104c1d98f3881ff03fc1b58cf3057203fc1b58cf306e603fc1b580ff193e01dc3078cf303da2a141d2861f054e0dbc5d68b4507362e2a153cb8f17562d1c1ff83f683db03fc64f8cf3007a07b20a5c43d1f5a12b488087e281ff03fc5bf80ff17d2052c07f8368829703fc5f480ff0c1e33cc1778d6681ff03fc5cf82a701fe052a163cd851f0e07be3a1874f0e96204445981ef1b090a9e01e8cf3001e03fc3078efd17e2424c6c2414b86ce36da07fcb6101fe187c67983a3029614dc1538bb308e6061a153c43d0659052e1d18cf306ea0d9207fccf3007a0f040a582a71dfa302c6068239011e10ec3a587431e2221c407f42a782960cbc679414b99e610f41d183231dfa104c318814b075230ac7d78ab71e1614a4295856f09160e5c83d8fbf093a127c2d2859d0b321ac439386e10dca191c16382a70ce10e5e6de833d1b75052e0a58d02864710f40078de3072e379c3a48e0b19e218541da84b3163e0c8c4338d90876b003c61343a399e60c741d18413076716a47df41ed83da34021d8c74d1a9e08e45bb43a7846e33e21d2c05b0086046c7ed43a38086046c879433d8e960cf43a1439d9b3a219c5fd42fd85fa33e21cdc3ff1f4d0e5e21e800f0a6e3ebc6134393884e21921c4c53706e50e16022800f171202dc1c290ab171d0e1600780a1087a2cc21bec37d157e11bc3a58fa910e215bc595437d82c61a8455f80f90e9210a485c4379895a12c44168e7086ef08845f24375974e183c64f8c0f1a6a00fc6e24355801e327c5f7414b8472) (q (ReplayFast.packedGroup 6 0x2044f989f11ece0c44187813b0fc5033e31580d518ee3bcc1288f191f8a3d6c1138d05080a03640678d4d1b7610ec1e08b070b7620b48388d0081b3354c68c843b078216ec06c8d1481ab3a9463b40cf83ce3b8a04dcbd1013603440698007019e227c2028dcd009e10146b08c2e819f026c06880d3019e08f463b8e2f1856333c09b8d00819f3d6c63b409b97a2001c06980d1019e026c12080dc819f001c06980d101aa039411e809b1a0a033c04380ed097e00e42028177022e14a42a38f7d038e0434521900101cd039600380d301a2026c072401380263332072c0d3000e03766ac80cf98ee005405f409b9d6e3c640b88ebb0a92026c2a5846f044e1a6c7c987cd0f8e21c406e80cf17ae2d745ea40cf82e2152c75d8087053a033c07740dd807210f41a140d989723c4a06ac43b080a3b8c3f1874f009e0cdc05f8ee714f203c416c826504c62792069c6231a0618640038cff080a34141e0908881a3001c20280f6819f021c14285cb02e23aec2a4854b1c320a7424e81f0819701243f7820c817722dc205801700420f7c08482ec800f001c66040a382e64132003c00715c9026613085bb087a3b8c77387e50fc6002c3c6874f0e66089409980a4800f1864003402d850e028a009c145031a3a5c4078750800f0c740038013005a336a00ac1111855004e0038013002a336c1b98099001e2fbc3f88c770176003c024817721ee33b204cc00f17de003c6bf87f118ee026405dc75b0769026644b8a931ab20ff42b78227183500560038013002a336a034c04702d1005600a8df51f9201a404c875b1855026602780490416225c0bb83fd21ee1edc6b08d1080d301244178208802b01a467f801517a2013c7868d0080d30124043840b111e416c2b7806919fe082c3db84bf08f6318442c8693199e0264118843b1b8e3c9c41685290a7a1d3c75c818914f218ac607409998d61d6c6064069802a31e4205888f0b0a15fc82d85d10092021c8588068800f186400340858fea2de2003ccdb063a02140098cff000e022416a809914fa2e8c3158dc1006a32c46348dc302aa0372003c00719fd027e7b883fd096a03a2003c5d1013202241548c610b72102c54a858b013e341401a85d1089610ec0038c7b120239e43a5874510221f942fb8fa10dee18ac65a409f974a112c0038b528133102c54a859901120aa46308f711dd2210415f826d0b9d023e3a5874510221f9426c83411dc502161798bd1022a2d82040c31f1b7501ae04c8b13048d004e6608ae519b61e7418e806b002600b655180988027336c3ce806b063a00b4225831d00d602041f3801300d60c7404f853908960c74035808501020494265808e813f0204104408f8f8605fc50689eb0ac21894017408588960c74035808107ce004c18e806b0102021429b85391962189465a4085863a01ac04280891a06132c11f80eb0176032c237847f0956398c83485810d360ff409e8ee28027001c0098b52810b0c74035808100ce213c0ed8107010902067748841057e17cc04284a30c8a190c427814f011202042e885cf04fd020677488410102213c0c4843b092a023c3118dbb18d214ac60e408f8c462e8a040c2bd057e019c0448085009607a2016c08f0896001c4278189010200b2042c40b1ee1020603384cb08963ba44208b3707560bec0428d4d066202040c2809e810b3eb43f587e3102220340748495010902067748d4d06620202016cccf005a2d4a047c08f019e213c0c48623174632c40df8c68819f023c03380890996012c0c1877908161fbc54a8d4f0b3a06d4427834b1b5607e401883df01aa09345418217075a1b3a065c0eb0176073c243408f80ce2cdc17d88410756132c0478875030a333c04fca07140a0c1c18682a2811f023c0a98cce811f2104265844b199e020608e8067166e0bec1d582bd1dd2012c427806701120204047803103f2381a047c0d101a60854114824d0bde2af2040ca0504ae0794503824d0ab20c3450885e70d5a053413f406b863a0204035808f21622f0c21d8fd30fca3b2c29c909908de102c82d408f810201ac21d809917fe089c1bb8bd480d70204043831d0be601ac205888f20b616142bf808f04d61744265812d091a173c2318f74811f01ac047804f0996112c7f6408f8816223c2bf858520b617440248087099601a67178069199d01ae6ad8d0280d30acc09681b7091a1b44180806b08ca08a42b3839f075601a2040c2f3063a0f9c5b080138b7610ec01a82331d66240405b874b0e861d14353869d10e2204439887e508aa3eb40408013078e0f1410f90590f721f6c12f886f104e1a242c985f6811704446284085887214ac2864075979a10dc1bb40718816223c2bf905b010e0fcc17680ed036d01761188051887a0882016c5bb11b900ae02d8293061601ea00dc05b011238ec7668ca900ea09cc6b882ff03ee033a001c03700ba328c20c80710006243c2c2857f003618c40158345006e017403880031946106448785850afe006c3188d2900571064487857f008a0f7c23d802d010a225c0b98ca3216200ac0e9800f011601445988fbd171901460288cec811714a4881405183c63c42016c1730d6e152a015d0b116be00ac6518d9a8057106444b802b194642c417e890f0ade367c047401b8f6607ea001c071006e0174858801b0006) (ReplayFast.packedGroup 6 0xc618e800700c2104c00584bf20f6272c0fc8b61010e010413f80310bc602fa013c01d00923312010c2b10015004e0098021007a007421e802704ce050c83240278c4a002a00ecc770016007422580070c4600da005cd03000e112c00987f317a2001c18e800b1dfa0452005c0210896001c0018b61004e013463b800f00a21fcc0058fab0fc60174003844b0fe60f046d78bd280a3003c028405d9cba2f5a028c01d000e2f2c8548cd6809b2d84010804c804f002c21e8021000e003c0138fab0fc61d3c0248e6f1d2632f2024c1931e85009e00380210896022a005c00b1a0100865b080070082140418e400b80a2112c005802700ee001c024805d00d214e403880611dfa104c4e5858b059600846064071801e0b2c5f7406980920174028844b0016009c03b800700d2018477e84131396162c6038db7045a0212034c00f013601d202ec04900a2112c005802700ee1f3c1a28bdd000e104c03089cb0b163a4c7d087eb1022098426c404980a20172013c44b000e000c03c80710092016c0138c7700d2010471e8e9f03461cfc0c4814704220ff403d887b021a0712034c01d001e001c5be8efd08262e0c54a843b1f42162c853402780f201242258007000601c400e8b6b2152347c01384b3078610dc2de8e988093112c003800300e20074040804900d2018420989cb0b163ef4194802188760082024c007003a2cbc05b843d1dfa0ce422a8049170502062258007000601c400e800f1a3e018477e8413139634942c58fa10fd6204406b4075a14a2fc2034c00f003a0caa02ec44b0116001a028c00716c2010428080130016014463b805d1b2a020202ec007008214041b9405196c2004c04c8007008214046ca800700823edc667850102fa0174034822700a201d202ec00700823edc6678d6b00ba02544028e29183230aa02ec6a9015a01740b2838c812b001c0208fb7199e0254315813f09be341a056c227044102660038b6100821404005837280bb001c036805d019902062a6808080f300746b14071803a2dca009c01d19b5002e0058013009b001c03c81eb000d002e00580b5000e004c0438041041632a4709813f044e31dc0408efd050a16e400780711a79004e003800b1dfa0c6a005c0b500162d842258013009a01dc0038041010e12fc664837100c209fc606841320f63efc2cc81f90b9e00c414780bf048e05ec19a84f0809b00746b44013802601e4003401380260c746608c77009a112c199404d8b76001c2098fbf0b163742009c01d000e02ec85484131f7e162c00980e1009a2fa4042c43b04ba0b84421881107d61d643f582891c6606e422a404d803a323a009c01d1975002e003800b16c20104105400b800e002c00980410a01004e5d2800702fa333c59a823104c2004c41680850c562e9a009c74f1c2202b47a8400b816a31dc003817d063601047098ca9044e04fc009800f0b7a2fdc21e800b05ee3512009c0070082001c107817d001e02641fe807f009a2f3421d8012813302645e640bb803a0ae205bc01d064d02d6003880316c1026e1ff8d788117000c63b40818182001a038c43d011501ae02d80ab034a386c6b8903104e50076007801d19d1012605b82dc8043429c7d0401d8542001e572800700422d82003c09b063a0074040800704f6032a00ec31d003a01c404d401d81360c740408007003a1744024840b07c216142bf83df010e09ec035808f825a12342e7846304fd008618e801d0102001c04d8021011e29c43a58871047200d42258d0505da2c1405d856f0bb2108c78886150a59023e04780d280430204003808f003a026c06982391a0a02d445b8021002e102c14283e10b723a1205ac239006a035430a8cff016a341a06acc0708fa185460740d38102001c00e8a710e861d3c5888bd0811f023c04d88511a09023e00e80670102001c5388da7011d007618e801d15c9033e16180ce803b340c040800701a6035404d827b0c1e09d420587ef0b0612bc00e90fd090204043238c8d0d66187c2f8822717a2094c0278a37214601bc06e40d58136356c06a40dd947227bc2bc8f3b21d2206c5198d891475036612a8c0c81a3095406840d581361cb4257846f0c3e341c5b08cff185614dc0c340d39a06026c2058081000e09ec30781f481a3005463e40cf8876033c08f40bf9ab2040a04dccdb01032b940698081080a429404d800f1afa026c06880390102034c6e08f411f2610141eb8659009e10f42cd8337017e114c0ff87e30b221d3c52f8f5114f216c412d80f1025e29ba069c0810136112c13d833281a32b94225808104f6026c03b886d17a1033e1fe8a408137026c572409fa142070a04dc2b1010200e420285d1078210ec77182cd1e0e1f943f588110cb2170c04d845f0fb1026e12a85bf0fb217ec2fc86870ac62f1a045c2f70017063409c87511d2e002c004813504450206660844b000e034c04d80d10102227c20283d10116034c04d828d01a1022e63b800f083a049404589f68103188c78c8fc5113e033c0d8809f01aa019c560884f03560afc155810705f6020204fc1b1024a34140d8806715820bec04f8d4f005e0bdc4f9409f887613dc4278039080a027c78380150a2a14744fb89f313f227fc2d8867513f503566198d8b1b79020621d809f1a9e3bcc4278067158206ac07e8251005e))) (q (q (ReplayFast.packedGroup 6 0xc06680bb019a00dc000c0011b6900de06680c5019a3a8475f401380020332001c05d0c5a000c05b803b006e219c009403b998200fc01d8003007a02dc1158f9f222a094c3a587431afe1cc43a790c71966081c10f8423031a029201fc867000500ee00180b7003a31ac4338c36803308cc03a4003819a00ec00e8003007e34bc0098d21186e320476780191a5a3cb40538d30800700ec00e800301aa18840268e1721ea07f42b79045188e046c20d8082809b359c59d8dba8077007427b805d0076348461b8417208a065c767856f08de34b406384ad016a2b5c693901d0172017c02686211a61013605b8d33003a30dc656882d216a028469a8ccf0aae0e8411a403b80ba00fc0134021806a013c00e873b0ea20db2002cae5000a425c06640059ff200ec0108cdb000a3abc029804c807700ec6804053806a2aac00d403b8076033467f84490b8602fc5e0403b87a20334224809d007600fc697808d00a632bc7f580c2811b00ec066803f1a5e189c026403b819a00fc0ca8021019a17cc01d8751056a0234667809b00ba188400080c081371f1c11380cf013618b41cc409b8aa61704237809b0ade06ca067c013033a188c038408d845e0332010cc2b003b017431080b7004200740aa8ff921762a6a00ecae5016e341402e862d0c42007202ac62100b90076046805d000234c4433801d00a903160008cb0811b0234010c02118ed02ee0008b20811b0174316808c814316ec11d85dc811b33046748155182101a6316805c80af000403840218042017202ac0b71ace01a46b440539b7606746b2403b94f22aec2248dbc804300ec0a4808d0e8600843a78bc1004f185c682402180ba188402e8053016e015c01080cf164635a420b8b3b032e009c02a8dbd08de40746bf85091a6636dc11c8163095a296c70684fd06c1014e0678b211ace105c0294057819e028402b8b208143033c0508aff02b22bcc20a8509017502862dd803b0c5a106c2848069208a009c2b790f501aa34b4693902f02c60282034c1591a410086316802080af359c0138d7d167636ec13081491bbd015602a861d1b81015605b8d69208a15bc0a488488043034c1fe80cf007614240108053016e36dc6998d691f0e2cec3a183151b79014e2848db51ace2cec0cb845b1b7611bc1844021819e0ff4069850900a636d46b38d3100420e4c6be4053819e00ec0298d2d1a4203540b18021095a0314693405384ba3e1c11c90ff0e961d0c02a805300ae22cc3a780691fbe0a247198ed50fad03566908b3b1a5d034e1fe85090176034c590815915e502ee58e862f01a62c842dd80bb1649034e05b8b22819f033406788671981033e0ce82f2819b02dc68240cb8ba21d9c8688db8818f3204696815d1a5d03161e18443018d030e0a18b2c818332c42158dba817f1d641e08af8817708cc07c40b78c2e0172056c041195202b40eb8f14816b009c0014021808a431c01083f4816729a455c404b8c360a04025851f1bfa118423640af84f628642a880af035902b62088b5680b309ec12580591449012e2a284bf115e3f62016c5cd0b96057a002c04b2051000622482611c6a08cc00280010059029e1308e35046600146f58fe2813740cc0798f1c804310247c1802107c1026673f87511d2d02560ec801a80b309ec5b2400b80162d8402c8ae500ba18b46608b110eae22cc12e86291a0e0e54144822d010f18846814059836217cc02e8ec1083632a43168f89027e3fac0d4805904ba021a02cc89f186e34bc02c8d26811709d418281b1031a28543dd8a34810f09d450a400b99fe002c63b4085992a01ce2008c8e803b41142d08fc08017002c1fe850900b9002e0058b6100ba2f447ad822702e2025c01985530892007412e8ae5009e2c443a9802900e604340ee81e503120e1c7f24081881e1422003c007217d01ee0038b9880f3001c29f4075800e34aa038c0071b3501a6003840680c3001c62f405d800e33ca028c00719b101360038cf68093001c67e4037800e33ea018c00716dd002e401800b166a413c4018b87083618843168f890c52200c5b88ba317422e9c12e85bb107e20ec41e8843018a1f543ac8f170a06029a015c00715c5009e59d81c0804339ac172401d9982154c0b88f5b010e3c6475b862f052e07940f0907f1c6206bc0618eba8037001c6cb4013800e34a2007c0071725002e0038b9310063282003c021000e009c00580cf0639002e0098bd0800f112c005860f000e00740be8003001e2d84020876f1952006c81e802b18ee23042ad803114a2187c05740318016001c3b78227008240f40be90a91a3a349c0ad8d2c801f001c00e817d001600c45b080412152315c660800f006d00c62258007003a05f4045401d8026007402881050876001c0268bdd001e3e845f787eb00c2104c4088c58803b004c005800700a200c4026801d0082315c5ee8be5181202cc7d54031800e017420980611396162c0058051009a00c425f843b0026183c00e80870082315c13f85b901b201245f2405d801e004c5f740518026001c225804d00062f0a026c00b0026001c78d8b34809342145df403796d23332013c027198100c60098bdc804f001c00980c0803b2cd4009c021002600744308cfe8027004c013803f1981009e00e8031004e04c46804027802600746628f01004d) (ReplayFast.packedGroup 6 0x8206cc3190001035e0168284813f027c00040d580d238aa069c02d0591033e0ed8000819b01a416740c780d235c2062c02d053d030e0348c628183403c00040bf8532000205dc069101502e607e8000816f2a5400040b595820002059c06906f502c60d1800080ef00040348076815b3bcc00040ab80d23f9a054c0b1000101960328000814f00b413f40a580d209ca04ac0a90001023e03483b8811701a41dd407b80d20912033c069048d016e02d800080af2d3c00040458156000201ace1b0001003e03380008013003c5b0800900ae160c68140098c2e0022015c15503950026004804515ca015c2b7802b1a09002603480090c5234d2004c0690012185c6994009801201a402b85831a610026034800f16e216ec20a80570ade00d404a8897001201ec3a5887121b901ee0348893184100d603480570b0600240228ae50ade01ec01a8ebd0e9621c485a8d3080f701a40078b7080e327d4525806f1439003e0168b15082a015c22d85850b06416c27386170afe023a004cc77001e00040348c77000e0114572800900ae15bc20a850900e201ec4298b8717422e8c5b88313173d01ee000807118ee001c20a845b0aae015c284804515ca00242d08a95170e2e845d18ba7174a022c5cf40718b06015a022c41700890026034805700f60f0c20a858300e2320469880070c52142469786171a6a34b46998e1f001101c602b8583082a15bc30b862900e21424681823914e200ac3a58dc5213636da038c071196101ee000806900ae160c20a856f0c2e168454a8d271afe00ac6be4057800210541ee862910ee005c70d861700ae00040348ac11ae201ea02bc00100d2015c3c9401f800200b400f4099800201a404c4031991232dc0188cb88147326c64b80311909028603482bd05820eea046d0610c8231da027c02d000209c40278b4e801f01a4007407b80f616da044c069049101ee5608912808b000402281d080e300ac659406b995a3242001c02d0a8a12fc001406381661bf455840618d4a1a846a740418c2e18b4000805519fe001c031818100822b94314812500d6384c00b8ac101ea0af4030406b800e01040928ae506a60d1c0388d0700f601ac63b407b93fa27d41ca86a1196101c609283511a6a432c698406b813a1dfc01740418002001c020806a80c700040d18007012e32a400b8ae5158203d415e81230c5201860038d07077631dc6608395009700544fa4049800e31da00cc001005a068c7c48545097e103c31480030032129200ec02d0c860072016c089000100ae11c844e804b0ff4294845a8047151425f804a803f2b041418e1a803718ec8674007800e000200ccdfd03d9001e02e8295033e153c77481a320c6001c7b983831d8d001e0cf901b20c6001c139862f00b9001e50f8023000e003e02a8a48800f01840078019052a001a00ccead00c6019c0cf88731d8a0232007c07b001e327c756801700c2008c03d860f003e287c00c808904fe34ec015802d0ade012473c874b0036426c038401f898a10c400f80231d5a009400b885907ca121c2cb856c811b153c3714023804601ee30d829480c320d42a48089052212fc756806300ce067c2528e810c7e028c3c584ec800f001c02480db001e006c350808c800f001c0a4815100c1008e50f860f00f5006600c802280f3133c27d8203102601e204ece0f1969023e048808e8137019c4278f711582041c0934099858a018c07a40919626011c3168594811b08cc1d78e40809b1bb40d2804c811712b4656800880f701dc028403185ee00c203ac1e5069213d202fc06d0249015e15e80f480a71e1405481da809f0e0c085404d87062d3a01fc0f500c606ac7eb403b961a304a00cc22b003100de2978da103220d6a018c5bd0bfe12cc361400180022f42011c031045a01ea008c6d7088a14d4287400b8046005c0714005881e07d2001c00504fd000605b80030002027467f800b1a09001610980210a3d000e05b8d0500d200440a38449000a000c01b803b1a622bcc02782d108e21d4461b876917622b54667403b802200ec1c7825d0be60274045403b800a0044259818d1c661d443b48e8d00760abc667403b8022000c6814037802206346608e330ea21e34002876f044e12cc0a387691d850086263869304fd007632285cf03e5004600880551a050046066800518ee004c259801d00220664884401198ee004c00884b3003a1124002805d09962bec3b780ad0c52089c69e80cb1db5007612e827b0b76112405b809d16221d443ec8275111500460098c77161e20b43a78b1100ba00148898010802701743168cc080232b940568ce8801b0f041e18c8a8013200441690b520561b4a002c00116c1000e002800d0892000c002c4b30b76112404c90e100121dc4860400380221d52000c05d0c42000400980710c5a34c2000c0cd0892000c00e825d000a08e44268ad1000a033487a856f00022a4c066844904ba08e4426827b00062bfc01d9104800b01c400280cd000239944338d66800b00746344001819a015c0668001006e00fc001800503620334224804d006a11a43a2802107fa3f3a026c003000a2c840ce8aff082a3f3a01fc003007e01345908af3007608e40a88090809b00fc0668035002634c45618b10807f03340018b1d1b6a3794696403b819a000c19e8af2806f)) (q (ReplayFast.packedGroup 6 0x46379804e8007004437980190006013a00cc0010f86000402e80090916281c50580bb072a0722008c00100ba0024245801106a60d3c00c8c2b0f863d845038a130e361bf450740198002017400486f3003202ec0e483950436281c5288909037a27d200cc00100ba00242458a67149a1bfc532401180021bcc008855d002b005452b8a550dee294200ac01514ee1c1453640158df21bfc53540118002000c3e18a13140e1be4508400f800a1bcc047801d06920bac008800f00021bcc2ae808c801b090c006400f80021bcc02e800500220074175808f069202ac72d800f00821f0a007c0010de60014055808f0692007417582e90022396c06080c301422c4c005800f20c23fbc0008b490a762d8a007c0450a22018c044400580ba00545188005144a1be437f86fd145e28ac51685b30e3611640074005802a28c4002805d0de6007400d82e905d6003c51686fb08b228aa00ac6f30023001c027400f93da286c513806f0105001e01086e9018a182428d8056800b1bcc0038005009e28c2002c00100ba005c003800919be185c36b8ce280070004003817e8003004402a800500ba000409f803f004a00e401a8013004e05ec0bc8b611a821d1c014875d001e370c6368031047235cc40b8617081e11bc6df8003005611b424e86b6801f009401f80110026000409f802702f62d846a0874905f21d1c3ae80290e9622cc0bc8305072a003c11c802d040207fc00a8039040a070c04f818b031e31440648e491ae619746d2400f802600fc1ca80250022000409f802702f62d846a0874905f21d1c3ae802902f200d401c805d000a0154017801918d208140e185351ae635f40c48dbb08de003c0548fcb1fb1009e02a8013004e00d4002808f007e033402c40358c520172018c09d040a3602015c599016d00666348cb10056370a000c05d000a004401a80b902560af415d80310032185c0004031806200d40088005017204ac17182bb01c60c0a018c0350022001402f889f006100d601a803b006e280401e803f800a31da01ec01100ba00140dd81bd144a28ac060855101160bac16f8a2d0226288201dc9ed006f01540264035804e00c602a8088804f0154006400580aa0014012c06919b50016002807680230154008806900a10046008805d00b602d403e80d30c2e037406380830086433200fc0fb00450076060808a8037030405f401181a61422002c0170a12034c31080050026005c28483fd0aa6001c006804d16c239e4044874b0c2e103c31485b10e5e21c468280d9009e004473a4005878200145b0804d1cf21d0c30b80071b7641d46e04017810e174400b8cff02a200f467f80130472024c3a183c1000e340470f8026802f00145b040118d3628ac5188a2904f201e2006c05d000b185c0128c770c5201d40098025000a011c04c8017006a038403680b50116012c1ca8d06800b01d400980050036384c04b80251a06004400680d716260d1c1a980410efe18a46df803718690046009889f0c5205ec02f808f019a27d40688a34801b18a400d8025000a0034009808f019a28d412a8db6801b2c4c02086291a12343468780111859001600d8057031201d40128009003a00140068b1318f231c4200803a801b025c09f801d0c520032002c025000a31ca00ece1300a6025a00dce13012e026403a8005004a0024070801d00ca02cc06a80a50706007c22d86290a5207340338031113e05ec270806d014e006c33e8c9500e600fc6a9809d05ee29ea018c0671c26025c00f845b039a14a4314813f00ea00140128d0300120034589804118fe31e425986a109b600c44008c8b19323e2c64e403189b62984400840100d500360128009000a0034681804d0062028c2208c791bd2423a033ce13012e007c22d81cd0c52007403280a50706035404a80e1013201d400280251a06019c2ae804102ea03340658a5480cf004c22d85290c52132c44f8f8902f6139c057806d01b2033452689f514aa295c52786550222043c7bc405382f6019a00fc01d00ca02941c180d51c26025c033835308b218a42d882591a0d00760708099004a0114029801d003e024405e407580b601f40cc80d3016a185c063807e804b0094019c00919b500960028025000e3402012cd030b7a00cc674843f19fe40bc4008e2f0b7a30ac156802504dd00ce71780071a06002406d817b105e14240408f5b002e00cc0cc83fd0c2e01d423780ad014e12ac66d83c107aa1f1425880df087e315206fcceb195a344a06bc0671c2501d601a80df0132038406b80cf0aa601d2026c013045a340a011c2f10255006600380b102560af400c800f009a037200cc0230c420062071c2e90255038615e82bb014901f602d80348087016c0218045006a01fc1c0807c80db01b409140d780da04a203ec07d15c901fe03f8ae48107020c57240d388362b92021c04315c9016e02d8ae4815f06c405740238c1e008a010c02101a503260a080c88123024402e40058c2e001203ec05b00f901fe02d807e817f0b9c04540ad803611e4247404d815a180c06b402180420132034c00900b9018e05f80dc80a301dc028403f94c62abc031402d94e238548434023805a008a000c069007e000204dc09b0001014e0348053000101360268000800b01a4002800081bb01a407a800081b701a44424021805a) (ReplayFast.packedGroup 3 0x1a8d07006e0004001805d002e00ca001c001000a1bcc0078003001a39a4000805d002a01043798007001602c4006801102ae008c0ab801300ba11642d98009072a01c2004c05d0012116404d8085000201745308621196201843518c8680170034379800a802b000400686f30aba013c005c00b0029000e002800300f5002e0008e68800700040078005060a000c0058011002601241ca8b611fde0064503834d147d00660078013072a2a6c3a588b305160a240fe82510fba015c529801f0b6201c2008c05d01a6010a005c00300220004379855d043600544848c5b1bfe0d4c15f800b019d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25572 : (runProg 6 (evenMask 217) (s25572,get4 s25572 0) p25572).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1049 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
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
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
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
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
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
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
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
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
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
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 43] [24] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 43] [58] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [58] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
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
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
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
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h18 h21 h38 h44 h72 h77 h82 h85 h102 h103 h108 h116 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6373 u18 18) u44 44) u82 82) u108 108)
  have u89 := (R (R (R (R Z6374 u18 18) u44 44) u82 82) u108 108)
  have u59 := (R (R (R (R Z6375 u18 18) u44 44) u82 82) u108 108)
  have u123 := (R (R (R (R Z6376 u18 18) u44 44) u82 82) u108 108)
  have u13 := (R (R (R (R (R Z7313 u18 18) u44 44) u77 77) u82 82) u108 108)
  have u5 := (R u37 (R u13 (R u1 Z212 1) 13) 37)
  have good : Claims4 f s25572 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3742,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1006,(R (R Z4753 u8 8) u72 72),Z1006,Z1006⟩,⟨Z1822,Z7149,Z1822,Z1822⟩,(R u120 Z2834 120)⟩,⟨⟨Z191,(R (R Z3984 u8 8) u72 72),Z191,Z191⟩,⟨Z1206,Z5090,Z1206,Z1206⟩,⟨Z2160,(R (R Z7427 u44 44) u108 108),Z2160,Z2160⟩,(R u57 Z3106 57)⟩,⟨⟨(R u91 Z550 91),Z4210,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R (R (R Z1498 u77 77) u85 85) u89 89),Z6843,(R (R (R Z1498 u77 77) u85 85) u89 89),(R (R (R Z1498 u77 77) u85 85) u89 89)⟩,⟨Z2394,(R (R (R (R Z7547 u18 18) u44 44) u82 82) u108 108),Z2394,Z2394⟩,Z3276⟩,⟨⟨(R Z720 u77 77),Z4504,(R Z720 u77 77),(R Z720 u77 77)⟩,⟨(R u91 Z1596 91),Z6995,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2573,(R (R Z7781 u44 44) u108 108),Z2573,Z2573⟩,Z3475⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3784,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u21 (R Z1066 u5 5) 21),(R (R Z4800 u8 8) u72 72),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u37 Z1879 37),(R (R Z7203 u18 18) u82 82),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u120 (R u116 Z2897 116) 120)⟩,⟨⟨(R (R Z322 u5 5) u8 8),(R (R Z4016 u8 8) u72 72),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R Z1330 u25 25),Z5462,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R (R Z2217 u108 108) u123 123),(R (R Z7461 u44 44) u108 108),(R (R Z2217 u108 108) u123 123),(R (R Z2217 u108 108) u123 123)⟩,Z3172⟩,⟨⟨Z608,Z4272,Z608,Z608⟩,⟨Z1514,(R (R Z6866 u44 44) u108 108),Z1514,Z1514⟩,⟨(R Z2430 u103 103),(R (R Z7645 u44 44) u108 108),(R Z2430 u103 103),(R Z2430 u103 103)⟩,(R u120 Z3305 120)⟩,⟨⟨Z760,Z4560,Z760,Z760⟩,⟨Z1642,(R (R Z7017 u44 44) u108 108),Z1642,Z1642⟩,⟨(R u120 (R u116 Z2674 116) 120),Z7803,(R u120 (R u116 Z2674 116) 120),(R u120 (R u116 Z2674 116) 120)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3824,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1137,(R (R Z4831 u8 8) u72 72),Z1137,Z1137⟩,⟨(R u37 Z1970 37),Z7239,(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u121 Z2939 121)⟩,⟨⟨Z471,Z4054,Z471,Z471⟩,⟨(R u91 Z1387 91),(R (R Z6724 u44 44) u108 108),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2307 101),(R (R (R (R Z7505 u18 18) u44 44) u82 82) u108 108),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3200⟩,⟨⟨(R u13 Z672 13),Z4344,(R u13 Z672 13),(R u13 Z672 13)⟩,⟨Z1537,(R (R Z6910 u44 44) u108 108),Z1537,Z1537⟩,⟨(R Z2458 u44 44),Z7700,(R Z2458 u44 44),(R Z2458 u44 44)⟩,Z3359⟩,⟨⟨Z796,Z4640,Z796,Z796⟩,⟨(R u37 (R u1 Z1666 1) 37),Z7074,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u37 Z2714 37),(R (R Z7830 u44 44) u108 108),(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3866,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u21 Z1164 21),(R (R Z4866 u8 8) u72 72),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u121 Z2093 121),Z7269,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z2974 121)⟩,⟨⟨Z504,Z4132,Z504,Z504⟩,⟨(R u91 Z1422 91),(R (R Z6797 u18 18) u82 82),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2359,(R (R Z7528 u18 18) u82 82),Z2359,Z2359⟩,Z3240⟩,⟨⟨Z688,Z4420,Z688,Z688⟩,⟨(R u27 Z1554 27),(R (R (R (R Z6952 u18 18) u44 44) u82 82) u108 108),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2487 u108 108),Z7747,(R Z2487 u108 108),(R Z2487 u108 108)⟩,Z3432⟩,⟨⟨(R Z827 u72 72),Z4708,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R Z1761 u102 102),Z7115,(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R u120 Z2781 120),Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3747,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1014 u52 52),(R (R Z4758 u8 8) u72 72),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1845,(R (R Z7153 u44 44) u108 108),Z1845,Z1845⟩,(R u120 Z2841 120)⟩,⟨⟨(R u101 (R u65 Z233 65) 101),(R (R Z3994 u8 8) u72 72),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R (R Z1225 u8 8) u56 56),Z5115,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R Z2164 u108 108),Z7442,(R Z2164 u108 108),(R Z2164 u108 108)⟩,(R u57 Z3118 57)⟩,⟨⟨(R u91 Z558 91),Z4226,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1502,Z6850,Z1502,Z1502⟩,⟨Z2402,(R (R Z7552 u18 18) u82 82),Z2402,Z2402⟩,(R Z3288 u56 56)⟩,⟨⟨Z724,Z4520,Z724,Z724⟩,⟨Z1608,Z7003,Z1608,Z1608⟩,⟨(R Z2592 u82 82),Z7786,(R Z2592 u82 82),(R Z2592 u82 82)⟩,Z3515⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3791,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u21 Z1097 21),(R (R Z4805 u8 8) u72 72),(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u37 Z1885 37),(R (R Z7207 u18 18) u82 82),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u120 (R u116 Z2902 116) 120)⟩,⟨⟨Z343,(R (R Z4024 u8 8) u72 72),Z343,Z343⟩,⟨Z1352,Z5587,Z1352,Z1352⟩,⟨(R Z2222 u123 123),Z7466,(R Z2222 u123 123),(R Z2222 u123 123)⟩,Z3178⟩,⟨⟨(R Z615 u108 108),Z4288,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1518,Z6881,Z1518,Z1518⟩,⟨Z2435,(R (R Z7660 u44 44) u108 108),Z2435,Z2435⟩,Z3317⟩,⟨⟨(R Z772 u77 77),Z4580,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨Z1648,Z7022,Z1648,Z1648⟩,⟨(R u120 (R u116 Z2680 116) 120),Z7810,(R u120 (R u116 Z2680 116) 120),(R u120 (R u116 Z2680 116) 120)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3835,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1144 u82 82) u85 85),(R (R Z4847 u8 8) u72 72),(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨(R u37 Z1974 37),Z7251,(R u37 Z1974 37),(R u37 Z1974 37)⟩,Z2946⟩,⟨⟨Z480,Z4072,Z480,Z480⟩,⟨Z1394,(R (R Z6741 u44 44) u108 108),Z1394,Z1394⟩,⟨(R Z2325 u77 77),(R (R Z7510 u18 18) u82 82),(R Z2325 u77 77),(R Z2325 u77 77)⟩,Z3204⟩,⟨⟨(R u13 Z676 13),Z4364,(R u13 Z676 13),(R u13 Z676 13)⟩,⟨Z1541,(R (R Z6932 u18 18) u82 82),Z1541,Z1541⟩,⟨Z2465,(R (R Z7705 u44 44) u108 108),Z2465,Z2465⟩,Z3376⟩,⟨⟨(R Z802 u8 8),Z4656,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z7084 u18 18) u82 82),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u101 Z2734 101),Z7852,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3879,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1182,(R (R Z4886 u8 8) u72 72),Z1182,Z1182⟩,⟨(R u121 Z2106 121),(R (R Z7275 u44 44) u108 108),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z2978 121)⟩,⟨⟨Z509,Z4148,Z509,Z509⟩,⟨(R u91 Z1426 91),(R (R Z6801 u18 18) u82 82),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2371,(R (R (R (R Z7532 u18 18) u44 44) u82 82) u108 108),Z2371,Z2371⟩,Z3257⟩,⟨⟨Z708,Z4436,Z708,Z708⟩,⟨(R u27 Z1565 27),(R (R Z6958 u18 18) u82 82),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u121 Z2529 121),(R (R Z7752 u44 44) u108 108),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3443⟩,⟨⟨(R (R (R Z878 u82 82) u85 85) u89 89),Z4732,(R (R (R Z878 u82 82) u85 85) u89 89),(R (R (R Z878 u82 82) u85 85) u89 89)⟩,⟨Z1773,(R (R Z7130 u44 44) u108 108),Z1773,Z1773⟩,(R u120 Z2790 120),Z3692⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3756,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u116 Z1035 116),(R (R Z4766 u8 8) u72 72),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1851,Z7162,Z1851,Z1851⟩,(R u120 Z2887 120)⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R (R Z4000 u8 8) u72 72),(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u120 Z1236 120),Z5136,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨Z2168,Z7451,Z2168,Z2168⟩,(R u121 Z3138 121)⟩,⟨⟨Z576,Z4244,Z576,Z576⟩,⟨Z1506,Z6855,Z1506,Z1506⟩,⟨Z2412,(R (R Z7558 u18 18) u82 82),Z2412,Z2412⟩,Z3294⟩,⟨⟨(R u13 Z728 13),Z4532,(R u13 Z728 13),(R u13 Z728 13)⟩,⟨Z1621,Z7008,Z1621,Z1621⟩,⟨(R (R Z2616 u52 52) u59 59),Z7794,(R (R Z2616 u52 52) u59 59),(R (R Z2616 u52 52) u59 59)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3813,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u21 Z1104 21),(R (R Z4812 u8 8) u72 72),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u101 Z1901 101),(R (R Z7212 u18 18) u82 82),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u120 Z2909 120)⟩,⟨⟨(R Z352 u103 103),(R (R Z4032 u8 8) u72 72),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R (R Z1357 u82 82) u89 89),Z5715,(R (R Z1357 u82 82) u89 89),(R (R Z1357 u82 82) u89 89)⟩,⟨(R u37 Z2284 37),(R (R Z7471 u44 44) u108 108),(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3188⟩,⟨⟨(R u13 Z628 13),Z4308,(R u13 Z628 13),(R u13 Z628 13)⟩,⟨Z1525,Z6892,Z1525,Z1525⟩,⟨Z2443,(R (R Z7670 u44 44) u108 108),Z2443,Z2443⟩,Z3326⟩,⟨⟨Z777,Z4596,Z777,Z777⟩,⟨Z1652,Z7038,Z1652,Z1652⟩,⟨(R u120 (R u116 Z2690 116) 120),Z7817,(R u120 (R u116 Z2690 116) 120),(R u120 (R u116 Z2690 116) 120)⟩,Z3578⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3841,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1148,(R (R Z4852 u8 8) u72 72),Z1148,Z1148⟩,⟨(R (R Z2033 u8 8) u38 38),(R (R Z7258 u44 44) u108 108),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,(R u57 Z2950 57)⟩,⟨⟨Z491,Z4088,Z491,Z491⟩,⟨(R u27 Z1398 27),(R (R Z6757 u44 44) u108 108),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2342,(R (R Z7516 u18 18) u82 82),Z2342,Z2342⟩,Z3209⟩,⟨⟨(R u13 Z680 13),Z4380,(R u13 Z680 13),(R u13 Z680 13)⟩,⟨Z1545,Z6938,Z1545,Z1545⟩,⟨Z2475,(R (R Z7716 u44 44) u108 108),Z2475,Z2475⟩,Z3384⟩,⟨⟨Z810,Z4670,Z810,Z810⟩,⟨Z1712,(R (R (R (R Z7088 u18 18) u44 44) u82 82) u108 108),Z1712,Z1712⟩,Z2753,Z3642⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3886,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R Z1195 u85 85),(R (R Z4896 u8 8) u72 72),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2134,(R (R Z7401 u18 18) u82 82),Z2134,Z2134⟩,Z2998⟩,⟨⟨(R u27 Z518 27),Z4164,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1430 91),Z6819,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2379 u102 102),(R (R Z7538 u18 18) u82 82),(R Z2379 u102 102),(R Z2379 u102 102)⟩,(R Z3262 u123 123)⟩,⟨⟨Z712,Z4452,Z712,Z712⟩,⟨(R u27 Z1572 27),(R (R Z6975 u44 44) u108 108),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2547,Z7771,Z2547,Z2547⟩,Z3449⟩,⟨⟨(R u27 Z954 27),(R (R Z4738 u8 8) u72 72),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1788,Z7139,Z1788,Z1788⟩,(R Z2804 u102 102),Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3775,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u21 Z1049 21),(R (R Z4777 u8 8) u72 72),(R u21 Z1049 21),(R u21 Z1049 21)⟩,⟨(R u116 Z1860 116),Z7194,(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u120 (R u116 Z2892 116) 120)⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R (R Z4008 u8 8) u72 72),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨(R u120 Z1245 120),Z5192,(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨(R (R Z2193 u44 44) u59 59),Z7456,(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,Z3155⟩,⟨⟨Z596,Z4256,Z596,Z596⟩,⟨Z1510,Z6860,Z1510,Z1510⟩,⟨Z2421,(R (R Z7565 u18 18) u82 82),Z2421,Z2421⟩,(R u120 Z3301 120)⟩,⟨⟨Z755,Z4548,Z755,Z755⟩,⟨Z1628,Z7013,Z1628,Z1628⟩,⟨(R u116 Z2623 116),(R (R Z7798 u44 44) u108 108),(R u116 Z2623 116),(R u116 Z2623 116)⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3818,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1111,(R (R Z4820 u8 8) u72 72),Z1111,Z1111⟩,⟨(R u37 Z1960 37),Z7232,(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩,⟨⟨(R u65 Z434 65),(R (R Z4044 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z5786,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨(R u37 (R u13 Z2291 13) 37),Z7486,(R u37 (R u13 Z2291 13) 37),(R u37 (R u13 Z2291 13) 37)⟩,Z3195⟩,⟨⟨(R u13 (R Z642 u5 5) 13),Z4324,(R u13 (R Z642 u5 5) 13),(R u13 (R Z642 u5 5) 13)⟩,⟨Z1529,Z6902,Z1529,Z1529⟩,⟨Z2450,(R (R Z7690 u44 44) u108 108),Z2450,Z2450⟩,Z3351⟩,⟨⟨Z787,Z4616,Z787,Z787⟩,⟨Z1656,Z7045,Z1656,Z1656⟩,⟨Z2700,(R (R Z7822 u44 44) u108 108),Z2700,Z2700⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3860,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1155,(R (R Z4859 u8 8) u72 72),Z1155,Z1155⟩,⟨(R u120 Z2054 120),Z7263,(R u120 Z2054 120),(R u120 Z2054 120)⟩,(R u57 Z2954 57)⟩,⟨⟨Z497,Z4112,Z497,Z497⟩,⟨(R u27 Z1402 27),Z6785,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R Z2351 u38 38),(R (R Z7523 u18 18) u82 82),(R Z2351 u38 38),(R Z2351 u38 38)⟩,(R Z3233 u59 59)⟩,⟨⟨Z684,Z4400,Z684,Z684⟩,⟨Z1550,(R (R Z6948 u18 18) u82 82),Z1550,Z1550⟩,⟨(R Z2482 u108 108),Z7739,(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3390⟩,⟨⟨Z819,Z4688,Z819,Z819⟩,⟨(R Z1737 u38 38),(R (R Z7094 u18 18) u82 82),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R (R Z2776 u38 38) u56 56),Z3661⟩⟩,⟨⟨⟨(R Z167 u8 8),(R (R Z3976 u8 8) u72 72),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1199,Z4906,Z1199,Z1199⟩,⟨(R Z2140 u44 44),(R (R Z7405 u18 18) u82 82),(R Z2140 u44 44),(R Z2140 u44 44)⟩,(R (R Z3075 u44 44) u59 59)⟩,⟨⟨(R u91 Z541 91),Z4188,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u13 Z1457 13),Z6830,(R u13 Z1457 13),(R u13 Z1457 13)⟩,⟨Z2385,(R (R Z7543 u18 18) u82 82),Z2385,Z2385⟩,Z3268⟩,⟨⟨Z716,Z4472,Z716,Z716⟩,⟨(R u91 Z1586 91),(R (R Z6985 u44 44) u108 108),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R (R Z2564 u18 18) u52 52),(R (R Z7776 u44 44) u108 108),(R (R Z2564 u18 18) u52 52),(R (R Z2564 u18 18) u52 52)⟩,Z3470⟩,⟨⟨(R u91 Z977 91),(R (R Z4744 u8 8) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1815,Z7144,Z1815,Z1815⟩,(R Z2829 u56 56),Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3743,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1011 u18 18) u52 52),(R (R Z4755 u8 8) u72 72),(R (R Z1011 u18 18) u52 52),(R (R Z1011 u18 18) u52 52)⟩,⟨Z1825,Z7150,Z1825,Z1825⟩,(R u120 Z2836 120)⟩,⟨⟨(R Z192 u72 72),(R (R Z3988 u8 8) u72 72),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1212,Z5091,Z1212,Z1212⟩,⟨Z2161,Z7431,Z2161,Z2161⟩,(R u57 Z3111 57)⟩,⟨⟨(R u91 Z554 91),Z4212,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R (R (R Z1499 u77 77) u85 85) u89 89),Z6845,(R (R (R Z1499 u77 77) u85 85) u89 89),(R (R (R Z1499 u77 77) u85 85) u89 89)⟩,⟨Z2395,(R (R (R (R Z7549 u18 18) u44 44) u82 82) u108 108),Z2395,Z2395⟩,Z3277⟩,⟨⟨(R Z721 u77 77),Z4508,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u91 Z1597 91),Z6999,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u116 Z2579 116),Z7782,(R u116 Z2579 116),(R u116 Z2579 116)⟩,Z3508⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3786,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u21 (R Z1067 u5 5) 21),(R (R Z4801 u8 8) u72 72),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u37 Z1880 37),(R (R Z7204 u18 18) u82 82),(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u120 (R u116 Z2898 116) 120)⟩,⟨⟨(R (R Z323 u5 5) u8 8),(R (R Z4018 u8 8) u72 72),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R (R Z1331 u18 18) u25 25),Z5463,(R (R Z1331 u18 18) u25 25),(R (R Z1331 u18 18) u25 25)⟩,⟨(R (R Z2219 u108 108) u123 123),Z7462,(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,Z3173⟩,⟨⟨Z612,Z4276,Z612,Z612⟩,⟨Z1515,(R (R Z6867 u44 44) u108 108),Z1515,Z1515⟩,⟨(R Z2432 u103 103),Z7649,(R Z2432 u103 103),(R Z2432 u103 103)⟩,Z3306⟩,⟨⟨Z768,Z4564,Z768,Z768⟩,⟨Z1643,(R (R Z7019 u44 44) u108 108),Z1643,Z1643⟩,⟨(R u116 Z2677 116),Z7806,(R u116 Z2677 116),(R u116 Z2677 116)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3825,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1141,(R (R Z4835 u8 8) u72 72),Z1141,Z1141⟩,⟨(R u37 Z1971 37),(R (R Z7241 u44 44) u108 108),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u121 Z2940 121)⟩,⟨⟨Z472,Z4060,Z472,Z472⟩,⟨(R u91 Z1388 91),Z6725,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2310 101),(R (R Z7506 u18 18) u82 82),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3201⟩,⟨⟨(R u13 Z673 13),Z4348,(R u13 Z673 13),(R u13 Z673 13)⟩,⟨Z1538,Z6911,Z1538,Z1538⟩,⟨(R Z2460 u44 44),Z7702,(R Z2460 u44 44),(R Z2460 u44 44)⟩,Z3372⟩,⟨⟨(R Z798 u8 8),Z4644,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z7075 u44 44) u108 108),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R Z7831 u44 44) u108 108),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3868,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1167,(R (R Z4867 u8 8) u72 72),Z1167,Z1167⟩,⟨(R u121 Z2096 121),Z7271,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 Z2975 121)⟩,⟨⟨Z506,Z4136,Z506,Z506⟩,⟨(R u91 Z1423 91),(R (R Z6798 u18 18) u82 82),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2362,(R (R Z7529 u18 18) u82 82),Z2362,Z2362⟩,Z3245⟩,⟨⟨Z689,Z4424,Z689,Z689⟩,⟨(R u27 Z1558 27),(R (R Z6953 u18 18) u82 82),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u57 Z2490 57),(R (R Z7748 u44 44) u108 108),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3433⟩,⟨⟨(R Z828 u72 72),Z4724,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1762,Z7119,Z1762,Z1762⟩,(R u120 Z2783 120),Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3749,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R Z1015 u18 18) u52 52),(R (R Z4759 u8 8) u72 72),(R (R Z1015 u18 18) u52 52),(R (R Z1015 u18 18) u52 52)⟩,⟨(R u116 Z1847 116),(R (R Z7155 u44 44) u108 108),(R u116 Z1847 116),(R u116 Z1847 116)⟩,Z2850⟩,⟨⟨Z247,(R (R Z3995 u8 8) u72 72),Z247,Z247⟩,⟨(R (R Z1227 u8 8) u56 56),Z5116,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R Z2165 u108 108),Z7444,(R Z2165 u108 108),(R Z2165 u108 108)⟩,(R u121 Z3132 121)⟩,⟨⟨Z560,Z4228,Z560,Z560⟩,⟨Z1503,Z6851,Z1503,Z1503⟩,⟨Z2403,(R (R Z7554 u18 18) u82 82),Z2403,Z2403⟩,Z3291⟩,⟨⟨(R u13 Z725 13),Z4524,(R u13 Z725 13),(R u13 Z725 13)⟩,⟨Z1615,Z7004,Z1615,Z1615⟩,⟨Z2594,Z7788,Z2594,Z2594⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3792,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u21 Z1098 21),(R (R Z4806 u8 8) u72 72),(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R (R (R Z7208 u18 18) u44 44) u82 82) u108 108),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,(R u120 (R u116 Z2903 116) 120)⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z4026 u8 8) u72 72),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R (R Z1354 u82 82) u89 89),Z5596,(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,⟨Z2276,Z7467,Z2276,Z2276⟩,Z3181⟩,⟨⟨(R Z616 u108 108),Z4292,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1519,Z6883,Z1519,Z1519⟩,⟨Z2437,Z7664,Z2437,Z2437⟩,Z3319⟩,⟨⟨(R Z773 u77 77),Z4584,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨Z1649,Z7029,Z1649,Z1649⟩,⟨(R u120 (R u116 Z2684 116) 120),Z7811,(R u120 (R u116 Z2684 116) 120),(R u120 (R u116 Z2684 116) 120)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3837,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1145 u85 85),(R (R Z4849 u8 8) u72 72),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z2011,Z7254,Z2011,Z2011⟩,(R u57 Z2947 57)⟩,⟨⟨Z481,Z4078,Z481,Z481⟩,⟨(R u27 Z1395 27),Z6745,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2329,(R (R Z7512 u18 18) u82 82),Z2329,Z2329⟩,Z3206⟩,⟨⟨(R u13 Z677 13),Z4368,(R u13 Z677 13),(R u13 Z677 13)⟩,⟨Z1542,Z6934,Z1542,Z1542⟩,⟨Z2469,(R (R Z7712 u44 44) u108 108),Z2469,Z2469⟩,Z3378⟩,⟨⟨(R Z803 u8 8),Z4662,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z7085 u18 18) u82 82),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R u101 Z2738 101),Z3637⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3880,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1184,(R (R Z4887 u8 8) u72 72),Z1184,Z1184⟩,⟨(R u121 Z2109 121),(R (R Z7276 u44 44) u108 108),(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u121 Z2979 121)⟩,⟨⟨Z510,Z4150,Z510,Z510⟩,⟨(R u91 Z1427 91),(R (R Z6803 u18 18) u82 82),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2374,(R (R Z7534 u18 18) u82 82),Z2374,Z2374⟩,(R Z3258 u123 123)⟩,⟨⟨Z709,Z4440,Z709,Z709⟩,⟨(R u27 Z1566 27),Z6972,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u121 Z2532 121),(R (R Z7753 u44 44) u108 108),(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3445⟩,⟨⟨Z936,(R (R Z4733 u8 8) u72 72),Z936,Z936⟩,⟨Z1782,Z7134,Z1782,Z1782⟩,(R u120 Z2792 120),Z3694⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3758,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1036 u82 82),(R (R Z4767 u8 8) u72 72),(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R u116 Z1854 116),(R (R Z7188 u18 18) u82 82),(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R u120 Z2889 120)⟩,⟨⟨(R (R Z272 u5 5) u38 38),(R (R Z4002 u8 8) u72 72),(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨Z1238,Z5140,Z1238,Z1238⟩,⟨(R Z2169 u108 108),Z7453,(R Z2169 u108 108),(R Z2169 u108 108)⟩,(R u121 Z3142 121)⟩,⟨⟨Z582,Z4246,Z582,Z582⟩,⟨Z1507,(R (R Z6856 u44 44) u108 108),Z1507,Z1507⟩,⟨Z2414,(R (R Z7559 u18 18) u82 82),Z2414,Z2414⟩,Z3297⟩,⟨⟨Z733,Z4536,Z733,Z733⟩,⟨Z1622,(R (R Z7009 u44 44) u108 108),Z1622,Z1622⟩,⟨(R (R Z2618 u52 52) u59 59),Z7795,(R (R Z2618 u52 52) u59 59),(R (R Z2618 u52 52) u59 59)⟩,Z3525⟩⟩,⟨⟨⟨Z35,Z3814,Z35,Z35⟩,⟨(R u21 Z1105 21),(R (R Z4813 u8 8) u72 72),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u101 Z1902 101),(R (R Z7213 u18 18) u82 82),(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u57 Z2916 57)⟩,⟨⟨Z406,(R (R Z4038 u8 8) u72 72),Z406,Z406⟩,⟨(R (R Z1358 u82 82) u89 89),Z5730,(R (R Z1358 u82 82) u89 89),(R (R Z1358 u82 82) u89 89)⟩,⟨(R u37 (R u13 Z2285 13) 37),(R (R Z7472 u44 44) u108 108),(R u37 (R u13 Z2285 13) 37),(R u37 (R u13 Z2285 13) 37)⟩,Z3192⟩,⟨⟨(R u13 Z634 13),Z4312,(R u13 Z634 13),(R u13 Z634 13)⟩,⟨Z1526,Z6893,Z1526,Z1526⟩,⟨Z2444,(R (R Z7671 u44 44) u108 108),Z2444,Z2444⟩,Z3327⟩,⟨⟨Z780,Z4600,Z780,Z780⟩,⟨Z1653,(R (R Z7039 u18 18) u82 82),Z1653,Z1653⟩,⟨(R u120 (R u116 Z2691 116) 120),(R (R Z7818 u44 44) u108 108),(R u120 (R u116 Z2691 116) 120),(R u120 (R u116 Z2691 116) 120)⟩,Z3598⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3854,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u21 Z1151 21),(R (R Z4856 u8 8) u72 72),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),Z7259,(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,(R u57 Z2951 57)⟩,⟨⟨Z492,Z4094,Z492,Z492⟩,⟨(R u27 Z1399 27),Z6759,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2345,(R (R Z7519 u18 18) u82 82),Z2345,Z2345⟩,Z3210⟩,⟨⟨(R u13 Z681 13),Z4384,(R u13 Z681 13),(R u13 Z681 13)⟩,⟨Z1546,(R (R Z6939 u44 44) u108 108),Z1546,Z1546⟩,⟨Z2476,(R (R Z7717 u44 44) u108 108),Z2476,Z2476⟩,Z3385⟩,⟨⟨Z813,Z4672,Z813,Z813⟩,⟨Z1726,(R (R Z7089 u18 18) u82 82),Z1726,Z1726⟩,Z2758,Z3644⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3888,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R Z1196 u85 85),(R (R Z4901 u8 8) u72 72),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2135,(R (R Z7402 u18 18) u82 82),Z2135,Z2135⟩,Z3052⟩,⟨⟨(R u27 Z522 27),Z4168,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1447,(R (R Z6822 u44 44) u108 108),Z1447,Z1447⟩,⟨(R Z2380 u102 102),(R (R (R (R Z7539 u18 18) u44 44) u82 82) u108 108),(R Z2380 u102 102),(R Z2380 u102 102)⟩,Z3264⟩,⟨⟨Z713,Z4460,Z713,Z713⟩,⟨(R u91 Z1580 91),Z6976,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2558,Z7773,Z2558,Z2558⟩,Z3460⟩,⟨⟨(R u91 Z967 91),(R (R Z4739 u8 8) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1812 u103 103),Z7140,(R Z1812 u103 103),(R Z1812 u103 103)⟩,Z2806,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3776,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u21 Z1051 21),(R (R Z4784 u8 8) u72 72),(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u116 Z1863 116),(R (R Z7195 u44 44) u108 108),(R u116 Z1863 116),(R u116 Z1863 116)⟩,(R u120 Z2893 120)⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R (R Z4010 u8 8) u72 72),(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨Z1307,Z5431,Z1307,Z1307⟩,⟨(R (R Z2195 u44 44) u59 59),Z7458,(R (R Z2195 u44 44) u59 59),(R (R Z2195 u44 44) u59 59)⟩,Z3158⟩,⟨⟨Z602,Z4260,Z602,Z602⟩,⟨Z1511,Z6862,Z1511,Z1511⟩,⟨Z2424,(R (R Z7566 u18 18) u82 82),Z2424,Z2424⟩,Z3302⟩,⟨⟨Z757,Z4550,Z757,Z757⟩,⟨Z1629,Z7014,Z1629,Z1629⟩,⟨(R u116 Z2626 116),(R (R Z7800 u44 44) u108 108),(R u116 Z2626 116),(R u116 Z2626 116)⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3820,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1115,(R (R Z4823 u8 8) u72 72),Z1115,Z1115⟩,⟨(R u37 Z1961 37),Z7235,(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u65 Z441 65),(R (R Z4046 u8 8) u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1379 91),(R (R Z6717 u18 18) u82 82),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u37 (R u13 Z2294 13) 37),(R (R Z7502 u18 18) u82 82),(R u37 (R u13 Z2294 13) 37),(R u37 (R u13 Z2294 13) 37)⟩,Z3196⟩,⟨⟨(R u13 (R Z643 u5 5) 13),Z4328,(R u13 (R Z643 u5 5) 13),(R u13 (R Z643 u5 5) 13)⟩,⟨Z1533,Z6906,Z1533,Z1533⟩,⟨Z2451,Z7697,Z2451,Z2451⟩,Z3352⟩,⟨⟨Z789,Z4620,Z789,Z789⟩,⟨Z1657,(R (R Z7046 u44 44) u108 108),Z1657,Z1657⟩,⟨(R u37 Z2703 37),(R (R Z7824 u44 44) u108 108),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3861,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1156,(R (R Z4860 u8 8) u72 72),Z1156,Z1156⟩,⟨(R (R (R Z2059 u72 72) u102 102) u103 103),Z7264,(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R (R Z2059 u72 72) u102 102) u103 103)⟩,(R u57 Z2955 57)⟩,⟨⟨Z498,Z4120,Z498,Z498⟩,⟨(R u27 Z1403 27),(R (R Z6794 u18 18) u82 82),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2353 u38 38),(R (R (R (R Z7524 u18 18) u44 44) u82 82) u108 108),(R Z2353 u38 38),(R Z2353 u38 38)⟩,(R Z3234 u59 59)⟩,⟨⟨Z685,Z4404,Z685,Z685⟩,⟨Z1551,(R (R Z6949 u18 18) u82 82),Z1551,Z1551⟩,⟨(R Z2483 u108 108),Z7740,(R Z2483 u108 108),(R Z2483 u108 108)⟩,Z3412⟩,⟨⟨Z822,Z4692,Z822,Z822⟩,⟨Z1752,Z7108,Z1752,Z1752⟩,(R (R Z2777 u38 38) u56 56),Z3663⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z3978 u8 8) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1201,Z4992,Z1201,Z1201⟩,⟨Z2148,(R (R Z7408 u18 18) u82 82),Z2148,Z2148⟩,(R (R (R Z3076 u44 44) u52 52) u59 59)⟩,⟨⟨(R u91 Z544 91),Z4192,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R (R (R Z1494 u77 77) u85 85) u89 89),(R (R Z6832 u44 44) u108 108),(R (R (R Z1494 u77 77) u85 85) u89 89),(R (R (R Z1494 u77 77) u85 85) u89 89)⟩,⟨Z2388,(R (R Z7544 u18 18) u82 82),Z2388,Z2388⟩,Z3270⟩,⟨⟨Z717,Z4476,Z717,Z717⟩,⟨(R u91 Z1590 91),Z6986,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R Z2565 u18 18) u52 52),(R (R Z7777 u44 44) u108 108),(R (R Z2565 u18 18) u52 52),(R (R Z2565 u18 18) u52 52)⟩,Z3471⟩,⟨⟨(R u91 Z980 91),(R (R Z4748 u8 8) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1817 u103 103),(R (R Z7145 u44 44) u108 108),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R Z2830 u56 56),Z3718⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3745,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1012 u18 18) u52 52),(R (R Z4756 u8 8) u72 72),(R (R Z1012 u18 18) u52 52),(R (R Z1012 u18 18) u52 52)⟩,⟨Z1831,Z7151,Z1831,Z1831⟩,(R u120 Z2837 120)⟩,⟨⟨(R Z193 u72 72),(R (R Z3990 u8 8) u72 72),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R Z1223 u56 56),Z5095,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z2162,Z7435,Z2162,Z2162⟩,(R u57 Z3112 57)⟩,⟨⟨(R u91 Z555 91),Z4216,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1500,Z6848,Z1500,Z1500⟩,⟨Z2398,(R (R (R (R Z7550 u18 18) u44 44) u82 82) u108 108),Z2398,Z2398⟩,Z3280⟩,⟨⟨(R Z722 u77 77),Z4512,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u91 Z1598 91),Z7001,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u116 Z2581 116),Z7784,(R u116 Z2581 116),(R u116 Z2581 116)⟩,Z3509⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3787,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u21 (R Z1068 u5 5) 21),(R (R Z4802 u8 8) u72 72),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u37 Z1882 37),(R (R Z7205 u18 18) u82 82),(R u37 Z1882 37),(R u37 Z1882 37)⟩,(R u120 Z2900 120)⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R (R Z4020 u8 8) u72 72),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1345,Z5472,Z1345,Z1345⟩,⟨(R (R Z2220 u108 108) u123 123),Z7463,(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩,Z3174⟩,⟨⟨(R Z613 u108 108),Z4280,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1516,(R (R Z6868 u44 44) u108 108),Z1516,Z1516⟩,⟨(R Z2433 u103 103),Z7650,(R Z2433 u103 103),(R Z2433 u103 103)⟩,(R u120 Z3310 120)⟩,⟨⟨Z770,Z4568,Z770,Z770⟩,⟨Z1646,(R (R Z7020 u44 44) u108 108),Z1646,Z1646⟩,⟨(R u120 (R u116 Z2678 116) 120),Z7807,(R u120 (R u116 Z2678 116) 120),(R u120 (R u116 Z2678 116) 120)⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3830,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1142 u82 82) u85 85),(R (R Z4836 u8 8) u72 72),(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R u37 Z1972 37),Z7242,(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u121 Z2942 121)⟩,⟨⟨Z475,Z4064,Z475,Z475⟩,⟨(R u91 Z1390 91),(R (R Z6734 u18 18) u82 82),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2313 101),(R (R Z7507 u18 18) u82 82),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3202⟩,⟨⟨(R u13 Z674 13),Z4352,(R u13 Z674 13),(R u13 Z674 13)⟩,⟨Z1539,Z6912,Z1539,Z1539⟩,⟨Z2463,Z7703,Z2463,Z2463⟩,Z3373⟩,⟨⟨(R Z799 u8 8),Z4648,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z7076,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u101 Z2729 101),(R (R Z7832 u44 44) u108 108),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3874,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1168,(R (R Z4869 u8 8) u72 72),Z1168,Z1168⟩,⟨(R u121 Z2100 121),(R (R Z7272 u44 44) u108 108),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 Z2976 121)⟩,⟨⟨Z507,Z4140,Z507,Z507⟩,⟨(R u91 Z1424 91),(R (R (R (R Z6799 u18 18) u44 44) u82 82) u108 108),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2367,(R (R Z7530 u18 18) u82 82),Z2367,Z2367⟩,Z3247⟩,⟨⟨Z690,Z4428,Z690,Z690⟩,⟨(R u27 Z1559 27),(R (R Z6956 u18 18) u82 82),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u57 Z2497 57),(R (R Z7749 u44 44) u108 108),(R u57 Z2497 57),(R u57 Z2497 57)⟩,Z3439⟩,⟨⟨(R Z829 u72 72),Z4726,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R Z1763 u102 102),(R (R Z7121 u44 44) u108 108),(R Z1763 u102 102),(R Z1763 u102 102)⟩,Z2784,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3750,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u116 Z1025 116),(R (R Z4761 u8 8) u72 72),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1848,(R (R Z7156 u44 44) u108 108),Z1848,Z1848⟩,(R Z2858 u103 103)⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R (R Z3996 u8 8) u72 72),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u120 Z1231 120),Z5125,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R Z2166 u108 108),Z7445,(R Z2166 u108 108),(R Z2166 u108 108)⟩,(R u121 Z3136 121)⟩,⟨⟨Z565,Z4232,Z565,Z565⟩,⟨Z1504,Z6853,Z1504,Z1504⟩,⟨Z2404,(R (R Z7555 u18 18) u82 82),Z2404,Z2404⟩,(R u120 Z3292 120)⟩,⟨⟨(R u13 Z726 13),Z4526,(R u13 Z726 13),(R u13 Z726 13)⟩,⟨Z1617,Z7006,Z1617,Z1617⟩,⟨Z2606,Z7789,Z2606,Z2606⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3810,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u21 Z1099 21),(R (R Z4810 u8 8) u72 72),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u101 Z1898 101),(R (R Z7209 u18 18) u82 82),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u120 (R u116 Z2904 116) 120)⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4028 u8 8) u72 72),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R (R Z1355 u82 82) u89 89),Z5710,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨(R u37 Z2278 37),(R (R Z7468 u44 44) u108 108),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3186⟩,⟨⟨(R Z617 u108 108),Z4296,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1520,Z6886,Z1520,Z1520⟩,⟨Z2438,(R (R Z7667 u44 44) u108 108),Z2438,Z2438⟩,Z3321⟩,⟨⟨(R Z774 u77 77),Z4588,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1650,Z7030,Z1650,Z1650⟩,⟨(R u120 (R u116 Z2685 116) 120),Z7815,(R u120 (R u116 Z2685 116) 120),(R u120 (R u116 Z2685 116) 120)⟩,Z3575⟩⟩,⟨⟨⟨Z88,Z3839,Z88,Z88⟩,⟨(R (R Z1146 u82 82) u85 85),(R (R Z4850 u8 8) u72 72),(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨Z2016,Z7255,Z2016,Z2016⟩,(R u57 Z2948 57)⟩,⟨⟨Z484,Z4080,Z484,Z484⟩,⟨(R u27 Z1396 27),(R (R Z6750 u18 18) u82 82),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2332,(R (R Z7513 u18 18) u82 82),Z2332,Z2332⟩,Z3207⟩,⟨⟨(R u13 Z678 13),Z4372,(R u13 Z678 13),(R u13 Z678 13)⟩,⟨Z1543,Z6935,Z1543,Z1543⟩,⟨Z2470,(R (R Z7713 u44 44) u108 108),Z2470,Z2470⟩,Z3380⟩,⟨⟨Z806,Z4664,Z806,Z806⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z7086 u18 18) u82 82),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u101 Z2740 101),Z3639⟩⟩,⟨⟨⟨Z141,Z3881,Z141,Z141⟩,⟨Z1193,(R (R Z4888 u8 8) u72 72),Z1193,Z1193⟩,⟨Z2112,(R (R Z7277 u44 44) u108 108),Z2112,Z2112⟩,(R u121 Z2980 121)⟩,⟨⟨Z511,Z4152,Z511,Z511⟩,⟨(R u91 Z1428 91),(R (R Z6804 u18 18) u82 82),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2376 u102 102),(R (R Z7536 u18 18) u82 82),(R Z2376 u102 102),(R Z2376 u102 102)⟩,(R Z3259 u123 123)⟩,⟨⟨Z710,Z4444,Z710,Z710⟩,⟨(R u27 Z1570 27),Z6973,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2537,(R (R Z7769 u44 44) u108 108),Z2537,Z2537⟩,Z3446⟩,⟨⟨(R u27 Z941 27),(R (R Z4736 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1786,Z7135,Z1786,Z1786⟩,(R u120 Z2794 120),Z3696⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3760,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u21 Z1044 21),(R (R Z4770 u8 8) u72 72),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u116 Z1856 116),Z7192,(R u116 Z1856 116),(R u116 Z1856 116)⟩,(R u120 (R u116 Z2890 116) 120)⟩,⟨⟨(R Z294 u72 72),(R (R Z4004 u8 8) u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u120 Z1240 120),Z5143,(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨Z2170,(R (R Z7454 u44 44) u108 108),Z2170,Z2170⟩,(R u121 Z3143 121)⟩,⟨⟨(R Z588 u44 44),Z4248,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1508,Z6857,Z1508,Z1508⟩,⟨Z2415,(R (R Z7560 u18 18) u82 82),Z2415,Z2415⟩,(R u120 Z3298 120)⟩,⟨⟨(R u13 Z739 13),Z4542,(R u13 Z739 13),(R u13 Z739 13)⟩,⟨Z1626,Z7010,Z1626,Z1626⟩,⟨(R (R Z2619 u52 52) u59 59),Z7796,(R (R Z2619 u52 52) u59 59),(R (R Z2619 u52 52) u59 59)⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3816,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1109,(R (R Z4815 u8 8) u72 72),Z1109,Z1109⟩,⟨(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R Z7214 u18 18) u82 82),(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R (R u101 Z1904 101) u102 102) u103 103)⟩,(R u57 Z2917 57)⟩,⟨⟨(R u13 (R u1 Z411 1) 13),(R (R Z4040 u8 8) u72 72),(R u13 (R u1 Z411 1) 13),(R u13 (R u1 Z411 1) 13)⟩,⟨(R u27 Z1364 27),Z5736,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u37 Z2287 37),(R (R Z7473 u44 44) u108 108),(R u37 Z2287 37),(R u37 Z2287 37)⟩,Z3193⟩,⟨⟨(R u13 (R Z639 u5 5) 13),Z4316,(R u13 (R Z639 u5 5) 13),(R u13 (R Z639 u5 5) 13)⟩,⟨Z1527,(R (R Z6894 u44 44) u108 108),Z1527,Z1527⟩,⟨Z2445,(R (R Z7672 u44 44) u108 108),Z2445,Z2445⟩,Z3339⟩,⟨⟨Z783,Z4604,Z783,Z783⟩,⟨Z1654,Z7041,Z1654,Z1654⟩,⟨(R u120 (R u116 Z2692 116) 120),(R (R Z7820 u44 44) u108 108),(R u120 (R u116 Z2692 116) 120),(R u120 (R u116 Z2692 116) 120)⟩,Z3599⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3858,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u21 Z1152 21),(R (R Z4857 u8 8) u72 72),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z7260,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,(R u57 Z2952 57)⟩,⟨⟨Z495,Z4096,Z495,Z495⟩,⟨(R u27 Z1400 27),Z6762,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2348,(R (R Z7520 u18 18) u82 82),Z2348,Z2348⟩,Z3211⟩,⟨⟨Z682,Z4388,Z682,Z682⟩,⟨Z1547,Z6940,Z1547,Z1547⟩,⟨Z2477,(R (R Z7734 u44 44) u108 108),Z2477,Z2477⟩,Z3386⟩,⟨⟨Z815,Z4676,Z815,Z815⟩,⟨(R Z1734 u38 38),(R (R Z7092 u18 18) u82 82),(R Z1734 u38 38),(R Z1734 u38 38)⟩,Z2771,Z3645⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3891,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z1197 u85 85),(R (R Z4902 u8 8) u72 72),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2137,(R (R Z7403 u18 18) u82 82),Z2137,Z2137⟩,(R (R (R Z3073 u44 44) u52 52) u59 59)⟩,⟨⟨(R u27 Z524 27),Z4180,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u13 Z1450 13),Z6823,(R u13 Z1450 13),(R u13 Z1450 13)⟩,⟨(R Z2381 u102 102),(R (R Z7540 u18 18) u82 82),(R Z2381 u102 102),(R Z2381 u102 102)⟩,Z3265⟩,⟨⟨Z714,Z4464,Z714,Z714⟩,⟨(R u91 Z1584 91),Z6982,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2562 u52 52),Z7774,(R Z2562 u52 52),(R Z2562 u52 52)⟩,Z3463⟩,⟨⟨(R u91 Z971 91),(R (R Z4740 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1813 u103 103),Z7142,(R Z1813 u103 103),(R Z1813 u103 103)⟩,Z2824,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3780,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u21 (R Z1063 u5 5) 21),(R (R Z4788 u8 8) u72 72),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R Z1866 u108 108),Z7196,(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R u120 Z2895 120)⟩,⟨⟨Z300,(R (R Z4012 u8 8) u72 72),Z300,Z300⟩,⟨(R (R Z1328 u18 18) u25 25),Z5432,(R (R Z1328 u18 18) u25 25),(R (R Z1328 u18 18) u25 25)⟩,⟨Z2207,Z7459,Z2207,Z2207⟩,Z3166⟩,⟨⟨Z603,Z4264,Z603,Z603⟩,⟨Z1512,(R (R Z6863 u44 44) u108 108),Z1512,Z1512⟩,⟨Z2427,(R (R Z7636 u44 44) u108 108),Z2427,Z2427⟩,Z3303⟩,⟨⟨Z758,Z4552,Z758,Z758⟩,⟨Z1635,Z7015,Z1635,Z1635⟩,⟨(R u116 Z2630 116),(R (R Z7801 u44 44) u108 108),(R u116 Z2630 116),(R u116 Z2630 116)⟩,Z3551⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3821,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1135,(R (R Z4826 u8 8) u72 72),Z1135,Z1135⟩,⟨(R u37 Z1962 37),Z7236,(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u121 Z2932 121)⟩,⟨⟨(R (R Z455 u77 77) u89 89),(R (R Z4048 u8 8) u72 72),(R (R Z455 u77 77) u89 89),(R (R Z455 u77 77) u89 89)⟩,⟨(R u91 Z1380 91),Z6722,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u37 (R u13 Z2296 13) 37),(R (R Z7503 u18 18) u82 82),(R u37 (R u13 Z2296 13) 37),(R u37 (R u13 Z2296 13) 37)⟩,Z3197⟩,⟨⟨(R u13 (R Z644 u5 5) 13),Z4332,(R u13 (R Z644 u5 5) 13),(R u13 (R Z644 u5 5) 13)⟩,⟨Z1534,Z6907,Z1534,Z1534⟩,⟨Z2455,(R (R Z7698 u44 44) u108 108),Z2455,Z2455⟩,Z3353⟩,⟨⟨Z790,Z4624,Z790,Z790⟩,⟨Z1658,Z7047,Z1658,Z1658⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R Z7825 u44 44) u108 108),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3862,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1158,(R (R Z4861 u8 8) u72 72),Z1158,Z1158⟩,⟨(R u57 Z2067 57),(R (R Z7265 u44 44) u108 108),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u57 Z2956 57)⟩,⟨⟨Z501,Z4122,Z501,Z501⟩,⟨(R u27 Z1404 27),(R (R Z6795 u18 18) u82 82),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2354 u38 38),(R (R Z7525 u18 18) u82 82),(R Z2354 u38 38),(R Z2354 u38 38)⟩,(R Z3236 u59 59)⟩,⟨⟨Z686,Z4412,Z686,Z686⟩,⟨Z1552,(R (R Z6950 u18 18) u82 82),Z1552,Z1552⟩,⟨(R Z2484 u108 108),(R (R Z7741 u44 44) u108 108),(R Z2484 u108 108),(R Z2484 u108 108)⟩,Z3415⟩,⟨⟨(R Z825 u72 72),Z4700,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R Z1759 u102 102),(R (R Z7111 u44 44) u108 108),(R Z1759 u102 102),(R Z1759 u102 102)⟩,(R Z2778 u38 38),Z3666⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z3980 u8 8) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1202,Z5058,Z1202,Z1202⟩,⟨Z2150,(R (R Z7409 u18 18) u82 82),Z2150,Z2150⟩,(R (R Z3101 u108 108) u123 123)⟩,⟨⟨(R u91 Z546 91),Z4196,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R (R Z1495 u85 85) u89 89),Z6839,(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨Z2389,(R (R Z7545 u18 18) u82 82),Z2389,Z2389⟩,Z3271⟩,⟨⟨(R Z718 u77 77),Z4480,(R Z718 u77 77),(R Z718 u77 77)⟩,⟨(R u91 Z1591 91),Z6992,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R (R Z2567 u18 18) u52 52),(R (R Z7779 u44 44) u108 108),(R (R Z2567 u18 18) u52 52),(R (R Z2567 u18 18) u52 52)⟩,Z3472⟩,⟨⟨Z989,(R (R Z4749 u8 8) u72 72),Z989,Z989⟩,⟨Z1818,Z7146,Z1818,Z1818⟩,(R Z2831 u56 56),Z3721⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3746,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1013 u18 18) u52 52),(R (R Z4757 u8 8) u72 72),(R (R Z1013 u18 18) u52 52),(R (R Z1013 u18 18) u52 52)⟩,⟨(R Z1840 u44 44),(R (R Z7152 u44 44) u108 108),(R Z1840 u44 44),(R Z1840 u44 44)⟩,(R u120 Z2839 120)⟩,⟨⟨(R u101 (R u65 Z227 65) 101),(R (R Z3992 u8 8) u72 72),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R (R Z1224 u8 8) u56 56),Z5100,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z2163,Z7438,Z2163,Z2163⟩,(R u57 Z3117 57)⟩,⟨⟨(R u91 Z557 91),Z4220,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1501,(R (R Z6849 u44 44) u108 108),Z1501,Z1501⟩,⟨Z2401,(R (R (R (R Z7551 u18 18) u44 44) u82 82) u108 108),Z2401,Z2401⟩,Z3283⟩,⟨⟨Z723,Z4516,Z723,Z723⟩,⟨Z1606,(R (R Z7002 u44 44) u108 108),Z1606,Z1606⟩,⟨Z2584,Z7785,Z2584,Z2584⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3789,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1095,(R (R Z4803 u8 8) u72 72),Z1095,Z1095⟩,⟨(R u37 Z1883 37),(R (R Z7206 u18 18) u82 82),(R u37 Z1883 37),(R u37 Z1883 37)⟩,(R u120 Z2901 120)⟩,⟨⟨(R Z326 u5 5),(R (R Z4022 u8 8) u72 72),(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1346,Z5507,Z1346,Z1346⟩,⟨(R (R Z2221 u108 108) u123 123),Z7465,(R (R Z2221 u108 108) u123 123),(R (R Z2221 u108 108) u123 123)⟩,Z3175⟩,⟨⟨(R Z614 u108 108),Z4284,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1517,Z6876,Z1517,Z1517⟩,⟨(R Z2434 u103 103),(R (R Z7653 u44 44) u108 108),(R Z2434 u103 103),(R Z2434 u103 103)⟩,Z3313⟩,⟨⟨(R Z771 u77 77),Z4572,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨Z1647,(R (R Z7021 u44 44) u108 108),Z1647,Z1647⟩,⟨(R u120 (R u116 Z2679 116) 120),Z7809,(R u120 (R u116 Z2679 116) 120),(R u120 (R u116 Z2679 116) 120)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3833,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1143 u82 82) u85 85),(R (R Z4838 u8 8) u72 72),(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨(R u37 Z1973 37),(R (R Z7250 u44 44) u108 108),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩,⟨⟨Z478,Z4068,Z478,Z478⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z6739,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R u101 Z2316 101),(R (R Z7509 u18 18) u82 82),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3203⟩,⟨⟨(R u13 Z675 13),Z4360,(R u13 Z675 13),(R u13 Z675 13)⟩,⟨Z1540,Z6915,Z1540,Z1540⟩,⟨Z2464,Z7704,Z2464,Z2464⟩,Z3375⟩,⟨⟨(R Z801 u8 8),Z4652,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z7080,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u101 Z2732 101),Z7842,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3875,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1180,(R (R Z4875 u8 8) u72 72),Z1180,Z1180⟩,⟨(R u121 Z2102 121),(R (R Z7273 u44 44) u108 108),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 Z2977 121)⟩,⟨⟨Z508,Z4144,Z508,Z508⟩,⟨(R u91 Z1425 91),(R (R Z6800 u18 18) u82 82),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2368,(R (R Z7531 u18 18) u82 82),Z2368,Z2368⟩,Z3251⟩,⟨⟨Z691,Z4432,Z691,Z691⟩,⟨(R u27 Z1560 27),(R (R Z6957 u18 18) u82 82),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u121 Z2523 121),(R (R Z7751 u44 44) u108 108),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3441⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4728,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1765,Z7128,Z1765,Z1765⟩,Z2788,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3752,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u116 Z1034 116),(R (R Z4765 u8 8) u72 72),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u116 Z1850 116),(R (R Z7157 u44 44) u108 108),(R u116 Z1850 116),(R u116 Z1850 116)⟩,(R u120 (R u116 Z2886 116) 120)⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R (R Z3998 u8 8) u72 72),(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1232,Z5127,Z1232,Z1232⟩,⟨(R Z2167 u108 108),(R (R Z7446 u44 44) u108 108),(R Z2167 u108 108),(R Z2167 u108 108)⟩,(R u121 Z3137 121)⟩,⟨⟨Z570,Z4242,Z570,Z570⟩,⟨Z1505,Z6854,Z1505,Z1505⟩,⟨Z2406,(R (R Z7556 u18 18) u82 82),Z2406,Z2406⟩,Z3293⟩,⟨⟨(R u13 Z727 13),Z4528,(R u13 Z727 13),(R u13 Z727 13)⟩,⟨Z1620,Z7007,Z1620,Z1620⟩,⟨Z2613,Z7790,Z2613,Z2613⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3811,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u21 Z1103 21),(R (R Z4811 u8 8) u72 72),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u101 Z1899 101),(R (R Z7210 u18 18) u82 82),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u120 Z2905 120)⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z4030 u8 8) u72 72),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R Z1356 u89 89),Z5714,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R u37 Z2281 37),(R (R Z7469 u44 44) u108 108),(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3187⟩,⟨⟨(R u13 Z621 13),Z4304,(R u13 Z621 13),(R u13 Z621 13)⟩,⟨Z1524,Z6891,Z1524,Z1524⟩,⟨Z2439,(R (R Z7668 u44 44) u108 108),Z2439,Z2439⟩,Z3322⟩,⟨⟨(R Z776 u77 77),Z4592,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1651,Z7034,Z1651,Z1651⟩,⟨(R u120 (R u116 Z2686 116) 120),Z7816,(R u120 (R u116 Z2686 116) 120),(R u120 (R u116 Z2686 116) 120)⟩,Z3577⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3840,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1147 u82 82),(R (R Z4851 u8 8) u72 72),(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R (R Z2032 u38 38) u56 56),Z7257,(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,(R u57 Z2949 57)⟩,⟨⟨Z486,Z4084,Z486,Z486⟩,⟨(R u27 Z1397 27),Z6752,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2341,(R (R (R (R Z7515 u18 18) u44 44) u82 82) u108 108),Z2341,Z2341⟩,Z3208⟩,⟨⟨(R u13 Z679 13),Z4376,(R u13 Z679 13),(R u13 Z679 13)⟩,⟨Z1544,Z6937,Z1544,Z1544⟩,⟨Z2471,(R (R Z7715 u44 44) u108 108),Z2471,Z2471⟩,Z3382⟩,⟨⟨Z809,Z4668,Z809,Z809⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z7087 u18 18) u82 82),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R Z2748 u85 85),Z3641⟩⟩,⟨⟨⟨Z161,Z3883,Z161,Z161⟩,⟨Z1194,(R (R Z4895 u8 8) u72 72),Z1194,Z1194⟩,⟨Z2117,Z7285,Z2117,Z2117⟩,(R u121 Z2982 121)⟩,⟨⟨Z512,Z4156,Z512,Z512⟩,⟨(R u91 Z1429 91),(R (R Z6805 u18 18) u82 82),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2377 u102 102),(R (R Z7537 u18 18) u82 82),(R Z2377 u102 102),(R Z2377 u102 102)⟩,(R Z3260 u123 123)⟩,⟨⟨Z711,Z4448,Z711,Z711⟩,⟨(R u27 Z1571 27),Z6974,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2541,Z7770,Z2541,Z2541⟩,Z3447⟩,⟨⟨(R u27 Z945 27),(R (R Z4737 u8 8) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1787,(R (R Z7138 u44 44) u108 108),Z1787,Z1787⟩,Z2797,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3763,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u21 Z1047 21),(R (R Z4773 u8 8) u72 72),(R u21 Z1047 21),(R u21 Z1047 21)⟩,⟨Z1857,Z7193,Z1857,Z1857⟩,(R u120 (R u116 Z2891 116) 120)⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R (R Z4006 u8 8) u72 72),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R u120 Z1242 120),Z5191,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z2185,Z7455,Z2185,Z2185⟩,(R u121 Z3144 121)⟩,⟨⟨Z593,Z4252,Z593,Z593⟩,⟨Z1509,Z6858,Z1509,Z1509⟩,⟨Z2418,(R (R Z7564 u18 18) u82 82),Z2418,Z2418⟩,(R u120 Z3299 120)⟩,⟨⟨Z749,Z4544,Z749,Z749⟩,⟨Z1627,Z7011,Z1627,Z1627⟩,⟨(R u116 Z2621 116),(R (R Z7797 u44 44) u108 108),(R u116 Z2621 116),(R u116 Z2621 116)⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3817,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1110,(R (R Z4816 u8 8) u72 72),Z1110,Z1110⟩,⟨(R u37 Z1959 37),(R (R Z7231 u44 44) u108 108),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u57 Z2926 57)⟩,⟨⟨(R u13 (R u1 Z417 1) 13),(R (R Z4042 u8 8) u72 72),(R u13 (R u1 Z417 1) 13),(R u13 (R u1 Z417 1) 13)⟩,⟨(R u27 Z1372 27),Z5745,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u37 Z2290 37),Z7477,(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z3194⟩,⟨⟨(R u13 (R Z640 u5 5) 13),Z4320,(R u13 (R Z640 u5 5) 13),(R u13 (R Z640 u5 5) 13)⟩,⟨Z1528,Z6895,Z1528,Z1528⟩,⟨Z2449,Z7688,Z2449,Z2449⟩,Z3341⟩,⟨⟨Z784,Z4612,Z784,Z784⟩,⟨Z1655,Z7044,Z1655,Z1655⟩,⟨(R u116 Z2697 116),(R (R Z7821 u44 44) u108 108),(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3602⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3859,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1154,(R (R Z4858 u8 8) u72 72),Z1154,Z1154⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),Z7262,(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,(R u57 Z2953 57)⟩,⟨⟨Z496,Z4100,Z496,Z496⟩,⟨(R u27 Z1401 27),Z6784,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2350 u38 38),(R (R Z7522 u18 18) u82 82),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3219⟩,⟨⟨Z683,Z4396,Z683,Z683⟩,⟨Z1548,Z6944,Z1548,Z1548⟩,⟨Z2481,Z7736,Z2481,Z2481⟩,Z3388⟩,⟨⟨Z816,Z4684,Z816,Z816⟩,⟨(R Z1735 u38 38),(R (R Z7093 u18 18) u82 82),(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R (R Z2774 u38 38) u56 56),Z3652⟩⟩,⟨⟨⟨(R Z166 u8 8),(R (R Z3974 u8 8) u72 72),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R Z1198 u85 85),(R (R Z4903 u8 8) u72 72),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R Z2138 u44 44),(R (R (R (R Z7404 u18 18) u44 44) u82 82) u108 108),(R Z2138 u44 44),(R Z2138 u44 44)⟩,(R (R Z3074 u52 52) u59 59)⟩,⟨⟨(R u27 Z531 27),Z4184,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u21 (R u13 Z1455 13) 21),Z6826,(R u21 (R u13 Z1455 13) 21),(R u21 (R u13 Z1455 13) 21)⟩,⟨Z2382,(R (R Z7541 u18 18) u82 82),Z2382,Z2382⟩,Z3267⟩,⟨⟨Z715,Z4468,Z715,Z715⟩,⟨(R u91 Z1585 91),Z6983,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R (R Z2563 u18 18) u52 52),Z7775,(R (R Z2563 u18 18) u52 52),(R (R Z2563 u18 18) u52 52)⟩,Z3469⟩,⟨⟨(R u91 Z973 91),(R (R Z4741 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z1814 u103 103),Z7143,(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R Z2827 u56 56),Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3783,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u21 (R Z1065 u5 5) 21),(R (R Z4799 u8 8) u72 72),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u37 Z1878 37),Z7200,(R u37 Z1878 37),(R u37 Z1878 37)⟩,(R u120 (R u116 Z2896 116) 120)⟩,⟨⟨Z320,(R (R Z4014 u8 8) u72 72),Z320,Z320⟩,⟨(R (R Z1329 u18 18) u25 25),Z5443,(R (R Z1329 u18 18) u25 25),(R (R Z1329 u18 18) u25 25)⟩,⟨Z2214,Z7460,Z2214,Z2214⟩,Z3170⟩,⟨⟨Z605,Z4268,Z605,Z605⟩,⟨Z1513,(R (R Z6864 u44 44) u108 108),Z1513,Z1513⟩,⟨(R Z2429 u103 103),Z7643,(R Z2429 u103 103),(R Z2429 u103 103)⟩,(R u120 Z3304 120)⟩,⟨⟨Z759,Z4556,Z759,Z759⟩,⟨Z1640,(R (R Z7016 u44 44) u108 108),Z1640,Z1640⟩,⟨(R Z2646 u123 123),(R (R Z7802 u44 44) u108 108),(R Z2646 u123 123),(R Z2646 u123 123)⟩,Z3563⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3823,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1136,(R (R Z4827 u8 8) u72 72),Z1136,Z1136⟩,⟨(R u37 Z1969 37),Z7238,(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u121 Z2933 121)⟩,⟨⟨Z459,Z4052,Z459,Z459⟩,⟨(R u91 Z1381 91),Z6723,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2304 101),(R (R Z7504 u18 18) u82 82),(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3199⟩,⟨⟨Z671,Z4336,Z671,Z671⟩,⟨Z1536,Z6909,Z1536,Z1536⟩,⟨(R Z2456 u44 44),Z7699,(R Z2456 u44 44),(R Z2456 u44 44)⟩,Z3355⟩,⟨⟨Z793,Z4628,Z793,Z793⟩,⟨Z1659,Z7073,Z1659,Z1659⟩,⟨(R u37 Z2712 37),(R (R Z7826 u44 44) u108 108),(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3864,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u21 Z1161 21),(R (R Z4863 u8 8) u72 72),(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u57 Z2070 57),Z7266,(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R u121 Z2973 121)⟩,⟨⟨Z503,Z4124,Z503,Z503⟩,⟨(R u91 Z1421 91),(R (R Z6796 u18 18) u82 82),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2355 u38 38),(R (R Z7526 u18 18) u82 82),(R Z2355 u38 38),(R Z2355 u38 38)⟩,(R Z3237 u59 59)⟩,⟨⟨Z687,Z4416,Z687,Z687⟩,⟨Z1553,(R (R Z6951 u18 18) u82 82),Z1553,Z1553⟩,⟨(R Z2486 u108 108),Z7745,(R Z2486 u108 108),(R Z2486 u108 108)⟩,Z3417⟩,⟨⟨Z826,Z4704,Z826,Z826⟩,⟨(R Z1760 u102 102),Z7113,(R Z1760 u102 102),(R Z1760 u102 102)⟩,(R (R Z2779 u38 38) u56 56),Z3668⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R Z3982 u8 8) u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1203,Z5089,Z1203,Z1203⟩,⟨Z2152,(R (R Z7410 u18 18) u82 82),Z2152,Z2152⟩,Z3105⟩,⟨⟨(R u91 Z548 91),Z4204,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R (R Z1496 u77 77) u89 89),(R (R Z6841 u44 44) u108 108),(R (R Z1496 u77 77) u89 89),(R (R Z1496 u77 77) u89 89)⟩,⟨Z2392,(R (R (R (R Z7546 u18 18) u44 44) u82 82) u108 108),Z2392,Z2392⟩,Z3274⟩,⟨⟨(R Z719 u77 77),Z4488,(R Z719 u77 77),(R Z719 u77 77)⟩,⟨(R u91 Z1592 91),(R (R Z6994 u44 44) u108 108),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u116 Z2570 116),(R (R Z7780 u44 44) u108 108),(R u116 Z2570 116),(R u116 Z2570 116)⟩,Z3473⟩,⟨⟨Z995,(R (R Z4750 u8 8) u72 72),Z995,Z995⟩,⟨Z1819,Z7147,Z1819,Z1819⟩,(R u120 Z2833 120),Z3722⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25572 ok25572)
